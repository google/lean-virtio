/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# Generic Transport-Bridged Device Execution Proofs (§2.1, §2.4, §2.6.1, §2.7, §2.8, §4.1, §4.2, §5)

Proves:
1. Indirect & direct descriptor-chain RAM coverage soundness for Split & Packed queues
   (`chainSpecWithIndirect_writable_covers`, `packedChainSpecWithIndirect_writable_covers`)
   and preservation of in-flight RAM coverage (`ActiveQueueInFlightRamValid`).
2. Full inductive trace invariants `PciDeviceInv` and `MmioDeviceInv`
   (`initPciDeviceState_inv`, `stepPciDevice_preserves_inv`, `T_pciDevice_trace_preserves_inv`,
    `initMmioDeviceState_inv`, `stepMmioDevice_preserves_inv`, `T_mmioDevice_trace_preserves_inv`).
3. Downstream transport-bridged semantic consequences:
   - Full device reset (`Status = 0`) wipes all active queues & in-flight requests, calls
     `proto.onReset`, and preserves guest `ByteMem` (`T_{pci,mmio}Device_reset_wipes_queues_and_resets_dev`)
   - Per-queue reset (`VIRTIO_F_RING_RESET`) wipes only the target queue's in-flight requests,
     calls `proto.onQueueReset`, isolates all sibling queues, and preserves guest `ByteMem`
     (`T_{pci,mmio}Device_ring_reset_wipes_inflight_and_isolates_siblings`)
   - Pre-`DRIVER_OK` / non-live gating blocks all queue actions without mutating guest `ByteMem`
     (`T_{pci,mmio}Device_pre_driver_ok_blocked_and_mem_unchanged`)
   - Device-protocol faults latch `DEVICE_NEEDS_RESET` + config IRQ, preserve guest `ByteMem`,
     and halt all subsequent queue operations (`T_{pci,mmio}Device_fault_propagates_needs_reset_and_halts`)
   - Device-profile feature restrictions are enforced once `featuresLocked = true`
     (`T_{pci,mmio}Device_profile_features_enforced`)
   - End-to-end guest RAM spatial confinement across all PCI & MMIO device steps
     (`T_{pci,mmio}Device_step_writes_confined_to_ram`)
-/

module

public import LeanVirtio.Spec.Device.Runtime
public import LeanVirtio.Proofs.Device.Framework
public import LeanVirtio.Proofs.Transport.Runtime

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Split & Packed Descriptor-Chain Writable RAM Coverage -/

private theorem walkSplitIndirectTable_writable_covers
    (pol : ChainPolicy) (ram : RamLayout) (inOrder : Bool) (tableEntries : Nat)
    (indRd : SplitIndirectOracle) (fuel step idx : Nat) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (vc : ValidatedChain)
    (hAcc : ∀ w ∈ writeAcc, ram.Covers w)
    (hOk : walkSplitIndirectTable pol ram inOrder tableEntries indRd fuel step idx
             seenWrite readAcc writeAcc totalBytes = .ok vc) :
    ∀ w ∈ vc.writable, ram.Covers w := by
  induction fuel generalizing step idx seenWrite readAcc writeAcc totalBytes with
  | zero =>
    unfold walkSplitIndirectTable at hOk; cases hOk
  | succ fuel' ih =>
    unfold walkSplitIndirectTable at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    · cases hRd : indRd step idx with
      | none => simp [hRd] at hOk
      | some d =>
        simp only [hRd] at hOk
        split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · by_cases hLen : d.len > 0
            · simp only [hLen, ↓reduceIte] at hOk
              cases hVR : ram.validRange d.toRange with
              | false => simp [hVR] at hOk
              | true =>
                simp only [hVR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
                split at hOk
                · cases hOk
                · split at hOk
                  · cases hOk
                  · have hAcc' : ∀ w ∈ (if d.isWrite = true then writeAcc ++ [d.toRange] else writeAcc),
                        ram.Covers w := by
                      intro w hw
                      cases hW : d.isWrite with
                      | true =>
                        simp only [hW, ↓reduceIte, List.mem_append, List.mem_singleton] at hw
                        rcases hw with hOld | rfl
                        · exact hAcc w hOld
                        · exact RamLayout.validRange_sound hVR
                      | false =>
                        simp only [hW, Bool.false_eq_true, ↓reduceIte] at hw
                        exact hAcc w hw
                    simp only [decide_true, Bool.and_true] at hOk
                    split at hOk
                    · exact ih _ _ _ _ _ _ hAcc' hOk
                    · cases hOk; exact hAcc'
            · have hZ : d.len = 0 := by omega
              simp only [hZ, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, Bool.not_true] at hOk
              split at hOk
              · cases hOk
              · split at hOk
                · cases hOk
                · split at hOk
                  · exact ih _ _ _ _ _ _ hAcc hOk
                  · cases hOk; exact hAcc

private theorem walkSplitChainWithIndirect_writable_covers
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (fuel step currIdx : Nat) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (vc : ValidatedChain)
    (hAcc : ∀ w ∈ writeAcc, ram.Covers w)
    (hOk : walkSplitChainWithIndirect pol cfg ram directRd indRd fuel step currIdx
             seenWrite readAcc writeAcc totalBytes = .ok vc) :
    ∀ w ∈ vc.writable, ram.Covers w := by
  induction fuel generalizing step currIdx seenWrite readAcc writeAcc totalBytes with
  | zero =>
    unfold walkSplitChainWithIndirect at hOk; cases hOk
  | succ fuel' ih =>
    unfold walkSplitChainWithIndirect at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    · cases hRd : directRd step currIdx with
      | none => simp [hRd] at hOk
      | some d =>
        simp only [hRd] at hOk
        split at hOk
        · split at hOk
          · cases hOk
          · split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · split at hOk
                · cases hOk
                · cases hInd : walkSplitIndirectTable pol ram cfg.features.inOrder (d.len / 16) indRd
                      (min (fuel' + 1) (d.len / 16)) (step + 1) 0 seenWrite readAcc writeAcc totalBytes with
                  | error e => simp [hInd] at hOk
                  | ok indVc =>
                    simp only [hInd] at hOk
                    cases hOk
                    exact walkSplitIndirectTable_writable_covers pol ram cfg.features.inOrder
                      (d.len / 16) indRd (min (fuel' + 1) (d.len / 16)) (step + 1) 0 seenWrite
                      readAcc writeAcc totalBytes indVc hAcc hInd
        · split at hOk
          · cases hOk
          · by_cases hLen : d.len > 0
            · simp only [hLen, ↓reduceIte] at hOk
              cases hVR : ram.validRange d.toRange with
              | false => simp [hVR] at hOk
              | true =>
                simp only [hVR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
                split at hOk
                · cases hOk
                · split at hOk
                  · cases hOk
                  · have hAcc' : ∀ w ∈ (if d.isWrite = true then writeAcc ++ [d.toRange] else writeAcc),
                        ram.Covers w := by
                      intro w hw
                      cases hW : d.isWrite with
                      | true =>
                        simp only [hW, ↓reduceIte, List.mem_append, List.mem_singleton] at hw
                        rcases hw with hOld | rfl
                        · exact hAcc w hOld
                        · exact RamLayout.validRange_sound hVR
                      | false =>
                        simp only [hW, Bool.false_eq_true, ↓reduceIte] at hw
                        exact hAcc w hw
                    simp only [decide_true, Bool.and_true] at hOk
                    split at hOk
                    · exact ih _ _ _ _ _ _ hAcc' hOk
                    · cases hOk; exact hAcc'
            · have hZ : d.len = 0 := by omega
              simp only [hZ, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, Bool.not_true] at hOk
              split at hOk
              · cases hOk
              · split at hOk
                · cases hOk
                · split at hOk
                  · exact ih _ _ _ _ _ _ hAcc hOk
                  · cases hOk; exact hAcc

/-- Every writable buffer range accepted by `chainSpecWithIndirect` is covered by guest RAM (§2.7.5.1). -/
theorem chainSpecWithIndirect_writable_covers
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (headIdx : Nat) (vc : ValidatedChain)
    (hOk : chainSpecWithIndirect pol cfg ram directRd indRd headIdx = .ok vc) :
    ∀ w ∈ vc.writable, ram.Covers w :=
  walkSplitChainWithIndirect_writable_covers pol cfg ram directRd indRd cfg.size 0 headIdx false [] [] 0 vc
    (fun _ hw => by cases hw) hOk

private theorem walkPackedIndirectTable_writable_covers
    (pol : ChainPolicy) (ram : RamLayout) (tableEntries : Nat)
    (indRd : PackedIndirectOracle) (headBufferId : Nat) (nextAvail : PackedIndex) (ptrReg : GuestRange)
    (step indIdx rem : Nat) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (vc : ValidatedPackedChain)
    (hAcc : ∀ w ∈ writeAcc, ram.Covers w)
    (hOk : walkPackedIndirectTable pol ram tableEntries indRd headBufferId nextAvail ptrReg
             step indIdx rem seenWrite readAcc writeAcc totalBytes = .ok vc) :
    ∀ w ∈ vc.writable, ram.Covers w := by
  induction rem generalizing step indIdx seenWrite readAcc writeAcc totalBytes with
  | zero =>
    unfold walkPackedIndirectTable at hOk
    cases hOk
    exact hAcc
  | succ rem' ih =>
    unfold walkPackedIndirectTable at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    · cases hRd : indRd step indIdx with
      | none => simp [hRd] at hOk
      | some d =>
        simp only [hRd] at hOk
        split at hOk
        · cases hOk
        · by_cases hLen : d.len > 0
          · simp only [hLen, ↓reduceIte] at hOk
            cases hVR : ram.validRange d.toRange with
            | false => simp [hVR] at hOk
            | true =>
              simp only [hVR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
              split at hOk
              · cases hOk
              · have hAcc' : ∀ w ∈ (if d.isWrite = true then writeAcc ++ [d.toRange] else writeAcc),
                    ram.Covers w := by
                  intro w hw
                  cases hW : d.isWrite with
                  | true =>
                    simp only [hW, ↓reduceIte, List.mem_append, List.mem_singleton] at hw
                    rcases hw with hOld | rfl
                    · exact hAcc w hOld
                    · exact RamLayout.validRange_sound hVR
                  | false =>
                    simp only [hW, Bool.false_eq_true, ↓reduceIte] at hw
                    exact hAcc w hw
                simp only [decide_true, Bool.and_true] at hOk
                exact ih _ _ _ _ _ _ hAcc' hOk
          · have hZ : d.len = 0 := by omega
            simp only [hZ, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, Bool.not_true] at hOk
            split at hOk
            · cases hOk
            · exact ih _ _ _ _ _ _ hAcc hOk

private theorem walkPackedDirectChainNoIndirect_writable_covers
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : PackedDescOracle)
    (fuel step : Nat) (curr : PackedIndex) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (vc : ValidatedPackedChain)
    (hAcc : ∀ w ∈ writeAcc, ram.Covers w)
    (hOk : walkPackedDirectChainNoIndirect pol cfg ram rd fuel step curr
             seenWrite readAcc writeAcc totalBytes = .ok (some vc)) :
    ∀ w ∈ vc.writable, ram.Covers w := by
  induction fuel generalizing step curr seenWrite readAcc writeAcc totalBytes with
  | zero =>
    unfold walkPackedDirectChainNoIndirect at hOk; cases hOk
  | succ fuel' ih =>
    unfold walkPackedDirectChainNoIndirect at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    · cases hRd : rd step curr.index with
      | none => simp [hRd] at hOk
      | some d =>
        simp only [hRd] at hOk
        split at hOk
        · split at hOk <;> cases hOk
        · split at hOk
          · split at hOk <;> cases hOk
          · by_cases hLen : d.len > 0
            · simp only [hLen, ↓reduceIte] at hOk
              cases hVR : ram.validRange d.toRange with
              | false => simp [hVR] at hOk
              | true =>
                simp only [hVR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
                split at hOk
                · cases hOk
                · have hAcc' : ∀ w ∈ (if d.isWrite = true then writeAcc ++ [d.toRange] else writeAcc),
                      ram.Covers w := by
                    intro w hw
                    cases hW : d.isWrite with
                    | true =>
                      simp only [hW, ↓reduceIte, List.mem_append, List.mem_singleton] at hw
                      rcases hw with hOld | rfl
                      · exact hAcc w hOld
                      · exact RamLayout.validRange_sound hVR
                    | false =>
                      simp only [hW, Bool.false_eq_true, ↓reduceIte] at hw
                      exact hAcc w hw
                  simp only [decide_true, Bool.and_true] at hOk
                  split at hOk
                  · exact ih _ _ _ _ _ _ hAcc' hOk
                  · cases hOk; exact hAcc'
            · have hZ : d.len = 0 := by omega
              simp only [hZ, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, Bool.not_true] at hOk
              split at hOk
              · cases hOk
              · split at hOk
                · exact ih _ _ _ _ _ _ hAcc hOk
                · cases hOk; exact hAcc

/-- Every writable buffer range accepted by `packedChainSpecWithIndirect` is covered by guest RAM (§2.8.15). -/
theorem packedChainSpecWithIndirect_writable_covers
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) (vc : ValidatedPackedChain)
    (hOk : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc)) :
    ∀ w ∈ vc.writable, ram.Covers w := by
  unfold packedChainSpecWithIndirect at hOk
  dsimp only at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · cases hRd : directRd 0 avail.index with
      | none => simp [hRd] at hOk
      | some d =>
        simp only [hRd] at hOk
        split at hOk
        · cases hOk
        · split at hOk
          · split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · split at hOk
                · cases hOk
                · split at hOk
                  · cases hOk
                  · split at hOk
                    · cases hOk
                    · cases hInd : walkPackedIndirectTable pol ram (d.len / 16) indRd d.id
                          (avail.stepOne cfg.size) d.toRange 1 0 (d.len / 16) false [] [] 0 with
                      | error e => simp [hInd] at hOk
                      | ok indVc =>
                        simp only [hInd] at hOk
                        cases hOk
                        exact walkPackedIndirectTable_writable_covers pol ram (d.len / 16) indRd
                          d.id (avail.stepOne cfg.size) d.toRange 1 0 (d.len / 16) false [] [] 0
                          vc (fun _ hw => by cases hw) hInd
          · exact walkPackedDirectChainNoIndirect_writable_covers pol cfg ram directRd cfg.size 0
              avail false [] [] 0 vc (fun _ hw => by cases hw) hOk

/-! ## 2. In-Flight RAM Coverage Invariant & Active-Queue Helpers -/

/-- Every in-flight request in an `ActiveQueueRuntime` has all writable buffer ranges covered
    by guest physical `ram` (§2.7.5.1, §2.8.15). -/
@[expose] def ActiveQueueInFlightRamValid (ram : RamLayout) : ActiveQueueRuntime → Prop
  | .split st  => ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, ram.Covers w
  | .packed st => ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, ram.Covers w

theorem initActiveQueueRuntime_inFlight_ram (ram : RamLayout) (q : QueueSlotConfig) (features : Nat) :
    ActiveQueueInFlightRamValid ram (initActiveQueueRuntime q features) := by
  unfold initActiveQueueRuntime
  split
  · intro req hMem; cases hMem
  · intro req hMem; cases hMem

theorem markActiveQueueNeedsReset_core (ram : RamLayout) (aq : ActiveQueueRuntime) :
    (markActiveQueueNeedsReset aq).vqConfig = aq.vqConfig ∧
    (markActiveQueueNeedsReset aq).isPacked = aq.isPacked ∧
    (markActiveQueueNeedsReset aq).needsReset = true ∧
    (ActiveQueueInFlightRamValid ram aq → ActiveQueueInFlightRamValid ram (markActiveQueueNeedsReset aq)) := by
  cases aq with
  | split st => exact ⟨rfl, rfl, rfl, id⟩
  | packed st => exact ⟨rfl, rfl, rfl, id⟩

theorem stepSplitQueue_preserves_inFlight_ram
    (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState) (act : SplitQueueAction)
    (hRam : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, ram.Covers w) :
    ∀ req ∈ (stepSplitQueue pol ram st act).1.inFlight, ∀ w ∈ req.writable, ram.Covers w := by
  intro req hMem w hw
  unfold stepSplitQueue at hMem
  cases hHalt : (act != .resetQueue && st.needsReset) with
  | true => simp only [hHalt, ↓reduceIte] at hMem; exact hRam req hMem w hw
  | false =>
    simp only [hHalt, Bool.false_eq_true, ↓reduceIte] at hMem
    cases act with
    | resetQueue => cases hMem
    | kick availIdx =>
      dsimp only at hMem
      split at hMem <;> exact hRam req hMem w hw
    | popAvail availIdx availHead directDescs indDescs =>
      dsimp only at hMem
      split at hMem
      · exact hRam req hMem w hw
      · split at hMem
        · exact hRam req hMem w hw
        · split at hMem
          · exact hRam req hMem w hw
          · split at hMem
            · exact hRam req hMem w hw
            · split at hMem
              · exact hRam req hMem w hw
              · cases hChain : chainSpecWithIndirect pol.chainPolicy st.cfg ram
                    (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat with
                | error _ => simp only [hChain] at hMem; exact hRam req hMem w hw
                | ok vc =>
                  simp only [hChain] at hMem
                  split at hMem
                  · exact hRam req hMem w hw
                  · split at hMem
                    · exact hRam req hMem w hw
                    · split at hMem
                      · exact hRam req hMem w hw
                      · simp only [List.mem_append, List.mem_singleton] at hMem
                        rcases hMem with hOld | rfl
                        · exact hRam req hOld w hw
                        · exact chainSpecWithIndirect_writable_covers pol.chainPolicy st.cfg ram
                            (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat vc hChain w hw
    | completeUsed headIdx bytesWritten =>
      dsimp only at hMem
      cases hFind : st.inFlight.find? (fun r => r.headIdx == headIdx) with
      | none => simp only [hFind] at hMem; exact hRam req hMem w hw
      | some req0 =>
        simp only [hFind] at hMem
        split at hMem
        · exact hRam req hMem w hw
        · split at hMem
          · exact hRam req hMem w hw
          · split at hMem
            · exact hRam req hMem w hw
            · exact hRam req (List.mem_of_mem_erase hMem) w hw
    | checkUsedNotify availFlags usedEvent =>
      dsimp only at hMem
      split at hMem <;> exact hRam req hMem w hw
    | updateAvailEvent newUsedFlags newAvailEvent =>
      dsimp only at hMem
      split at hMem <;> exact hRam req hMem w hw

theorem stepPackedQueue_preserves_inFlight_ram
    (pol : QueuePolicy) (ram : RamLayout) (st : PackedDevState) (act : PackedQueueAction)
    (hRam : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, ram.Covers w) :
    ∀ req ∈ (stepPackedQueue pol ram st act).1.inFlight, ∀ w ∈ req.writable, ram.Covers w := by
  intro req hMem w hw
  unfold stepPackedQueue at hMem
  cases hHalt : (act != .resetQueue && st.needsReset) with
  | true => simp only [hHalt, ↓reduceIte] at hMem; exact hRam req hMem w hw
  | false =>
    simp only [hHalt, Bool.false_eq_true, ↓reduceIte] at hMem
    cases act with
    | resetQueue => cases hMem
    | kick notifOff notifWrap =>
      dsimp only at hMem
      split at hMem
      · exact hRam req hMem w hw
      · split at hMem <;> exact hRam req hMem w hw
    | popAvail directDescs indDescs =>
      dsimp only at hMem
      cases hChain : packedChainSpecWithIndirect pol.chainPolicy st.cfg ram
            (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor with
      | error _ => simp only [hChain] at hMem; exact hRam req hMem w hw
      | ok optVc =>
        cases optVc with
        | none => simp only [hChain] at hMem; exact hRam req hMem w hw
        | some vc =>
          simp only [hChain] at hMem
          split at hMem
          · exact hRam req hMem w hw
          · split at hMem
            · exact hRam req hMem w hw
            · split at hMem
              · exact hRam req hMem w hw
              · cases hSlot : (if pol.forbidInFlightCollision then
                    (packedChainSlots st.cfg.size st.availCursor.index
                      (packedRingDistance st.cfg.size st.availCursor vc.nextAvail)).find?
                      (fun s => st.deviceOwnedSlots.contains s) else none) with
                | some _ => simp only [hSlot] at hMem; exact hRam req hMem w hw
                | none =>
                  simp only [hSlot] at hMem
                  split at hMem
                  · exact hRam req hMem w hw
                  · split at hMem
                    · exact hRam req hMem w hw
                    · simp only [List.mem_append, List.mem_singleton] at hMem
                      rcases hMem with hOld | rfl
                      · exact hRam req hOld w hw
                      · exact packedChainSpecWithIndirect_writable_covers pol.chainPolicy st.cfg ram
                          (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc hChain w hw
    | completeUsed bufferId bytesWritten =>
      dsimp only at hMem
      cases hFind : st.inFlight.find? (fun r => r.bufferId == bufferId) with
      | none => simp only [hFind] at hMem; exact hRam req hMem w hw
      | some req0 =>
        simp only [hFind] at hMem
        split at hMem
        · exact hRam req hMem w hw
        · split at hMem
          · exact hRam req hMem w hw
          · split at hMem
            · exact hRam req hMem w hw
            · exact hRam req (List.mem_of_mem_erase hMem) w hw
    | checkUsedNotify mode eventOff =>
      dsimp only at hMem
      split at hMem <;> exact hRam req hMem w hw

theorem activeQueueInFlightCount_nil (qIdx : Nat) :
    activeQueueInFlightCount [] qIdx = 0 := rfl

theorem activeQueueInFlightCount_erase_eq (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) :
    activeQueueInFlightCount (eraseActiveQueue aqs qIdx) qIdx = 0 := by
  unfold activeQueueInFlightCount
  rw [lookupActiveQueue_erase_eq]

theorem lookupSplitInFlight_erase_eq (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (headIdx : UInt16) :
    lookupSplitInFlight (eraseActiveQueue aqs qIdx) qIdx headIdx = none := by
  unfold lookupSplitInFlight
  rw [lookupActiveQueue_erase_eq]

theorem lookupPackedInFlight_erase_eq (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (bufferId : Nat) :
    lookupPackedInFlight (eraseActiveQueue aqs qIdx) qIdx bufferId = none := by
  unfold lookupPackedInFlight
  rw [lookupActiveQueue_erase_eq]

/-! ## 3. Fault Latching & Bridged Invariant Preservation -/

private theorem stepPci_deviceSignalNeedsReset_inv_and_core
    (cfg : PciDeviceConfig) {st : PciState} (hInv : PciInv cfg st) :
    let st' := (stepPci cfg st .deviceSignalNeedsReset).state
    PciInv cfg st' ∧
    st'.status = (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    st'.queues = st.queues ∧
    st'.adminQueues = st.adminQueues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  have hI' := stepPci_preserves_inv cfg hInv .deviceSignalNeedsReset
  refine ⟨hI', ?_⟩
  simp only [stepPci]
  split
  · unfold deliverPciConfigIrq
    repeat (first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | split)
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem stepMmio_deviceSignalNeedsReset_inv_and_core
    (cfg : MmioDeviceConfig) {st : MmioState} (hInv : MmioInv cfg st) :
    let st' := (stepMmio cfg st .deviceSignalNeedsReset).state
    MmioInv cfg st' ∧
    st'.status = (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    st'.queues = st.queues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  have hI' := stepMmio_preserves_inv cfg hInv .deviceSignalNeedsReset
  refine ⟨hI', ?_⟩
  simp only [stepMmio]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `latchPciDeviceFault` preserves `PciBridgedInv` and in-flight RAM coverage while setting
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET` (§2.1.2). -/
theorem latchPciDeviceFault_preserves_inv
    (cfg : PciDeviceConfig) {bs : PciBridgedState} (qIdx : Nat)
    (hInv : PciBridgedInv cfg bs)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    let res := latchPciDeviceFault cfg bs qIdx
    PciBridgedInv cfg res.1 ∧
    (∀ p ∈ res.1.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
    statusHasBit res.1.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
  rcases hInv with ⟨hTInv, hSound, hComp⟩
  unfold latchPciDeviceFault
  dsimp only
  have hT' : PciInv cfg
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport .deviceSignalNeedsReset).state else bs.transport) ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).queues = bs.transport.queues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).adminQueues = bs.transport.adminQueues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).driverFeatures = bs.transport.driverFeatures ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).featuresLocked = bs.transport.featuresLocked ∧
      statusHasBit
        (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
           (stepPci cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
    by_cases hNr : statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true
    · simp only [hNr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hTInv, trivial, trivial, trivial, trivial, trivial⟩
    · have hNrF : statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false :=
        Bool.eq_false_iff.mpr hNr
      simp only [hNrF, Bool.not_false, ↓reduceIte]
      have ⟨hI, hS, hQ, hAQ, hF, hL⟩ := stepPci_deviceSignalNeedsReset_inv_and_core cfg hTInv
      refine ⟨hI, hQ, hAQ, hF, hL, ?_⟩
      rw [hS]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [nat_or_64_and_64]
      decide
  have hLkpEq : ∀ idx, lookupPciQueue? cfg
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport .deviceSignalNeedsReset).state else bs.transport) idx =
      lookupPciQueue? cfg bs.transport idx := by
    intro idx
    unfold lookupPciQueue? pciAdminVqActive
    rw [hT'.2.1, hT'.2.2.1, hT'.2.2.2.1, hT'.2.2.2.2.1]
  cases hLook : lookupActiveQueue bs.activeQueues qIdx with
  | none =>
    refine ⟨⟨hT'.1, ?_, ?_⟩, hRam, hT'.2.2.2.2.2⟩
    · intro p hp
      rw [hLkpEq, hT'.2.2.2.1, hT'.2.2.2.2.1]
      exact hSound p hp
    · intro i q hqi hEn
      dsimp only at hqi ⊢
      rw [hLkpEq] at hqi
      rw [hT'.2.2.2.1]
      exact hComp i q hqi hEn
  | some aq =>
    have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
    have hCore := markActiveQueueNeedsReset_core cfg.ram aq
    refine ⟨⟨hT'.1, ?_, ?_⟩, ?_, hT'.2.2.2.2.2⟩
    · intro p hp
      rw [hLkpEq, hT'.2.2.2.1, hT'.2.2.2.2.1]
      rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
      · have ⟨hL, q, hq, hEn, hCfg, hPack, hLay⟩ := hSound (qIdx, aq) hMemAq
        exact ⟨hL, q, hq, hEn, hCore.1.trans hCfg, hCore.2.1.trans hPack, by rw [hCore.1]; exact hLay⟩
      · exact hSound p hOld
    · intro i q hqi hEn
      dsimp only at hqi ⊢
      rw [hLkpEq] at hqi
      rw [hT'.2.2.2.1]
      by_cases hi : i = qIdx
      · subst hi
        have ⟨_, q0, hq0, _, hCfg0, hPack0, _⟩ := hSound (i, aq) hMemAq
        rw [hqi] at hq0; cases hq0
        exact ⟨markActiveQueueNeedsReset aq, lookupActiveQueue_upsert_eq _ _ _,
          hCore.1.trans hCfg0, hCore.2.1.trans hPack0⟩
      · rcases hComp i q hqi hEn with ⟨aqI, hLI, hCI, hPI⟩
        exact ⟨aqI, by rw [lookupActiveQueue_upsert_ne _ _ _ _ hi]; exact hLI, hCI, hPI⟩
    · intro p hp
      rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
      · exact hCore.2.2.2 (hRam (qIdx, aq) hMemAq)
      · exact hRam p hOld

/-- `latchMmioDeviceFault` preserves `MmioBridgedInv` and in-flight RAM coverage while setting
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET` (§2.1.2). -/
theorem latchMmioDeviceFault_preserves_inv
    (cfg : MmioDeviceConfig) {bs : MmioBridgedState} (qIdx : Nat)
    (hInv : MmioBridgedInv cfg bs)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    let res := latchMmioDeviceFault cfg bs qIdx
    MmioBridgedInv cfg res.1 ∧
    (∀ p ∈ res.1.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
    statusHasBit res.1.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
  rcases hInv with ⟨hTInv, hSound, hComp⟩
  unfold latchMmioDeviceFault
  dsimp only
  have hT' : MmioInv cfg
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport .deviceSignalNeedsReset).state else bs.transport) ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).queues = bs.transport.queues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).driverFeatures = bs.transport.driverFeatures ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).featuresLocked = bs.transport.featuresLocked ∧
      statusHasBit
        (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
           (stepMmio cfg bs.transport .deviceSignalNeedsReset).state else bs.transport).status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
    by_cases hNr : statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true
    · simp only [hNr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hTInv, trivial, trivial, trivial, trivial⟩
    · have hNrF : statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false :=
        Bool.eq_false_iff.mpr hNr
      simp only [hNrF, Bool.not_false, ↓reduceIte]
      have ⟨hI, hS, hQ, hF, hL⟩ := stepMmio_deviceSignalNeedsReset_inv_and_core cfg hTInv
      refine ⟨hI, hQ, hF, hL, ?_⟩
      rw [hS]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [nat_or_64_and_64]
      decide
  cases hLook : lookupActiveQueue bs.activeQueues qIdx with
  | none =>
    refine ⟨⟨hT'.1, ?_, ?_⟩, hRam, hT'.2.2.2.2⟩
    · intro p hp
      rw [hT'.2.1, hT'.2.2.1, hT'.2.2.2.1]
      exact hSound p hp
    · intro i q hqi hEn
      dsimp only at hqi ⊢
      rw [hT'.2.1] at hqi
      rw [hT'.2.2.1]
      exact hComp i q hqi hEn
  | some aq =>
    have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
    have hCore := markActiveQueueNeedsReset_core cfg.ram aq
    refine ⟨⟨hT'.1, ?_, ?_⟩, ?_, hT'.2.2.2.2⟩
    · intro p hp
      rw [hT'.2.1, hT'.2.2.1, hT'.2.2.2.1]
      rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
      · have ⟨hL, q, hq, hCfg, hPack, hLay⟩ := hSound (qIdx, aq) hMemAq
        exact ⟨hL, q, hq, hCore.1.trans hCfg, hCore.2.1.trans hPack, by rw [hCore.1]; exact hLay⟩
      · exact hSound p hOld
    · intro i q hqi hEn
      dsimp only at hqi ⊢
      rw [hT'.2.1] at hqi
      rw [hT'.2.2.1]
      by_cases hi : i = qIdx
      · subst hi
        have ⟨_, q0, hq0, hCfg0, hPack0, _⟩ := hSound (i, aq) hMemAq
        rw [hqi] at hq0; cases hq0
        exact ⟨markActiveQueueNeedsReset aq, lookupActiveQueue_upsert_eq _ _ _,
          hCore.1.trans hCfg0, hCore.2.1.trans hPack0⟩
      · rcases hComp i q hqi hEn with ⟨aqI, hLI, hCI, hPI⟩
        exact ⟨aqI, by rw [lookupActiveQueue_upsert_ne _ _ _ _ hi]; exact hLI, hCI, hPI⟩
    · intro p hp
      rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
      · exact hCore.2.2.2 (hRam (qIdx, aq) hMemAq)
      · exact hRam p hOld

theorem stepPciBridgedQueueOp_preserves_inFlight_ram
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepPciBridgedQueueOp cfg pol bs qIdx op).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepPciBridgedQueueOp
  cases hq : lookupPciQueue? cfg bs.transport qIdx with
  | none =>
    dsimp only; repeat (first | exact hRam | split)
  | some q =>
    dsimp only
    split
    · repeat (first | exact hRam | split)
    · cases hLook : lookupActiveQueue bs.activeQueues qIdx with
      | none => exact hRam
      | some aq =>
        have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact hRam
          | split act =>
            dsimp only
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact stepSplitQueue_preserves_inFlight_ram pol cfg.ram st act (hRam (qIdx, .split st) hMemAq)
            · exact hRam p hOld
        | packed st =>
          cases op with
          | split _ => exact hRam
          | packed act =>
            dsimp only
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact stepPackedQueue_preserves_inFlight_ram pol cfg.ram st act (hRam (qIdx, .packed st) hMemAq)
            · exact hRam p hOld

theorem stepPciBridged_preserves_inFlight_ram
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (act : PciAction) (memAvailIdx : Option UInt16 := none)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepPciBridged cfg pol bs act memAvailIdx).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepPciBridged
  cases hOut : stepPci cfg bs.transport act with
  | readOk _ _ | featuresRejected _ | rejected _ _ => exact hRam
  | ok t' =>
    cases act with
    | writeCommon offset width val =>
      dsimp only
      split
      · intro p hp; cases hp
      · split
        · cases hq : lookupPciQueue? cfg t' bs.transport.queueSelect with
          | none => exact hRam
          | some q =>
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
            · exact hRam p hOld
        · exact hRam
    | completeQueueReset qIdx =>
      intro p hp
      exact hRam p (mem_eraseActiveQueue hp).2
    | notifyQueue _ rawVal =>
      dsimp only
      cases resolvePciNotifyQueueIdx cfg t' rawVal with
      | none => exact hRam
      | some qIdx =>
        dsimp only
        cases lookupActiveQueue bs.activeQueues qIdx with
        | none => exact hRam
        | some aq =>
          cases aq with
          | split st =>
            exact stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx _ hRam
          | packed st =>
            exact stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx _ hRam
    | readCommon _ _ | readIsr | readDeviceConfig _ _ | writeDeviceConfig _ _ _
    | deviceSignalUsed _ | deviceUpdateConfig _ _ | deviceSignalNeedsReset
    | deviceCompleteResume _ =>
      exact hRam
    | deviceCompleteSuspend _ =>
      dsimp only; split <;> exact hRam

theorem stepMmioBridgedQueueOp_preserves_inFlight_ram
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepMmioBridgedQueueOp cfg pol bs qIdx op).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepMmioBridgedQueueOp
  cases hq : bs.transport.queues[qIdx]? with
  | none =>
    dsimp only; repeat (first | exact hRam | split)
  | some q =>
    dsimp only
    split
    · repeat (first | exact hRam | split)
    · cases hLook : lookupActiveQueue bs.activeQueues qIdx with
      | none => exact hRam
      | some aq =>
        have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact hRam
          | split act =>
            dsimp only
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact stepSplitQueue_preserves_inFlight_ram pol cfg.ram st act (hRam (qIdx, .split st) hMemAq)
            · exact hRam p hOld
        | packed st =>
          cases op with
          | split _ => exact hRam
          | packed act =>
            dsimp only
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact stepPackedQueue_preserves_inFlight_ram pol cfg.ram st act (hRam (qIdx, .packed st) hMemAq)
            · exact hRam p hOld

theorem stepMmioBridged_preserves_inFlight_ram
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (act : MmioAction) (memAvailIdx : Option UInt16 := none)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepMmioBridged cfg pol bs act memAvailIdx).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepMmioBridged
  cases hOut : stepMmio cfg bs.transport act with
  | readOk _ _ | featuresRejected _ | rejected _ _ => exact hRam
  | ok t' =>
    cases act with
    | writeReg offset width val =>
      dsimp only
      split
      · intro p hp; cases hp
      · split
        · cases hq : t'.queues[bs.transport.queueSelect]? with
          | none => exact hRam
          | some q =>
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · cases hLook : lookupActiveQueue bs.activeQueues bs.transport.queueSelect with
              | none => exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
              | some existing =>
                dsimp only
                split
                · exact hRam (bs.transport.queueSelect, existing) (lookupActiveQueue_mem hLook)
                · exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
            · exact hRam p hOld
        · split
          · exact hRam
          · split
            · intro p hp; exact hRam p (mem_eraseActiveQueue hp).2
            · split
              · cases lookupActiveQueue bs.activeQueues
                    (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                      (decodeDriverNotify32 (val % U32_MOD)).vqId else val % U32_MOD) with
                | none => exact hRam
                | some aq =>
                  cases aq with
                  | split st =>
                    exact stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol
                      { transport := t', activeQueues := bs.activeQueues } _ _ hRam
                  | packed st =>
                    exact stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol
                      { transport := t', activeQueues := bs.activeQueues } _ _ hRam
              · exact hRam
    | completeQueueReset qIdx =>
      intro p hp
      exact hRam p (mem_eraseActiveQueue hp).2
    | readReg _ _ | deviceSignalUsed _ | deviceUpdateConfig _ _ | deviceSignalNeedsReset
    | deviceCompleteResume _ =>
      exact hRam
    | deviceCompleteSuspend _ =>
      dsimp only; split <;> exact hRam

private theorem deliverPciQueueIrq_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) (qIdx : Nat) :
    (deliverPciQueueIrq cfg st qIdx).featuresLocked = st.featuresLocked ∧
    (deliverPciQueueIrq cfg st qIdx).driverFeatures = st.driverFeatures := by
  unfold deliverPciQueueIrq
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem deliverPciConfigIrq_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) :
    (deliverPciConfigIrq cfg st).featuresLocked = st.featuresLocked ∧
    (deliverPciConfigIrq cfg st).driverFeatures = st.driverFeatures := by
  unfold deliverPciConfigIrq
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem stepPci_deviceSignalNeedsReset_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) :
    (stepPci cfg st .deviceSignalNeedsReset).state.featuresLocked = st.featuresLocked ∧
    (stepPci cfg st .deviceSignalNeedsReset).state.driverFeatures = st.driverFeatures := by
  unfold stepPci
  cases statusHasBit st.status VIRTIO_STATUS_DRIVER_OK with
  | true =>
    simp only [↓reduceIte, PciStepOutcome.state]
    exact deliverPciConfigIrq_features_unchanged cfg _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state, and_self]

private theorem stepMmio_deviceSignalNeedsReset_features_unchanged
    (cfg : MmioDeviceConfig) (st : MmioState) :
    (stepMmio cfg st .deviceSignalNeedsReset).state.featuresLocked = st.featuresLocked ∧
    (stepMmio cfg st .deviceSignalNeedsReset).state.driverFeatures = st.driverFeatures := by
  unfold stepMmio
  exact ⟨rfl, rfl⟩

/-- `latchPciDeviceFault` leaves `featuresLocked` and `driverFeatures` unmodified (§2.1.2). -/
theorem latchPciDeviceFault_features_unchanged
    (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) :
    (latchPciDeviceFault cfg bs qIdx).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (latchPciDeviceFault cfg bs qIdx).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold latchPciDeviceFault
  dsimp only
  split
  · exact stepPci_deviceSignalNeedsReset_features_unchanged cfg bs.transport
  · exact ⟨rfl, rfl⟩

/-- `latchMmioDeviceFault` leaves `featuresLocked` and `driverFeatures` unmodified (§2.1.2). -/
theorem latchMmioDeviceFault_features_unchanged
    (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) :
    (latchMmioDeviceFault cfg bs qIdx).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (latchMmioDeviceFault cfg bs qIdx).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold latchMmioDeviceFault
  dsimp only
  split
  · exact stepMmio_deviceSignalNeedsReset_features_unchanged cfg bs.transport
  · exact ⟨rfl, rfl⟩

/-- `stepPciBridgedQueueOp` leaves `featuresLocked` and `driverFeatures` unmodified (§2.2, §4.1). -/
theorem stepPciBridgedQueueOp_features_unchanged
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (qIdx : Nat) (op : BridgedQueueOp) :
    (stepPciBridgedQueueOp cfg pol bs qIdx op).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (stepPciBridgedQueueOp cfg pol bs qIdx op).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold stepPciBridgedQueueOp
  cases lookupPciQueue? cfg bs.transport qIdx with
  | none => dsimp only; repeat (first | exact ⟨rfl, rfl⟩ | split)
  | some q =>
    dsimp only
    split
    · repeat (first | exact ⟨rfl, rfl⟩ | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => exact ⟨rfl, rfl⟩
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact ⟨rfl, rfl⟩
          | split act =>
            dsimp only
            cases (stepSplitQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;>
                simp [stepPci_deviceSignalNeedsReset_features_unchanged, deliverPciQueueIrq_features_unchanged])
            | _ =>
              dsimp only; split <;> simp [stepPci_deviceSignalNeedsReset_features_unchanged]
        | packed st =>
          cases op with
          | split _ => exact ⟨rfl, rfl⟩
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;>
                simp [stepPci_deviceSignalNeedsReset_features_unchanged, deliverPciQueueIrq_features_unchanged])
            | _ =>
              dsimp only; split <;> simp [stepPci_deviceSignalNeedsReset_features_unchanged]

/-- `stepMmioBridgedQueueOp` leaves `featuresLocked` and `driverFeatures` unmodified (§2.2, §4.2). -/
theorem stepMmioBridgedQueueOp_features_unchanged
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (qIdx : Nat) (op : BridgedQueueOp) :
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold stepMmioBridgedQueueOp
  cases bs.transport.queues[qIdx]? with
  | none => dsimp only; repeat (first | exact ⟨rfl, rfl⟩ | split)
  | some q =>
    dsimp only
    split
    · repeat (first | exact ⟨rfl, rfl⟩ | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => exact ⟨rfl, rfl⟩
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact ⟨rfl, rfl⟩
          | split act =>
            dsimp only
            cases (stepSplitQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_features_unchanged])
            | _ =>
              dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_features_unchanged]
        | packed st =>
          cases op with
          | split _ => exact ⟨rfl, rfl⟩
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_features_unchanged])
            | _ =>
              dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_features_unchanged]

private theorem validateStatusWrite_advanced_featuresOk_cases
    (curStatus newStatus nextStatus : Nat) (acc suspNeg : Bool)
    (hAdv : validateStatusWrite curStatus newStatus acc suspNeg = .advanced nextStatus)
    (hFok : statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK = true) :
    (curStatus = STATUS_INIT_DRIVER ∧ newStatus = STATUS_INIT_FEATURES_OK) ∨
    curStatus = STATUS_INIT_FEATURES_OK := by
  cases (validateStatusWrite_iff_rel curStatus newStatus acc suspNeg (.advanced nextStatus)).mp hAdv with
  | advance_ack => exact absurd hFok (by decide)
  | advance_driver => exact absurd hFok (by decide)
  | advance_features_ok => exact Or.inl ⟨rfl, rfl⟩
  | advance_driver_ok => exact Or.inr rfl

private theorem stepPciReadCommon_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) (offset width : Nat) :
    (stepPciReadCommon cfg st offset width).state.featuresLocked = st.featuresLocked ∧
    (stepPciReadCommon cfg st offset width).state.driverFeatures = st.driverFeatures := by
  unfold stepPciReadCommon
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem writePciQueueAddrHalf_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) (upd : QueueSlotConfig → QueueSlotConfig) :
    (writePciQueueAddrHalf cfg st upd).state.featuresLocked = st.featuresLocked ∧
    (writePciQueueAddrHalf cfg st upd).state.driverFeatures = st.driverFeatures := by
  unfold writePciQueueAddrHalf
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · exact ⟨updatePciQueue_featuresLocked cfg st st.queueSelect upd,
               updatePciQueue_driverFeatures cfg st st.queueSelect upd⟩

private theorem stepPci_preserves_profile_features_locked {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (st : PciState) (act : PciAction)
    (hTInv : PciInv cfg st)
    (hPrev : st.featuresLocked = true →
      proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
        st.driverFeatures cfg.featureDeps cfg.sriovCap = true)
    (hGuard : ∀ offset width val, act = .writeCommon offset width val →
      offset = PCI_COMMON_STATUS → width = 1 →
      st.status = STATUS_INIT_DRIVER → val = STATUS_INIT_FEATURES_OK →
      proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
        st.driverFeatures cfg.featureDeps cfg.sriovCap = true) :
    (stepPci cfg st act).state.featuresLocked = true →
    proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
      (stepPci cfg st act).state.driverFeatures cfg.featureDeps cfg.sriovCap = true := by
  cases act with
  | readCommon offset width =>
    have hEq := stepPciReadCommon_features_unchanged cfg st offset width
    simpa [stepPci, hEq.1, hEq.2] using hPrev
  | readIsr => exact hPrev
  | notifyQueue width rawVal =>
    unfold stepPci; dsimp only
    repeat (first | exact hPrev | split)
  | readDeviceConfig offset width =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases st.configSpace.readLE? offset width <;> exact hPrev
  | writeDeviceConfig offset width val =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases st.configSpace.writeLE? offset width val <;> exact hPrev
  | deviceUpdateConfig offset newBytes =>
    unfold stepPci; dsimp only
    split
    · cases (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
      | none => exact hPrev
      | some _ => exact hPrev
    · cases st.configSpace.deviceUpdate? offset newBytes with
      | none => exact hPrev
      | some cs' =>
        dsimp only; split
        · have hEq := deliverPciConfigIrq_features_unchanged cfg { st with configSpace := cs' }
          simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
        · exact hPrev
  | deviceSignalUsed qIdx =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases lookupPciQueue? cfg st qIdx with
      | none => exact hPrev
      | some q =>
        dsimp only; split
        · have hEq := deliverPciQueueIrq_features_unchanged cfg st qIdx
          simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
        · exact hPrev
  | deviceSignalNeedsReset =>
    have hEq := stepPci_deviceSignalNeedsReset_features_unchanged cfg st
    simpa [hEq.1, hEq.2] using hPrev
  | completeQueueReset qIdx =>
    unfold stepPci; dsimp only
    split
    · exact hPrev
    · cases lookupPciQueue? cfg st qIdx with
      | none => exact hPrev
      | some _ =>
        dsimp only; split
        · simpa [PciStepOutcome.state, updatePciQueue_featuresLocked,
            updatePciQueue_driverFeatures] using hPrev
        · exact hPrev
  | deviceCompleteSuspend succeeded =>
    unfold stepPci; dsimp only
    split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEq := deliverPciConfigIrq_features_unchanged cfg
          { st with status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET, suspendTransition := .none, deferredConfigChange := false, pendingConfigSpace := none }
        simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
      · simp only [↓reduceIte]; exact hPrev
    · exact hPrev
  | deviceCompleteResume succeeded =>
    unfold stepPci; dsimp only
    split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEq := deliverPciConfigIrq_features_unchanged cfg
          ({ st with status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET, suspendTransition := .none, deferredConfigChange := false, pendingConfigSpace := none })
        simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
      · simp only [↓reduceIte]
        split
        · have hEq := deliverPciConfigIrq_features_unchanged cfg
            ({ st with status := STATUS_INIT_DRIVER_OK, suspendTransition := .none, deferredConfigChange := false, configSpace := st.pendingConfigSpace.getD st.configSpace, pendingConfigSpace := none })
          simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
        · exact hPrev
    · exact hPrev
  | writeCommon offset width val =>
    simp only [stepPci]
    unfold stepPciWriteCommon
    split
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · split <;> exact hPrev
    · split <;> exact hPrev
    · cases hCan : (!canWriteDriverFeatures st.status || st.featuresLocked) with
      | true => simp only [↓reduceIte]; exact hPrev
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
        simp only [Bool.or_eq_false_iff] at hCan
        intro hL
        simp [hCan.2] at hL
    · split <;> exact hPrev
    · dsimp only
      cases hVal : validateStatusWrite st.status val
          (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
           driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)
          (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) with
      | reset =>
        intro hL; simp [PciStepOutcome.state, resetPciState, initPciState] at hL
      | suspendRequested _ | resumeRequested _ | failedLatched _ | featuresOkRejected _ | rejected _ => exact hPrev
      | advanced nextStatus =>
        intro hL
        simp only [PciStepOutcome.state, Bool.or_eq_true] at hL ⊢
        rcases hL with hOld | hFok
        · exact hPrev hOld
        · rcases validateStatusWrite_advanced_featuresOk_cases st.status val nextStatus _ _ hVal hFok with
            ⟨hStDrv, hNewFok⟩ | hStFok
          · exact hGuard 0x14 1 val rfl rfl rfl hStDrv hNewFok
          · have hWasLocked : st.featuresLocked = true :=
              hTInv.2.1 (by rw [hStFok]; decide)
            exact hPrev hWasLocked
    · split <;> exact hPrev
    · cases lookupPciQueue? cfg st st.queueSelect with
      | none => exact hPrev
      | some _ =>
        dsimp only
        repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)
    · split
      · exact hPrev
      · cases lookupPciQueue? cfg st st.queueSelect with
        | none => exact hPrev
        | some _ =>
          dsimp only
          repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)
    · repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split | (cases lookupPciQueue? cfg st st.queueSelect with | none => exact hPrev | some _ => dsimp only; repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)))
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with descLo := val % U32_MOD })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with descHi := val % U32_MOD })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with driverLo := val % U32_MOD })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with driverHi := val % U32_MOD })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with deviceLo := val % U32_MOD })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with deviceHi := val % U32_MOD })
      simpa [hEq.1, hEq.2] using hPrev
    · repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split | (cases lookupPciQueue? cfg st st.queueSelect with | none => exact hPrev | some _ => dsimp only; repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)))
    · exact hPrev

private theorem stepPciBridged_preserves_profile_features_locked {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (bs : PciBridgedState) (act : PciAction) (memAvailIdx : Option UInt16)
    (hTInv : PciInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true →
      proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true)
    (hGuard : ∀ offset width val, act = .writeCommon offset width val →
      offset = PCI_COMMON_STATUS → width = 1 →
      bs.transport.status = STATUS_INIT_DRIVER → val = STATUS_INIT_FEATURES_OK →
      proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true) :
    (stepPciBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
      (stepPciBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true := by
  have hStep := stepPci_preserves_profile_features_locked proto cfg bs.transport act hTInv hPrev hGuard
  unfold stepPciBridged
  cases hOut : stepPci cfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hStep; exact hStep
  | ok t' =>
    rw [hOut] at hStep; dsimp only [PciStepOutcome.state] at hStep
    cases act with
    | writeCommon offset width val =>
      dsimp only
      split
      · exact hStep
      · split
        · cases lookupPciQueue? cfg t' bs.transport.queueSelect <;> exact hStep
        · exact hStep
    | notifyQueue width rawVal =>
      dsimp only
      cases resolvePciNotifyQueueIdx cfg t' rawVal with
      | none => exact hStep
      | some qIdx =>
        dsimp only
        cases lookupActiveQueue bs.activeQueues qIdx with
        | none => exact hStep
        | some aq =>
          cases aq with
          | split st =>
            have hQ := stepPciBridgedQueueOp_features_unchanged cfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx
              (.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) rawVal st memAvailIdx))
            simpa [hQ.1, hQ.2] using hStep
          | packed st =>
            have hQ := stepPciBridgedQueueOp_features_unchanged cfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx
              (.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) rawVal st))
            simpa [hQ.1, hQ.2] using hStep
    | completeQueueReset _ | readCommon _ _ | readIsr | readDeviceConfig _ _
    | writeDeviceConfig _ _ _ | deviceSignalUsed _ | deviceUpdateConfig _ _ | deviceSignalNeedsReset
    | deviceCompleteResume _ =>
      exact hStep
    | deviceCompleteSuspend _ =>
      dsimp only; split
      · exact hPrev
      · exact hStep

private theorem stepMmioRead_features_unchanged
    (cfg : MmioDeviceConfig) (st : MmioState) (offset width : Nat) :
    (stepMmioRead cfg st offset width).state.featuresLocked = st.featuresLocked ∧
    (stepMmioRead cfg st offset width).state.driverFeatures = st.driverFeatures := by
  unfold stepMmioRead
  repeat (first | exact ⟨rfl, rfl⟩ | split | (cases st.configSpace.readLE? (offset - MMIO_REG_CONFIG_BASE) width <;> exact ⟨rfl, rfl⟩) | (cases st.queues[st.queueSelect]? <;> exact ⟨rfl, rfl⟩) | (cases st.shmRegions[st.shmSel]? <;> exact ⟨rfl, rfl⟩))

private theorem writeMmioQueueAddrHalf_features_unchanged
    (st : MmioState) (upd : QueueSlotConfig → QueueSlotConfig) :
    (writeMmioQueueAddrHalf st upd).state.featuresLocked = st.featuresLocked ∧
    (writeMmioQueueAddrHalf st upd).state.driverFeatures = st.driverFeatures := by
  unfold writeMmioQueueAddrHalf
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem stepMmio_preserves_profile_features_locked {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction)
    (hTInv : MmioInv cfg st)
    (hPrev : st.featuresLocked = true →
      proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
        st.driverFeatures cfg.featureDeps false = true)
    (hGuard : ∀ offset width val, act = .writeReg offset width val →
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      offset = MMIO_REG_STATUS → width = 4 →
      st.status = STATUS_INIT_DRIVER → val % U32_MOD = STATUS_INIT_FEATURES_OK →
      proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
        st.driverFeatures cfg.featureDeps false = true) :
    (stepMmio cfg st act).state.featuresLocked = true →
    proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
      (stepMmio cfg st act).state.driverFeatures cfg.featureDeps false = true := by
  cases act with
  | readReg offset width =>
    have hEq := stepMmioRead_features_unchanged cfg st offset width
    simpa [stepMmio, hEq.1, hEq.2] using hPrev
  | deviceSignalUsed qIdx =>
    unfold stepMmio; dsimp only; split
    · exact hPrev
    · cases st.queues[qIdx]? with
      | none => exact hPrev
      | some _ => dsimp only; split <;> exact hPrev
  | deviceUpdateConfig offset newBytes =>
    unfold stepMmio; dsimp only
    split
    · exact hPrev
    · split
      · cases (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
        | none => exact hPrev
        | some _ => exact hPrev
      · cases st.configSpace.deviceUpdate? offset newBytes with
        | none => exact hPrev
        | some _ =>
          dsimp only
          split <;> exact hPrev
  | deviceSignalNeedsReset =>
    exact hPrev
  | completeQueueReset qIdx =>
    unfold stepMmio; dsimp only
    split
    · exact hPrev
    · cases st.queues[qIdx]? with
      | none => exact hPrev
      | some _ => dsimp only; split <;> exact hPrev
  | deviceCompleteSuspend succeeded =>
    unfold stepMmio; dsimp only
    split
    · cases succeeded <;> exact hPrev
    · exact hPrev
  | deviceCompleteResume succeeded =>
    unfold stepMmio; dsimp only
    split
    · cases succeeded <;> exact hPrev
    · exact hPrev
  | writeReg offset width val =>
    unfold stepMmio stepMmioWrite
    by_cases hPh : cfg.deviceId = MMIO_DEVICE_ID_PLACEHOLDER
    · simp only [hPh, beq_self_eq_true, ↓reduceIte]; exact hPrev
    · have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hPh
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · exact hPrev
        · cases st.configSpace.writeLE? (offset - MMIO_REG_CONFIG_BASE) width val <;> exact hPrev
      · split
        · exact hPrev
        · rename_i hWA
          have hW4 : width = 4 := by
            by_cases h : width = 4
            · exact h
            · exfalso; apply hWA; simp [h]
          split
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · split <;> exact hPrev
          · cases hCan : (!canWriteDriverFeatures st.status || st.featuresLocked) with
            | true => simp only [↓reduceIte]; exact hPrev
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
              simp only [Bool.or_eq_false_iff] at hCan
              intro hL; simp [hCan.2] at hL
          · split <;> exact hPrev
          · split <;> exact hPrev
          · cases st.queues[st.queueSelect]? with
            | none => exact hPrev
            | some _ => dsimp only; repeat (first | exact hPrev | split)
          · cases st.queues[st.queueSelect]? with
            | none => exact hPrev
            | some _ => dsimp only; repeat (first | exact hPrev | split)
          · split
            · exact hPrev
            · repeat (first | exact hPrev | split)
          · split <;> exact hPrev
          · cases hVal : validateStatusWrite st.status (val % U32_MOD)
                (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
                 driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
                (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) with
            | reset =>
              intro hL; simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hL
            | suspendRequested _ | resumeRequested _ | failedLatched _ | featuresOkRejected _ | rejected _ => exact hPrev
            | advanced nextStatus =>
              intro hL
              simp only [MmioStepOutcome.state, Bool.or_eq_true] at hL ⊢
              rcases hL with hOld | hFok
              · exact hPrev hOld
              · rcases validateStatusWrite_advanced_featuresOk_cases st.status (val % U32_MOD) nextStatus _ _ hVal hFok with
                  ⟨hStDrv, hNewFok⟩ | hStFok
                · exact hGuard 0x070 width val rfl hPh rfl hW4 hStDrv hNewFok
                · have hWasLocked : st.featuresLocked = true :=
                    hTInv.2.1 (by rw [hStFok]; decide)
                  exact hPrev hWasLocked
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with descLo := val % U32_MOD })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with descHi := val % U32_MOD })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with driverLo := val % U32_MOD })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with driverHi := val % U32_MOD })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with deviceLo := val % U32_MOD })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with deviceHi := val % U32_MOD })
            simpa [hEq.1, hEq.2] using hPrev
          · split <;> exact hPrev
          · repeat (first | exact hPrev | split | (cases st.queues[st.queueSelect]? <;> exact hPrev))
          · exact hPrev

private theorem stepMmioBridged_preserves_profile_features_locked {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (bs : MmioBridgedState) (act : MmioAction) (memAvailIdx : Option UInt16)
    (hTInv : MmioInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true →
      proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps false = true)
    (hGuard : ∀ offset width val, act = .writeReg offset width val →
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      offset = MMIO_REG_STATUS → width = 4 →
      bs.transport.status = STATUS_INIT_DRIVER → val % U32_MOD = STATUS_INIT_FEATURES_OK →
      proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps false = true) :
    (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
      (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures cfg.featureDeps false = true := by
  have hStep := stepMmio_preserves_profile_features_locked proto cfg bs.transport act hTInv hPrev hGuard
  unfold stepMmioBridged
  cases hOut : stepMmio cfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hStep; exact hStep
  | ok t' =>
    rw [hOut] at hStep; dsimp only [MmioStepOutcome.state] at hStep
    cases act with
    | writeReg offset width val =>
      dsimp only
      split
      · exact hStep
      · split
        · cases t'.queues[bs.transport.queueSelect]? <;> exact hStep
        · split
          · exact hStep
          · split
            · exact hStep
            · split
              · let qIdx := if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                    (decodeDriverNotify32 (val % U32_MOD)).vqId else val % U32_MOD
                cases lookupActiveQueue bs.activeQueues qIdx with
                | none => exact hStep
                | some aq =>
                  cases aq with
                  | split st =>
                    have hQ := stepMmioBridgedQueueOp_features_unchanged cfg pol
                      { transport := t', activeQueues := bs.activeQueues }
                      (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                        (decodeDriverNotify32 (val % U32_MOD)).vqId else val % U32_MOD)
                      (.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st memAvailIdx))
                    rw [hQ.1, hQ.2]; exact hStep
                  | packed st =>
                    have hQ := stepMmioBridgedQueueOp_features_unchanged cfg pol
                      { transport := t', activeQueues := bs.activeQueues }
                      (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                        (decodeDriverNotify32 (val % U32_MOD)).vqId else val % U32_MOD)
                      (.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st))
                    rw [hQ.1, hQ.2]; exact hStep
              · exact hStep
    | completeQueueReset _ | readReg _ _ | deviceSignalUsed _ | deviceUpdateConfig _ _ | deviceSignalNeedsReset
    | deviceCompleteResume _ =>
      exact hStep
    | deviceCompleteSuspend _ =>
      dsimp only; split
      · exact hPrev
      · exact hStep

/-! ## 4. Full Inductive Device Invariants (`PciDeviceInv` & `MmioDeviceInv`) -/

/-- Full inductive invariant for a bridged VirtIO 1.4 PCI device (§4.1, §5):
    1. Static transport configuration complies with `proto.profile` (`pciConfigValid`).
    2. Phase 2 `PciBridgedInv cfg ds.bridged` holds (including Phase 1a `layoutWF` on enabled queues).
    3. Every in-flight Split/Packed request's writable ranges lie within guest RAM `cfg.ram`.
    4. Once `FEATURES_OK` locks features (`featuresLocked = true`), `driverFeatures` satisfies
       `proto.profile.acceptedFeaturesValid` (including all `deviceFeatureDeps`, §2.2, §6). -/
@[expose] def PciDeviceInv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (ds : PciDeviceState σ) : Prop :=
  proto.profile.pciConfigValid cfg = true ∧
  PciBridgedInv cfg ds.bridged ∧
  (∀ p ∈ ds.bridged.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
  (ds.bridged.transport.featuresLocked = true →
    proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
      ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true)

/-- Full inductive invariant for a bridged VirtIO 1.4 MMIO device (§4.2, §5):
    1. Static transport configuration complies with `proto.profile` (`mmioConfigValid`).
    2. Phase 2 `MmioBridgedInv cfg ds.bridged` holds (including Phase 1a `layoutWF` on enabled queues).
    3. Every in-flight Split/Packed request's writable ranges lie within guest RAM `cfg.ram`.
    4. Once `FEATURES_OK` locks features (`featuresLocked = true`), `driverFeatures` satisfies
       `proto.profile.acceptedFeaturesValid` (including all `deviceFeatureDeps`, §2.2, §6). -/
@[expose] def MmioDeviceInv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (ds : MmioDeviceState σ) : Prop :=
  proto.profile.mmioConfigValid cfg = true ∧
  MmioBridgedInv cfg ds.bridged ∧
  (∀ p ∈ ds.bridged.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
  (ds.bridged.transport.featuresLocked = true →
    proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
      ds.bridged.transport.driverFeatures cfg.featureDeps false = true)

theorem initPciDeviceState_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hCfg : proto.profile.pciConfigValid cfg = true) :
    PciDeviceInv proto cfg (initPciDeviceState proto cfg mem) :=
  ⟨hCfg, initPciBridgedState_inv cfg, (fun _ hp => by cases hp),
    (fun h => by simp [initPciDeviceState, initPciBridgedState, initPciState] at h)⟩

theorem initMmioDeviceState_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hCfg : proto.profile.mmioConfigValid cfg = true) :
    MmioDeviceInv proto cfg (initMmioDeviceState proto cfg mem) :=
  ⟨hCfg, initMmioBridgedState_inv cfg, (fun _ hp => by cases hp),
    (fun h => by simp [initMmioDeviceState, initMmioBridgedState, initMmioState] at h)⟩

theorem stepPciDevicePopSplit_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv proto cfg ds)
    (qIdx : Nat) (availIdx availHead : UInt16) (directDescs indDescs : List (Nat × SplitDesc)) :
    PciDeviceInv proto cfg (stepPciDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs).1 := by
  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.popAvail availIdx availHead directDescs indDescs))
  exact ⟨hInv.1,
    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepPciDevicePopSplit, hF.1, hF.2] using hInv.2.2.2⟩

theorem stepPciDeviceCompleteSplit_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv proto cfg ds)
    (qIdx : Nat) (headIdx : UInt16) :
    PciDeviceInv proto cfg (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 := by
  have hQInv : ∀ op, PciDeviceInv proto cfg
      { ds with bridged := (stepPciBridgedQueueOp cfg pol ds.bridged qIdx op).1 } := by
    intro op
    have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx op
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx op,
      stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepPciDeviceCompleteSplit
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none =>
    dsimp only; split <;> exact hInv
  | some q =>
    dsimp only
    split
    · split <;> exact hInv
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hInv
      | some aq =>
        cases aq with
        | packed _ => exact hInv
        | split st =>
          dsimp only
          split
          · exact hInv
          · simp only [lookupSplitInFlight, hLook]
            cases st.inFlight.find? (fun r => r.headIdx == headIdx) with
            | none =>
              dsimp only
              split <;> exact hQInv _
            | some req =>
              dsimp only
              split
              · split <;> exact hQInv _
              · cases execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | faulted devState' mem' reason =>
                  dsimp only
                  have hL := latchPciDeviceFault_preserves_inv cfg qIdx hInv.2.1 hInv.2.2.1
                  have hF := latchPciDeviceFault_features_unchanged cfg ds.bridged qIdx
                  exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
                | completed devState' mem' usedLen =>
                  dsimp only
                  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
                    (.split (.completeUsed headIdx usedLen))
                  split <;> exact ⟨hInv.1,
                    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
                    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
                    by simpa [hF.1, hF.2] using hInv.2.2.2⟩

theorem stepPciDeviceCheckSplitNotify_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv proto cfg ds)
    (qIdx : Nat) (availFlags usedEvent : UInt16) :
    PciDeviceInv proto cfg (stepPciDeviceCheckSplitNotify cfg pol ds qIdx availFlags usedEvent).1 := by
  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.checkUsedNotify availFlags usedEvent))
  exact ⟨hInv.1,
    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepPciDeviceCheckSplitNotify, hF.1, hF.2] using hInv.2.2.2⟩

theorem stepPciDevicePopPacked_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv proto cfg ds)
    (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc)) :
    PciDeviceInv proto cfg (stepPciDevicePopPacked cfg pol ds qIdx directDescs indDescs).1 := by
  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.popAvail directDescs indDescs))
  exact ⟨hInv.1,
    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepPciDevicePopPacked, hF.1, hF.2] using hInv.2.2.2⟩

theorem stepPciDeviceCompletePacked_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv proto cfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    PciDeviceInv proto cfg (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 := by
  have hQInv : ∀ op, PciDeviceInv proto cfg
      { ds with bridged := (stepPciBridgedQueueOp cfg pol ds.bridged qIdx op).1 } := by
    intro op
    have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx op
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx op,
      stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepPciDeviceCompletePacked
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none =>
    dsimp only; split <;> exact hInv
  | some q =>
    dsimp only
    split
    · split <;> exact hInv
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hInv
      | some aq =>
        cases aq with
        | split _ => exact hInv
        | packed st =>
          dsimp only
          split
          · exact hInv
          · simp only [lookupPackedInFlight, hLook]
            cases st.inFlight.find? (fun r => r.bufferId == bufferId) with
            | none =>
              dsimp only
              split <;> exact hQInv _
            | some req =>
              dsimp only
              split
              · split <;> exact hQInv _
              · cases execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | faulted devState' mem' reason =>
                  dsimp only
                  have hL := latchPciDeviceFault_preserves_inv cfg qIdx hInv.2.1 hInv.2.2.1
                  have hF := latchPciDeviceFault_features_unchanged cfg ds.bridged qIdx
                  exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
                | completed devState' mem' usedLen =>
                  dsimp only
                  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
                    (.packed (.completeUsed bufferId usedLen))
                  split <;> exact ⟨hInv.1,
                    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
                    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
                    by simpa [hF.1, hF.2] using hInv.2.2.2⟩

theorem stepPciDeviceCheckPackedNotify_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv proto cfg ds)
    (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex) :
    PciDeviceInv proto cfg (stepPciDeviceCheckPackedNotify cfg pol ds qIdx mode eventOff).1 := by
  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.checkUsedNotify mode eventOff))
  exact ⟨hInv.1,
    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepPciDeviceCheckPackedNotify, hF.1, hF.2] using hInv.2.2.2⟩

theorem serveSplit_step_prop {S : Type} {P : S → Prop}
    (popRes : S × DeviceQueueOutcome)
    (comp : SplitInFlightReq → S × DeviceQueueOutcome)
    (notif : S → S × DeviceQueueOutcome)
    (h1 : P popRes.1)
    (h2 : ∀ req, popRes.2 = .poppedSplit req → P (comp req).1)
    (h3 : ∀ req elem usedLen, popRes.2 = .poppedSplit req →
      (comp req).2 = .completedSplit elem usedLen → P (notif (comp req).1).1) :
    P (match popRes.2 with
      | .poppedSplit req =>
        match (comp req).2 with
        | .completedSplit elem usedLen =>
          match (notif (comp req).1).2 with
          | .notified _ irq => ((notif (comp req).1).1, DeviceQueueOutcome.servedSplit elem usedLen irq)
          | .queueFaulted reason cfgIrq => ((notif (comp req).1).1, DeviceQueueOutcome.queueFaulted reason cfgIrq)
          | _ => ((notif (comp req).1).1, DeviceQueueOutcome.servedSplit elem usedLen false)
        | _ => comp req
      | _ => popRes).1 := by
  cases hPop : popRes.2 with
  | poppedSplit req =>
    dsimp only
    cases hComp : (comp req).2 with
    | completedSplit elem usedLen =>
      dsimp only
      cases (notif (comp req).1).2 <;> exact h3 req elem usedLen hPop hComp
    | _ => exact h2 req hPop
  | _ => exact h1

theorem servePacked_step_prop {S : Type} {P : S → Prop}
    (popRes : S × DeviceQueueOutcome)
    (comp : PackedInFlightReq → S × DeviceQueueOutcome)
    (notif : S → S × DeviceQueueOutcome)
    (h1 : P popRes.1)
    (h2 : ∀ req, popRes.2 = .poppedPacked req → P (comp req).1)
    (h3 : ∀ req bid written usedIdx, popRes.2 = .poppedPacked req →
      (comp req).2 = .completedPacked bid written usedIdx → P (notif (comp req).1).1) :
    P (match popRes.2 with
      | .poppedPacked req =>
        match (comp req).2 with
        | .completedPacked bid written usedIdx =>
          match (notif (comp req).1).2 with
          | .notified _ irq => ((notif (comp req).1).1, DeviceQueueOutcome.servedPacked bid written usedIdx irq)
          | .queueFaulted reason cfgIrq => ((notif (comp req).1).1, DeviceQueueOutcome.queueFaulted reason cfgIrq)
          | _ => ((notif (comp req).1).1, DeviceQueueOutcome.servedPacked bid written usedIdx false)
        | _ => comp req
      | _ => popRes).1 := by
  cases hPop : popRes.2 with
  | poppedPacked req =>
    dsimp only
    cases hComp : (comp req).2 with
    | completedPacked bid written usedIdx =>
      dsimp only
      cases (notif (comp req).1).2 <;> exact h3 req bid written usedIdx hPop hComp
    | _ => exact h2 req hPop
  | _ => exact h1

theorem stepPciDeviceQueue_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv proto cfg ds)
    (act : DeviceQueueAction) :
    PciDeviceInv proto cfg (stepPciDeviceQueue proto cfg pol ds act).1 := by
  cases act with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    exact stepPciDevicePopSplit_preserves_inv proto cfg pol hInv qIdx aIdx aHead dDescs iDescs
  | completeSplit qIdx headIdx =>
    exact stepPciDeviceCompleteSplit_preserves_inv proto cfg pol hInv qIdx headIdx
  | checkSplitNotify qIdx aFlags uEv =>
    exact stepPciDeviceCheckSplitNotify_preserves_inv proto cfg pol hInv qIdx aFlags uEv
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    have h1 := stepPciDevicePopSplit_preserves_inv proto cfg pol hInv qIdx aIdx aHead dDescs iDescs
    exact serveSplit_step_prop
      (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
      (fun req => stepPciDeviceCompleteSplit proto cfg pol
        (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
      (fun s => stepPciDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
      h1
      (fun req _ => stepPciDeviceCompleteSplit_preserves_inv proto cfg pol h1 qIdx req.headIdx)
      (fun req _ _ _ _ =>
        stepPciDeviceCheckSplitNotify_preserves_inv proto cfg pol
          (stepPciDeviceCompleteSplit_preserves_inv proto cfg pol h1 qIdx req.headIdx) qIdx aFlags uEv)
  | popPacked qIdx dDescs iDescs =>
    exact stepPciDevicePopPacked_preserves_inv proto cfg pol hInv qIdx dDescs iDescs
  | completePacked qIdx bufId =>
    exact stepPciDeviceCompletePacked_preserves_inv proto cfg pol hInv qIdx bufId
  | checkPackedNotify qIdx mode evOff =>
    exact stepPciDeviceCheckPackedNotify_preserves_inv proto cfg pol hInv qIdx mode evOff
  | servePacked qIdx dDescs iDescs mode evOff =>
    have h1 := stepPciDevicePopPacked_preserves_inv proto cfg pol hInv qIdx dDescs iDescs
    exact servePacked_step_prop
      (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs)
      (fun req => stepPciDeviceCompletePacked proto cfg pol
        (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
      (fun s => stepPciDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
      h1
      (fun req _ => stepPciDeviceCompletePacked_preserves_inv proto cfg pol h1 qIdx req.bufferId)
      (fun req _ _ _ _ _ =>
        stepPciDeviceCheckPackedNotify_preserves_inv proto cfg pol
          (stepPciDeviceCompletePacked_preserves_inv proto cfg pol h1 qIdx req.bufferId) qIdx mode evOff)

theorem stepPciDevice_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv proto cfg ds)
    (act : PciDeviceAction) :
    PciDeviceInv proto cfg (stepPciDevice proto cfg pol ds act).1 := by
  cases act with
  | transport tAct memAvailIdx =>
    unfold stepPciDevice
    cases tAct with
    | deviceUpdateConfig offset newBytes =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · exact ⟨hInv.1,
          stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepPciBridged_preserves_profile_features_locked proto cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
    | writeCommon offset width val =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · rename_i hNotBlocked
        have hGuard : ∀ off w v, PciAction.writeCommon offset width val = .writeCommon off w v →
            off = PCI_COMMON_STATUS → w = 1 →
            ds.bridged.transport.status = STATUS_INIT_DRIVER → v = STATUS_INIT_FEATURES_OK →
            proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true := by
          intro off w v hEq hOff hW hSt hVal
          cases hEq
          simp only [hOff, hW, hSt, hVal, beq_self_eq_true, Bool.true_and,
            Bool.not_eq_true'] at hNotBlocked
          cases hP : (proto.profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
            proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) with
          | false => exact False.elim (hNotBlocked hP)
          | true => exact (Bool.and_eq_true _ _).mp hP |>.2
        exact ⟨hInv.1,
          stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepPciBridged_preserves_profile_features_locked proto cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 hGuard⟩
    | _ =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hInv.1,
        stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
        stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
        stepPciBridged_preserves_profile_features_locked proto cfg pol ds.bridged _ memAvailIdx
          hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
  | queue qAct =>
    exact stepPciDeviceQueue_preserves_inv proto cfg pol hInv qAct

/-- **Inductive PCI Device Trace Invariant Preservation (§4.1, §5)**:
    any finite sequence of `PciDeviceAction`s starting from a valid `PciDeviceInv` state
    preserves `PciDeviceInv`. -/
theorem T_pciDevice_trace_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (acts : List PciDeviceAction)
    (hInv : PciDeviceInv proto cfg ds) :
    PciDeviceInv proto cfg (runPciDeviceTrace proto cfg pol ds acts).1 := by
  have hFold : ∀ (xs : List PciDeviceAction) (cur : PciDeviceState σ) (acc : List PciDeviceStepResult),
      PciDeviceInv proto cfg cur →
      PciDeviceInv proto cfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepPciDevice proto cfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepPciDevice_preserves_inv proto cfg pol h a)
  exact hFold acts ds [] hInv

theorem stepMmioDevicePopSplit_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv proto cfg ds)
    (qIdx : Nat) (availIdx availHead : UInt16) (directDescs indDescs : List (Nat × SplitDesc)) :
    MmioDeviceInv proto cfg (stepMmioDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.popAvail availIdx availHead directDescs indDescs))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDevicePopSplit, hF.1, hF.2] using hInv.2.2.2⟩

theorem stepMmioDeviceCompleteSplit_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv proto cfg ds)
    (qIdx : Nat) (headIdx : UInt16) :
    MmioDeviceInv proto cfg (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 := by
  have hQInv : ∀ op, MmioDeviceInv proto cfg
      { ds with bridged := (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx op).1 } := by
    intro op
    have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx op
    exact ⟨hInv.1,
      stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx op,
      stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepMmioDeviceCompleteSplit
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none =>
    dsimp only; split <;> exact hInv
  | some q =>
    dsimp only
    split
    · split <;> exact hInv
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hInv
      | some aq =>
        cases aq with
        | packed _ => exact hInv
        | split st =>
          dsimp only
          split
          · exact hInv
          · simp only [lookupSplitInFlight, hLook]
            cases st.inFlight.find? (fun r => r.headIdx == headIdx) with
            | none =>
              dsimp only
              split <;> exact hQInv _
            | some req =>
              dsimp only
              split
              · split <;> exact hQInv _
              · cases execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | faulted devState' mem' reason =>
                  dsimp only
                  have hL := latchMmioDeviceFault_preserves_inv cfg qIdx hInv.2.1 hInv.2.2.1
                  have hF := latchMmioDeviceFault_features_unchanged cfg ds.bridged qIdx
                  exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
                | completed devState' mem' usedLen =>
                  dsimp only
                  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
                    (.split (.completeUsed headIdx usedLen))
                  split <;> exact ⟨hInv.1,
                    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
                    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
                    by simpa [hF.1, hF.2] using hInv.2.2.2⟩

theorem stepMmioDeviceCheckSplitNotify_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv proto cfg ds)
    (qIdx : Nat) (availFlags usedEvent : UInt16) :
    MmioDeviceInv proto cfg (stepMmioDeviceCheckSplitNotify cfg pol ds qIdx availFlags usedEvent).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.checkUsedNotify availFlags usedEvent))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDeviceCheckSplitNotify, hF.1, hF.2] using hInv.2.2.2⟩

theorem stepMmioDevicePopPacked_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv proto cfg ds)
    (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc)) :
    MmioDeviceInv proto cfg (stepMmioDevicePopPacked cfg pol ds qIdx directDescs indDescs).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.popAvail directDescs indDescs))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDevicePopPacked, hF.1, hF.2] using hInv.2.2.2⟩

theorem stepMmioDeviceCompletePacked_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv proto cfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    MmioDeviceInv proto cfg (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 := by
  have hQInv : ∀ op, MmioDeviceInv proto cfg
      { ds with bridged := (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx op).1 } := by
    intro op
    have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx op
    exact ⟨hInv.1,
      stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx op,
      stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepMmioDeviceCompletePacked
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none =>
    dsimp only; split <;> exact hInv
  | some q =>
    dsimp only
    split
    · split <;> exact hInv
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hInv
      | some aq =>
        cases aq with
        | split _ => exact hInv
        | packed st =>
          dsimp only
          split
          · exact hInv
          · simp only [lookupPackedInFlight, hLook]
            cases st.inFlight.find? (fun r => r.bufferId == bufferId) with
            | none =>
              dsimp only
              split <;> exact hQInv _
            | some req =>
              dsimp only
              split
              · split <;> exact hQInv _
              · cases execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | faulted devState' mem' reason =>
                  dsimp only
                  have hL := latchMmioDeviceFault_preserves_inv cfg qIdx hInv.2.1 hInv.2.2.1
                  have hF := latchMmioDeviceFault_features_unchanged cfg ds.bridged qIdx
                  exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
                | completed devState' mem' usedLen =>
                  dsimp only
                  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
                    (.packed (.completeUsed bufferId usedLen))
                  split <;> exact ⟨hInv.1,
                    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
                    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
                    by simpa [hF.1, hF.2] using hInv.2.2.2⟩

theorem stepMmioDeviceCheckPackedNotify_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv proto cfg ds)
    (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex) :
    MmioDeviceInv proto cfg (stepMmioDeviceCheckPackedNotify cfg pol ds qIdx mode eventOff).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.checkUsedNotify mode eventOff))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDeviceCheckPackedNotify, hF.1, hF.2] using hInv.2.2.2⟩

theorem stepMmioDeviceQueue_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv proto cfg ds)
    (act : DeviceQueueAction) :
    MmioDeviceInv proto cfg (stepMmioDeviceQueue proto cfg pol ds act).1 := by
  cases act with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    exact stepMmioDevicePopSplit_preserves_inv proto cfg pol hInv qIdx aIdx aHead dDescs iDescs
  | completeSplit qIdx headIdx =>
    exact stepMmioDeviceCompleteSplit_preserves_inv proto cfg pol hInv qIdx headIdx
  | checkSplitNotify qIdx aFlags uEv =>
    exact stepMmioDeviceCheckSplitNotify_preserves_inv proto cfg pol hInv qIdx aFlags uEv
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    have h1 := stepMmioDevicePopSplit_preserves_inv proto cfg pol hInv qIdx aIdx aHead dDescs iDescs
    exact serveSplit_step_prop
      (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
      (fun req => stepMmioDeviceCompleteSplit proto cfg pol
        (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
      (fun s => stepMmioDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
      h1
      (fun req _ => stepMmioDeviceCompleteSplit_preserves_inv proto cfg pol h1 qIdx req.headIdx)
      (fun req _ _ _ _ =>
        stepMmioDeviceCheckSplitNotify_preserves_inv proto cfg pol
          (stepMmioDeviceCompleteSplit_preserves_inv proto cfg pol h1 qIdx req.headIdx) qIdx aFlags uEv)
  | popPacked qIdx dDescs iDescs =>
    exact stepMmioDevicePopPacked_preserves_inv proto cfg pol hInv qIdx dDescs iDescs
  | completePacked qIdx bufId =>
    exact stepMmioDeviceCompletePacked_preserves_inv proto cfg pol hInv qIdx bufId
  | checkPackedNotify qIdx mode evOff =>
    exact stepMmioDeviceCheckPackedNotify_preserves_inv proto cfg pol hInv qIdx mode evOff
  | servePacked qIdx dDescs iDescs mode evOff =>
    have h1 := stepMmioDevicePopPacked_preserves_inv proto cfg pol hInv qIdx dDescs iDescs
    exact servePacked_step_prop
      (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs)
      (fun req => stepMmioDeviceCompletePacked proto cfg pol
        (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
      (fun s => stepMmioDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
      h1
      (fun req _ => stepMmioDeviceCompletePacked_preserves_inv proto cfg pol h1 qIdx req.bufferId)
      (fun req _ _ _ _ _ =>
        stepMmioDeviceCheckPackedNotify_preserves_inv proto cfg pol
          (stepMmioDeviceCompletePacked_preserves_inv proto cfg pol h1 qIdx req.bufferId) qIdx mode evOff)

theorem stepMmioDevice_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv proto cfg ds)
    (act : MmioDeviceAction) :
    MmioDeviceInv proto cfg (stepMmioDevice proto cfg pol ds act).1 := by
  cases act with
  | transport tAct memAvailIdx =>
    unfold stepMmioDevice
    cases tAct with
    | deviceUpdateConfig offset newBytes =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · exact ⟨hInv.1,
          stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepMmioBridged_preserves_profile_features_locked proto cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
    | writeReg offset width val =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · rename_i hNotBlocked
        have hGuard : ∀ off w v, MmioAction.writeReg offset width val = .writeReg off w v →
            cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
            off = MMIO_REG_STATUS → w = 4 →
            ds.bridged.transport.status = STATUS_INIT_DRIVER → v % U32_MOD = STATUS_INIT_FEATURES_OK →
            proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps false = true := by
          intro off w v hEq hNotPh hOff hW hSt hVal
          cases hEq
          have hNeB : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hNotPh
          simp only [hNeB, hOff, hW, hSt, hVal, beq_self_eq_true, Bool.true_and,
            Bool.not_eq_true'] at hNotBlocked
          cases hP : (proto.profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
            proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps false) with
          | false => exact False.elim (hNotBlocked hP)
          | true => exact (Bool.and_eq_true _ _).mp hP |>.2
        exact ⟨hInv.1,
          stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepMmioBridged_preserves_profile_features_locked proto cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 hGuard⟩
    | _ =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hInv.1,
        stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
        stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
        stepMmioBridged_preserves_profile_features_locked proto cfg pol ds.bridged _ memAvailIdx
          hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
  | queue qAct =>
    exact stepMmioDeviceQueue_preserves_inv proto cfg pol hInv qAct

/-- **Inductive MMIO Device Trace Invariant Preservation (§4.2, §5)**:
    any finite sequence of `MmioDeviceAction`s starting from a valid `MmioDeviceInv` state
    preserves `MmioDeviceInv`. -/
theorem T_mmioDevice_trace_preserves_inv {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (acts : List MmioDeviceAction)
    (hInv : MmioDeviceInv proto cfg ds) :
    MmioDeviceInv proto cfg (runMmioDeviceTrace proto cfg pol ds acts).1 := by
  have hFold : ∀ (xs : List MmioDeviceAction) (cur : MmioDeviceState σ) (acc : List MmioDeviceStepResult),
      MmioDeviceInv proto cfg cur →
      MmioDeviceInv proto cfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepMmioDevice proto cfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepMmioDevice_preserves_inv proto cfg pol h a)
  exact hFold acts ds [] hInv

/-! ## 5. Downstream Semantic Consequence Theorems -/

/-- **PCI Full Reset Wiping Theorem (§2.4, §4.1.4.3.1)**:
    Writing `0` to PCI `device_status` from ANY state wipes ALL active queues and in-flight
    requests (`activeQueues = []`, `activeQueueInFlightCount = 0`), invokes `proto.onReset`,
    sets `status = 0`, and leaves guest `ByteMem` completely unmodified. -/
theorem T_pciDevice_reset_wipes_queues_and_resets_dev {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) :
    let res := stepPciDevice proto cfg pol ds (.transport (.writeCommon PCI_COMMON_STATUS 1 0))
    res.1.bridged.transport.status = 0 ∧
    res.1.bridged.activeQueues = [] ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    res.1.devState = proto.onReset ds.devState ∧
    res.1.mem = ds.mem := by
  have hT := (T_pci_reset_complete cfg ds.bridged.transport).1
  have hNe : (0 == STATUS_INIT_FEATURES_OK) = false := by decide
  unfold stepPciDevice stepPciBridged
  simp only [hT, hNe, beq_self_eq_true, Bool.and_self,
    Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  exact ⟨by simp [resetPciState, initPciState], trivial, rfl, trivial, trivial⟩

/-- **MMIO Full Reset Wiping Theorem (§2.4, §4.2.2.1)**:
    On any non-placeholder MMIO device (`cfg.deviceId ≠ 0`), writing `0` to MMIO `Status` wipes
    ALL active queues and in-flight requests, invokes `proto.onReset`, sets `status = 0`, and
    leaves guest `ByteMem` completely unmodified. -/
theorem T_mmioDevice_reset_wipes_queues_and_resets_dev {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
    let res := stepMmioDevice proto cfg pol ds (.transport (.writeReg MMIO_REG_STATUS 4 0))
    res.1.bridged.transport.status = 0 ∧
    res.1.bridged.activeQueues = [] ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    res.1.devState = proto.onReset ds.devState ∧
    res.1.mem = ds.mem := by
  have hT := (T_mmio_reset_complete cfg ds.bridged.transport hDev).1
  have hNe : (0 == STATUS_INIT_FEATURES_OK) = false := by decide
  unfold stepMmioDevice stepMmioBridged
  simp only [hT, hNe, Nat.zero_mod, beq_self_eq_true,
    Bool.and_self, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  exact ⟨by simp [resetMmioState, initMmioState], trivial, rfl, trivial, trivial⟩

/-- **PCI Per-Queue Reset Isolation Theorem (`VIRTIO_F_RING_RESET`, §2.6.1, §4.1.4.3.1)**:
    Completing a per-queue reset on a resetting queue `qIdx` erases `qIdx` (wiping all its
    in-flight requests), calls `proto.onQueueReset qIdx`, leaves every sibling queue `j ≠ qIdx`
    completely intact, and leaves guest `ByteMem` unmodified. -/
theorem T_pciDevice_ring_reset_wipes_inflight_and_isolates_siblings {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let res := stepPciDevice proto cfg pol ds (.transport (.completeQueueReset qIdx))
    lookupActiveQueue res.1.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue res.1.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.devState = proto.onQueueReset qIdx ds.devState ∧
    res.1.mem = ds.mem := by
  have hStep : stepPci cfg ds.bridged.transport (.completeQueueReset qIdx) =
      .ok { ds.bridged.transport with
        queues := updateListAt ds.bridged.transport.queues qIdx (QueueSlotConfig.resetQueueOnly .pci) } := by
    simp [stepPci, hCanRst, lookupPciQueue?_of_queues cfg _ hq, hRst,
      updatePciQueue_of_queues cfg _ hq]
  unfold stepPciDevice stepPciBridged
  simp only [hStep, Bool.false_eq_true, ↓reduceIte]
  exact ⟨lookupActiveQueue_erase_eq _ _,
         activeQueueInFlightCount_erase_eq _ _,
         fun j hj => lookupActiveQueue_erase_ne _ _ _ hj,
         trivial, trivial⟩

/-- **MMIO Per-Queue Reset Isolation Theorem (`VIRTIO_F_RING_RESET`, §2.6.1, §4.2.2.1)**:
    Completing a per-queue reset on a resetting MMIO queue `qIdx` erases `qIdx` (wiping all its
    in-flight requests), calls `proto.onQueueReset qIdx`, leaves every sibling queue `j ≠ qIdx`
    intact, and leaves guest `ByteMem` unmodified. -/
theorem T_mmioDevice_ring_reset_wipes_inflight_and_isolates_siblings {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let res := stepMmioDevice proto cfg pol ds (.transport (.completeQueueReset qIdx))
    lookupActiveQueue res.1.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue res.1.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.devState = proto.onQueueReset qIdx ds.devState ∧
    res.1.mem = ds.mem := by
  have hStep : stepMmio cfg ds.bridged.transport (.completeQueueReset qIdx) =
      .ok { ds.bridged.transport with
        queues := updateListAt ds.bridged.transport.queues qIdx (QueueSlotConfig.resetQueueOnly .mmio) } := by
    simp [stepMmio, hCanRst, hq, hRst]
  unfold stepMmioDevice stepMmioBridged
  simp only [hStep, Bool.false_eq_true, ↓reduceIte]
  exact ⟨lookupActiveQueue_erase_eq _ _,
         activeQueueInFlightCount_erase_eq _ _,
         fun j hj => lookupActiveQueue_erase_ne _ _ _ hj,
         trivial, trivial⟩

private theorem stepPciBridgedQueueOp_not_live
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hNotLive : isDeviceLive bs.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain bs.transport.status bs.transport.suspendTransition = false)
    (hNotRaw : op.isRawReset = false) :
    stepPciBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedNotOperational) := by
  unfold stepPciBridgedQueueOp
  cases lookupPciQueue? cfg bs.transport qIdx with
  | none => simp [hNotRaw, hNotLive, hNoDrain]
  | some q => simp [canStepBridgedQueue, hNotRaw, hNotLive, hNoDrain]

private theorem stepMmioBridgedQueueOp_not_live
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hNotLive : isDeviceLive bs.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain bs.transport.status bs.transport.suspendTransition = false)
    (hNotRaw : op.isRawReset = false) :
    stepMmioBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedNotOperational) := by
  unfold stepMmioBridgedQueueOp
  cases bs.transport.queues[qIdx]? with
  | none => simp [hNotRaw, hNotLive, hNoDrain]
  | some q => simp [canStepBridgedQueue, hNotRaw, hNotLive, hNoDrain]

/-- **PCI Pre-`DRIVER_OK` / Non-Live Gating Theorem (§2.1.2, §3.4)**:
    Whenever `isDeviceLive = false` and `isDeviceSuspendingDrain = false` (before `DRIVER_OK`,
    `STATUS_SUSPENDED`, `FAILED`, or `DEVICE_NEEDS_RESET`), EVERY `DeviceQueueAction` returns
    `.blockedNotOperational` and leaves state and guest `ByteMem` completely unchanged. -/
theorem T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let res := stepPciDevice proto cfg pol ds (.queue qAct)
    res.1.bridged = ds.bridged ∧
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    res.2 = .queueStep .blockedNotOperational := by
  cases qAct with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | completeSplit qIdx headIdx =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCompleteSplit]
    cases ds.bridged.transport.queues[qIdx]? with
    | none => simp [hNotLive, hNoDrain]
    | some q => simp [canStepBridgedQueue, hNotLive, hNoDrain]
  | checkSplitNotify qIdx aFlags uEv =>
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCheckSplitNotify,
      stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.checkUsedNotify aFlags uEv)) hNotLive hNoDrain rfl,
      classifyNotifyBridgeOutcome]
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | popPacked qIdx dDescs iDescs =>
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | completePacked qIdx bufId =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCompletePacked]
    cases ds.bridged.transport.queues[qIdx]? with
    | none => simp [hNotLive, hNoDrain]
    | some q => simp [canStepBridgedQueue, hNotLive, hNoDrain]
  | checkPackedNotify qIdx mode evOff =>
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCheckPackedNotify,
      stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.checkUsedNotify mode evOff)) hNotLive hNoDrain rfl,
      classifyNotifyBridgeOutcome]
  | servePacked qIdx dDescs iDescs mode evOff =>
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]

/-- **MMIO Pre-`DRIVER_OK` / Non-Live Gating Theorem (§2.1.2, §3.4)**:
    Whenever `isDeviceLive = false` and `isDeviceSuspendingDrain = false`, EVERY `DeviceQueueAction`
    returns `.blockedNotOperational` and leaves state and guest `ByteMem` completely unchanged. -/
theorem T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let res := stepMmioDevice proto cfg pol ds (.queue qAct)
    res.1.bridged = ds.bridged ∧
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    res.2 = .queueStep .blockedNotOperational := by
  cases qAct with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | completeSplit qIdx headIdx =>
    simp only [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCompleteSplit]
    cases ds.bridged.transport.queues[qIdx]? with
    | none => simp [hNotLive, hNoDrain]
    | some q => simp [canStepBridgedQueue, hNotLive, hNoDrain]
  | checkSplitNotify qIdx aFlags uEv =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCheckSplitNotify,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.checkUsedNotify aFlags uEv)) hNotLive hNoDrain rfl,
      classifyNotifyBridgeOutcome]
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | popPacked qIdx dDescs iDescs =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | completePacked qIdx bufId =>
    simp only [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCompletePacked]
    cases ds.bridged.transport.queues[qIdx]? with
    | none => simp [hNotLive, hNoDrain]
    | some q => simp [canStepBridgedQueue, hNotLive, hNoDrain]
  | checkPackedNotify qIdx mode evOff =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCheckPackedNotify,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.checkUsedNotify mode evOff)) hNotLive hNoDrain rfl,
      classifyNotifyBridgeOutcome]
  | servePacked qIdx dDescs iDescs mode evOff =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]

/-- **PCI Device-Fault Propagation & Halting Theorem (§2.1.2, §3.2.1)**:
    When `latchPciDeviceFault` latches a device-protocol fault on a live PCI device, it sets
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET`, delivers a PCI config-change IRQ iff
    `pciConfigIrqWillDeliver cfg ds.bridged.transport`, and halts ALL subsequent
    `DeviceQueueAction`s with `.blockedNotOperational` while leaving guest `ByteMem` intact. -/
theorem T_pciDevice_fault_propagates_needs_reset_and_halts {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (nextAct : DeviceQueueAction)
    (hLive : isDeviceLive ds.bridged.transport.status = true) :
    let (b', cfgIrq) := latchPciDeviceFault cfg ds.bridged qIdx
    let ds' : PciDeviceState σ := { ds with bridged := b' }
    statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    isDeviceLive ds'.bridged.transport.status = false ∧
    cfgIrq = pciConfigIrqWillDeliver cfg ds.bridged.transport ∧
    (stepPciDevice proto cfg pol ds' (.queue nextAct)).2 = .queueStep .blockedNotOperational ∧
    (stepPciDevice proto cfg pol ds' (.queue nextAct)).1.mem = ds.mem := by
  have hBits : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
               statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
    unfold isDeviceLive at hLive
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLive
    exact ⟨hLive.1.1.1, hLive.2⟩
  have hNrSet : statusHasBit (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
    unfold latchPciDeviceFault
    simp only [hBits.2, Bool.not_false, ↓reduceIte, stepPci, hBits.1, PciStepOutcome.state]
    have hEqSt : (deliverPciConfigIrq cfg
        { ds.bridged.transport with
          status := ds.bridged.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }).status =
        (ds.bridged.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) := by
      unfold deliverPciConfigIrq
      repeat (first | rfl | split)
    rw [hEqSt]
    unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
    rw [nat_or_64_and_64]
    decide
  have hNotLive' : isDeviceLive (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
    unfold isDeviceLive
    simp [hNrSet]
  have hNoDrain' : isDeviceSuspendingDrain (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
      (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
    unfold isDeviceSuspendingDrain
    simp [hNrSet]
  have hIrq : (latchPciDeviceFault cfg ds.bridged qIdx).2 = pciConfigIrqWillDeliver cfg ds.bridged.transport := by
    unfold latchPciDeviceFault
    simp [hBits.1, hBits.2]
  have hBlocked := T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged proto cfg pol
    { ds with bridged := (latchPciDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
  exact ⟨hNrSet, hNotLive', hIrq, hBlocked.2.2.2, hBlocked.2.1⟩

/-- **MMIO Device-Fault Propagation & Halting Theorem (§2.1.2, §3.2.1, §4.2.2)**:
    When `latchMmioDeviceFault` latches a device-protocol fault on a live MMIO device, it sets
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET` AND `MMIO_INT_CONFIG_CHANGE` (`cfgIrq = true`), and
    halts ALL subsequent `DeviceQueueAction`s with `.blockedNotOperational` while leaving
    guest `ByteMem` intact. -/
theorem T_mmioDevice_fault_propagates_needs_reset_and_halts {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (nextAct : DeviceQueueAction)
    (hLive : isDeviceLive ds.bridged.transport.status = true) :
    let (b', cfgIrq) := latchMmioDeviceFault cfg ds.bridged qIdx
    let ds' : MmioDeviceState σ := { ds with bridged := b' }
    statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    isDeviceLive ds'.bridged.transport.status = false ∧
    cfgIrq = true ∧
    (ds'.bridged.transport.interruptStatus &&& MMIO_INT_CONFIG_CHANGE) = MMIO_INT_CONFIG_CHANGE ∧
    (stepMmioDevice proto cfg pol ds' (.queue nextAct)).2 = .queueStep .blockedNotOperational ∧
    (stepMmioDevice proto cfg pol ds' (.queue nextAct)).1.mem = ds.mem := by
  have hBits : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
               statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
    unfold isDeviceLive at hLive
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLive
    exact ⟨hLive.1.1.1, hLive.2⟩
  have hNrSet : statusHasBit (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
    unfold latchMmioDeviceFault
    simp only [hBits.2, Bool.not_false, ↓reduceIte, stepMmio, MmioStepOutcome.state]
    unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
    rw [nat_or_64_and_64]
    decide
  have hNotLive' : isDeviceLive (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
    unfold isDeviceLive
    simp [hNrSet]
  have hNoDrain' : isDeviceSuspendingDrain (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
      (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
    unfold isDeviceSuspendingDrain
    simp [hNrSet]
  have hIrq : (latchMmioDeviceFault cfg ds.bridged qIdx).2 = true := by
    unfold latchMmioDeviceFault
    simp [hBits.1, hBits.2]
  have hCfgBit : ((latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.interruptStatus &&&
      MMIO_INT_CONFIG_CHANGE) = MMIO_INT_CONFIG_CHANGE := by
    unfold latchMmioDeviceFault
    simp only [hBits.2, Bool.not_false, ↓reduceIte, stepMmio, hBits.1, MmioStepOutcome.state]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases Nat.testBit MMIO_INT_CONFIG_CHANGE i <;> simp
  have hBlocked := T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged proto cfg pol
    { ds with bridged := (latchMmioDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
  exact ⟨hNrSet, hNotLive', hIrq, hCfgBit, hBlocked.2.2.2, hBlocked.2.1⟩

/-- **PCI Device-Profile Feature Enforcement Theorem (§2.2, §4.1, §6)**:
    Under `PciDeviceInv proto cfg ds` (for ANY `proto.profile`, including non-empty
    `deviceFeatureDeps`), once `FEATURES_OK` locks features (`ds.bridged.transport.featuresLocked = true`),
    the negotiated `driverFeatures` is guaranteed to satisfy `DeviceProfileAcceptedFeaturesProp`
    (no undefined device-specific feature bit or unsatisfied device feature dependency can ever
    be negotiated). -/
theorem T_pciDevice_profile_features_enforced {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (ds : PciDeviceState σ)
    (hInv : PciDeviceInv proto cfg ds)
    (hLocked : ds.bridged.transport.featuresLocked = true) :
    DeviceProfileAcceptedFeaturesProp proto.profile .pci
      cfg.offeredFeatures ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap :=
  (DeviceProfile.acceptedFeaturesValid_iff proto.profile .pci cfg.offeredFeatures
    ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap).mp (hInv.2.2.2 hLocked)

/-- **MMIO Device-Profile Feature Enforcement Theorem (§2.2, §4.2, §6)**:
    Under `MmioDeviceInv proto cfg ds` (for ANY `proto.profile`, including non-empty
    `deviceFeatureDeps`), once `FEATURES_OK` locks features, the negotiated `driverFeatures` is
    guaranteed to satisfy `DeviceProfileAcceptedFeaturesProp` (no undefined device-specific,
    PCI-only, or dependency-violating bit can ever be negotiated). -/
theorem T_mmioDevice_profile_features_enforced {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (ds : MmioDeviceState σ)
    (hInv : MmioDeviceInv proto cfg ds)
    (hLocked : ds.bridged.transport.featuresLocked = true) :
    DeviceProfileAcceptedFeaturesProp proto.profile .mmio
      cfg.offeredFeatures ds.bridged.transport.driverFeatures cfg.featureDeps false :=
  (DeviceProfile.acceptedFeaturesValid_iff proto.profile .mmio cfg.offeredFeatures
    ds.bridged.transport.driverFeatures cfg.featureDeps false).mp (hInv.2.2.2 hLocked)

/-- **PCI Zero-Config-Space `deviceUpdateConfig` Rejection Theorem (§2.5, §5.4.4)**:
    When `proto.profile.hasConfigSpace = false` (or `configSpace.bytes = []`), ANY
    `.deviceUpdateConfig offset newBytes` — including `offset = 0, newBytes = []` — is
    rejected with `.configOutOfBounds`, preserving state, `configSpace.generation`, and IRQ state. -/
theorem T_pciDevice_zero_config_rejects_deviceUpdateConfig {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (offset : Nat) (newBytes : List UInt8)
    (hNoCfg : proto.profile.hasConfigSpace = false ∨ ds.bridged.transport.configSpace.bytes = []) :
    let res := stepPciDevice proto cfg pol ds (.transport (.deviceUpdateConfig offset newBytes))
    res.1 = ds ∧
    res.2 = .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none := by
  have hBlk : (!proto.profile.hasConfigSpace || ds.bridged.transport.configSpace.bytes.isEmpty) = true := by
    rcases hNoCfg with hF | hE
    · simp [hF]
    · simp [hE]
  unfold stepPciDevice
  simp [hBlk]

/-- **MMIO Zero-Config-Space `deviceUpdateConfig` Rejection Theorem (§2.5, §5.4.4)**:
    When `proto.profile.hasConfigSpace = false` (or `configSpace.bytes = []`), ANY
    `.deviceUpdateConfig offset newBytes` — including `offset = 0, newBytes = []` — is
    rejected with `.configOutOfBounds`, preserving state, `configSpace.generation`, and IRQ state. -/
theorem T_mmioDevice_zero_config_rejects_deviceUpdateConfig {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (offset : Nat) (newBytes : List UInt8)
    (hNoCfg : proto.profile.hasConfigSpace = false ∨ ds.bridged.transport.configSpace.bytes = []) :
    let res := stepMmioDevice proto cfg pol ds (.transport (.deviceUpdateConfig offset newBytes))
    res.1 = ds ∧
    res.2 = .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none := by
  have hBlk : (!proto.profile.hasConfigSpace || ds.bridged.transport.configSpace.bytes.isEmpty) = true := by
    rcases hNoCfg with hF | hE
    · simp [hF]
    · simp [hE]
  unfold stepMmioDevice
  simp [hBlk]

/-- **PCI `FEATURES_OK` Dynamic Profile-Enforcement Theorem (§2.2, §4.1, §5, §6)**:
    Writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER` rejects with `.featuresRejected`
    and preserves state whenever `proto.profile.offeredFeaturesValid` or
    `proto.profile.acceptedFeaturesValid` fails (including `deviceFeatureDeps` violations or
    undefined device-specific bits on non-compliant configs). -/
theorem T_pciDevice_features_ok_enforces_profile {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hBad : proto.profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = false ∨
            proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = false) :
    let res := stepPciDevice proto cfg pol ds (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK))
    res.1 = ds ∧
    res.2 = .transportStep (.featuresRejected ds.bridged.transport) none := by
  have hAndFalse :
      (proto.profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
       proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
         ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) = false := by
    rcases hBad with h | h <;> simp [h]
  unfold stepPciDevice
  simp [hSt, hAndFalse]

/-- **MMIO `FEATURES_OK` Dynamic Profile-Enforcement Theorem (§2.2, §4.2, §5, §6)**:
    On any non-placeholder MMIO device, writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER`
    rejects with `.featuresRejected` and preserves state whenever `proto.profile.offeredFeaturesValid`
    or `proto.profile.acceptedFeaturesValid` fails. -/
theorem T_mmioDevice_features_ok_enforces_profile {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hBad : proto.profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false = false ∨
            proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps false = false) :
    let res := stepMmioDevice proto cfg pol ds (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK))
    res.1 = ds ∧
    res.2 = .transportStep (.featuresRejected ds.bridged.transport) none := by
  have hAndFalse :
      (proto.profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
       proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
         ds.bridged.transport.driverFeatures cfg.featureDeps false) = false := by
    rcases hBad with h | h <;> simp [h]
  have hNe : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := by
    simp [bne_iff_ne, hDev]
  have hMod : STATUS_INIT_FEATURES_OK % U32_MOD = STATUS_INIT_FEATURES_OK := by decide
  unfold stepMmioDevice
  simp [hNe, hSt, hMod, hAndFalse]

/-- **PCI Halted-Queue Local `needsReset` Blocking Theorem (§2.1.2, §2.7, §2.8)**:
    Even if transport status is live, if the target active Split or Packed queue already has
    `st.needsReset = true`, `completeSplit` / `completePacked` return `.blockedNotOperational`
    without invoking `proto` or mutating guest `ByteMem`. -/
theorem T_pciDevice_halted_queue_blocks_complete {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) :
    (∀ st headIdx,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.split st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) = true) →
      stepPciDevice proto cfg pol ds (.queue (.completeSplit qIdx headIdx)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ st bufferId,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.packed st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0)) = true) →
      stepPciDevice proto cfg pol ds (.queue (.completePacked qIdx bufferId)) =
        (ds, .queueStep .blockedNotOperational)) := by
  constructor
  · intro st headIdx hLook hNr hLive ⟨q, hq, hCan⟩
    have hCan' : canStepBridgedQueue ds.bridged.transport.status q
        (.split (.completeUsed headIdx 0)) ds.bridged.transport.suspendTransition = true := by
      simpa [canStepBridgedQueue, hLive] using hCan
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCompleteSplit, hq, hCan', hLook, hNr]
  · intro st bufferId hLook hNr hLive ⟨q, hq, hCan⟩
    have hCan' : canStepBridgedQueue ds.bridged.transport.status q
        (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition = true := by
      simpa [canStepBridgedQueue, hLive] using hCan
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCompletePacked, hq, hCan', hLook, hNr]

/-- **MMIO Halted-Queue Local `needsReset` Blocking Theorem (§2.1.2, §2.7, §2.8)**:
    Even if transport status is live, if the target active Split or Packed queue already has
    `st.needsReset = true`, `completeSplit` / `completePacked` return `.blockedNotOperational`
    without invoking `proto` or mutating guest `ByteMem`. -/
theorem T_mmioDevice_halted_queue_blocks_complete {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) :
    (∀ st headIdx,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.split st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) = true) →
      stepMmioDevice proto cfg pol ds (.queue (.completeSplit qIdx headIdx)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ st bufferId,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.packed st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0)) = true) →
      stepMmioDevice proto cfg pol ds (.queue (.completePacked qIdx bufferId)) =
        (ds, .queueStep .blockedNotOperational)) := by
  constructor
  · intro st headIdx hLook hNr hLive ⟨q, hq, hCan⟩
    have hCan' : canStepBridgedQueue ds.bridged.transport.status q
        (.split (.completeUsed headIdx 0)) ds.bridged.transport.suspendTransition = true := by
      simpa [canStepBridgedQueue, hLive] using hCan
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCompleteSplit, hq, hCan', hLook, hNr]
  · intro st bufferId hLook hNr hLive ⟨q, hq, hCan⟩
    have hCan' : canStepBridgedQueue ds.bridged.transport.status q
        (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition = true := by
      simpa [canStepBridgedQueue, hLive] using hCan
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCompletePacked, hq, hCan', hLook, hNr]

private theorem not_mem_flatRanges_of_not_ram
    {ram : RamLayout} {ws : List GuestRange} {a : Nat}
    (hCov : ∀ w ∈ ws, ram.Covers w)
    (hOut : ¬ ram.ContainsAddr a) :
    a ∉ flatRanges ws := by
  intro hIn
  rw [mem_flatRanges_iff] at hIn
  rcases hIn with ⟨w, hwMem, haW⟩
  rw [GuestRange.mem_flat_iff] at haW
  exact hOut (hCov w hwMem a haW)

private theorem stepPciDeviceCompleteSplit_writes_confined_to_ram {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (headIdx : UInt16)
    (hInv : PciDeviceInv proto cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1.mem a = ds.mem a := by
  unfold stepPciDeviceCompleteSplit
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => dsimp only; split <;> rfl
  | some q =>
    dsimp only
    split
    · split <;> rfl
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => rfl
      | some aq =>
        cases aq with
        | packed _ => rfl
        | split st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, cfg.ram.Covers w :=
            hInv.2.2.1 (qIdx, .split st) (lookupActiveQueue_mem hLook)
          dsimp only
          split
          · rfl
          · simp only [lookupSplitInFlight, hLook]
            cases hFind : st.inFlight.find? (fun r => r.headIdx == headIdx) with
            | none =>
              dsimp only; split <;> rfl
            | some req =>
              have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
              dsimp only
              split
              · split <;> rfl
              · cases hExec : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | faulted devState' mem' reason =>
                  have hEq := execDeviceProtocolChain_fault_preserves_mem proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable reason hExec
                  simp [hEq]
                | completed devState' mem' usedLen =>
                  have hConf := (execDeviceProtocolChain_writes_confined proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable usedLen hExec).2 a
                    (not_mem_flatRanges_of_not_ram (hRamSt req hReqMem) hOut)
                  dsimp only
                  split
                  · exact hConf
                  · rfl
                  · rfl

private theorem stepPciDeviceCompletePacked_writes_confined_to_ram {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hInv : PciDeviceInv proto cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).1.mem a = ds.mem a := by
  unfold stepPciDeviceCompletePacked
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => dsimp only; split <;> rfl
  | some q =>
    dsimp only
    split
    · split <;> rfl
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => rfl
      | some aq =>
        cases aq with
        | split _ => rfl
        | packed st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, cfg.ram.Covers w :=
            hInv.2.2.1 (qIdx, .packed st) (lookupActiveQueue_mem hLook)
          dsimp only
          split
          · rfl
          · simp only [lookupPackedInFlight, hLook]
            cases hFind : st.inFlight.find? (fun r => r.bufferId == bufferId) with
            | none =>
              dsimp only; split <;> rfl
            | some req =>
              have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
              dsimp only
              split
              · split <;> rfl
              · cases hExec : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | faulted devState' mem' reason =>
                  have hEq := execDeviceProtocolChain_fault_preserves_mem proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable reason hExec
                  simp [hEq]
                | completed devState' mem' usedLen =>
                  have hConf := (execDeviceProtocolChain_writes_confined proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable usedLen hExec).2 a
                    (not_mem_flatRanges_of_not_ram (hRamSt req hReqMem) hOut)
                  dsimp only
                  split
                  · exact hConf
                  · rfl
                  · rfl

/-- **End-to-End PCI Guest-RAM Spatial Confinement Theorem (§2.7.5.1, §2.8.15, §4.1, §5)**:
    Under `PciDeviceInv proto cfg ds`, ANY `PciDeviceAction` leaves every address outside
    `cfg.ram` completely unmodified; equivalently, every modified guest byte lies in `cfg.ram`
    (and strictly below `2^64`). -/
theorem T_pciDevice_step_writes_confined_to_ram {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction)
    (hInv : PciDeviceInv proto cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepPciDevice proto cfg pol ds act).1.mem a = ds.mem a := by
  cases act with
  | transport tAct _ =>
    unfold stepPciDevice
    cases tAct with
    | deviceUpdateConfig _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    | writeCommon _ _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    | _ => simp only [Bool.false_eq_true, ↓reduceIte]
  | queue qAct =>
    cases qAct with
    | popSplit _ _ _ _ _ => rfl
    | completeSplit qIdx headIdx =>
      exact stepPciDeviceCompleteSplit_writes_confined_to_ram proto cfg pol ds qIdx headIdx hInv a hOut
    | checkSplitNotify _ _ _ => rfl
    | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
      have h1 := stepPciDevicePopSplit_preserves_inv proto cfg pol hInv qIdx aIdx aHead dDescs iDescs
      exact serveSplit_step_prop (P := fun s => s.mem a = ds.mem a)
        (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
        (fun req => stepPciDeviceCompleteSplit proto cfg pol
          (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
        (fun s => stepPciDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
        rfl
        (fun req _ => stepPciDeviceCompleteSplit_writes_confined_to_ram proto cfg pol _ qIdx req.headIdx h1 a hOut)
        (fun req _ _ _ _ => stepPciDeviceCompleteSplit_writes_confined_to_ram proto cfg pol _ qIdx req.headIdx h1 a hOut)
    | popPacked _ _ _ => rfl
    | completePacked qIdx bufId =>
      exact stepPciDeviceCompletePacked_writes_confined_to_ram proto cfg pol ds qIdx bufId hInv a hOut
    | checkPackedNotify _ _ _ => rfl
    | servePacked qIdx dDescs iDescs mode evOff =>
      have h1 := stepPciDevicePopPacked_preserves_inv proto cfg pol hInv qIdx dDescs iDescs
      exact servePacked_step_prop (P := fun s => s.mem a = ds.mem a)
        (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs)
        (fun req => stepPciDeviceCompletePacked proto cfg pol
          (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
        (fun s => stepPciDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
        rfl
        (fun req _ => stepPciDeviceCompletePacked_writes_confined_to_ram proto cfg pol _ qIdx req.bufferId h1 a hOut)
        (fun req _ _ _ _ _ => stepPciDeviceCompletePacked_writes_confined_to_ram proto cfg pol _ qIdx req.bufferId h1 a hOut)

private theorem stepMmioDeviceCompleteSplit_writes_confined_to_ram {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (headIdx : UInt16)
    (hInv : MmioDeviceInv proto cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1.mem a = ds.mem a := by
  unfold stepMmioDeviceCompleteSplit
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => dsimp only; split <;> rfl
  | some q =>
    dsimp only
    split
    · split <;> rfl
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => rfl
      | some aq =>
        cases aq with
        | packed _ => rfl
        | split st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, cfg.ram.Covers w :=
            hInv.2.2.1 (qIdx, .split st) (lookupActiveQueue_mem hLook)
          dsimp only
          split
          · rfl
          · simp only [lookupSplitInFlight, hLook]
            cases hFind : st.inFlight.find? (fun r => r.headIdx == headIdx) with
            | none =>
              dsimp only; split <;> rfl
            | some req =>
              have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
              dsimp only
              split
              · split <;> rfl
              · cases hExec : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | faulted devState' mem' reason =>
                  have hEq := execDeviceProtocolChain_fault_preserves_mem proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable reason hExec
                  simp [hEq]
                | completed devState' mem' usedLen =>
                  have hConf := (execDeviceProtocolChain_writes_confined proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable usedLen hExec).2 a
                    (not_mem_flatRanges_of_not_ram (hRamSt req hReqMem) hOut)
                  dsimp only
                  split
                  · exact hConf
                  · rfl
                  · rfl

private theorem stepMmioDeviceCompletePacked_writes_confined_to_ram {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hInv : MmioDeviceInv proto cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).1.mem a = ds.mem a := by
  unfold stepMmioDeviceCompletePacked
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => dsimp only; split <;> rfl
  | some q =>
    dsimp only
    split
    · split <;> rfl
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => rfl
      | some aq =>
        cases aq with
        | split _ => rfl
        | packed st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, cfg.ram.Covers w :=
            hInv.2.2.1 (qIdx, .packed st) (lookupActiveQueue_mem hLook)
          dsimp only
          split
          · rfl
          · simp only [lookupPackedInFlight, hLook]
            cases hFind : st.inFlight.find? (fun r => r.bufferId == bufferId) with
            | none =>
              dsimp only; split <;> rfl
            | some req =>
              have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
              dsimp only
              split
              · split <;> rfl
              · cases hExec : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | faulted devState' mem' reason =>
                  have hEq := execDeviceProtocolChain_fault_preserves_mem proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable reason hExec
                  simp [hEq]
                | completed devState' mem' usedLen =>
                  have hConf := (execDeviceProtocolChain_writes_confined proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable usedLen hExec).2 a
                    (not_mem_flatRanges_of_not_ram (hRamSt req hReqMem) hOut)
                  dsimp only
                  split
                  · exact hConf
                  · rfl
                  · rfl

/-- **End-to-End MMIO Guest-RAM Spatial Confinement Theorem (§2.7.5.1, §2.8.15, §4.2, §5)**:
    Under `MmioDeviceInv proto cfg ds`, ANY `MmioDeviceAction` leaves every address outside
    `cfg.ram` completely unmodified. -/
theorem T_mmioDevice_step_writes_confined_to_ram {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction)
    (hInv : MmioDeviceInv proto cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepMmioDevice proto cfg pol ds act).1.mem a = ds.mem a := by
  cases act with
  | transport tAct _ =>
    unfold stepMmioDevice
    cases tAct with
    | deviceUpdateConfig _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    | writeReg _ _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    | _ => simp only [Bool.false_eq_true, ↓reduceIte]
  | queue qAct =>
    cases qAct with
    | popSplit _ _ _ _ _ => rfl
    | completeSplit qIdx headIdx =>
      exact stepMmioDeviceCompleteSplit_writes_confined_to_ram proto cfg pol ds qIdx headIdx hInv a hOut
    | checkSplitNotify _ _ _ => rfl
    | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
      have h1 := stepMmioDevicePopSplit_preserves_inv proto cfg pol hInv qIdx aIdx aHead dDescs iDescs
      exact serveSplit_step_prop (P := fun s => s.mem a = ds.mem a)
        (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
        (fun req => stepMmioDeviceCompleteSplit proto cfg pol
          (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
        (fun s => stepMmioDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
        rfl
        (fun req _ => stepMmioDeviceCompleteSplit_writes_confined_to_ram proto cfg pol _ qIdx req.headIdx h1 a hOut)
        (fun req _ _ _ _ => stepMmioDeviceCompleteSplit_writes_confined_to_ram proto cfg pol _ qIdx req.headIdx h1 a hOut)
    | popPacked _ _ _ => rfl
    | completePacked qIdx bufId =>
      exact stepMmioDeviceCompletePacked_writes_confined_to_ram proto cfg pol ds qIdx bufId hInv a hOut
    | checkPackedNotify _ _ _ => rfl
    | servePacked qIdx dDescs iDescs mode evOff =>
      have h1 := stepMmioDevicePopPacked_preserves_inv proto cfg pol hInv qIdx dDescs iDescs
      exact servePacked_step_prop (P := fun s => s.mem a = ds.mem a)
        (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs)
        (fun req => stepMmioDeviceCompletePacked proto cfg pol
          (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
        (fun s => stepMmioDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
        rfl
        (fun req _ => stepMmioDeviceCompletePacked_writes_confined_to_ram proto cfg pol _ qIdx req.bufferId h1 a hOut)
        (fun req _ _ _ _ _ => stepMmioDeviceCompletePacked_writes_confined_to_ram proto cfg pol _ qIdx req.bufferId h1 a hOut)

/-- **PCI `FEATURES_OK` `onFeaturesLocked` Lifecycle Hook Soundness (§2.2, §3.1.1, §5)**:
    Writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER`:
    1. When both profile and transport accept features, locks `featuresLocked = true`, invokes
       `proto.onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState`, and preserves `mem`.
    2. When either profile or transport rejects features, leaves `devState`, `featuresLocked`,
       and `mem` unmodified (never invoking `proto.onFeaturesLocked`). -/
theorem T_pciDevice_features_ok_onFeaturesLocked {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER) :
    (proto.profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true →
     proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true →
     deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true →
     driverAcceptedFeaturesValid .pci cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true →
     let res := stepPciDevice proto cfg pol ds (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK))
     res.1.bridged.transport.featuresLocked = true ∧
     res.1.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
     res.1.devState = proto.onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState ∧
     res.1.mem = ds.mem) ∧
    (∀ tOut kOut,
      (stepPciDevice proto cfg pol ds (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK))).2 =
        .transportStep tOut kOut →
      (∀ t', tOut ≠ .ok t') →
      (stepPciDevice proto cfg pol ds (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK))).1.devState = ds.devState ∧
      (stepPciDevice proto cfg pol ds (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK))).1.mem = ds.mem) := by
  constructor
  · intro hPO hPA hTO hTA
    have hVal : validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK true
        (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND) =
        .advanced STATUS_INIT_FEATURES_OK := by
      cases (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND) <;>
        decide
    have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
    have hDok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK = false := by decide
    have hStep : stepPci cfg ds.bridged.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK) =
        .ok { ds.bridged.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := ds.bridged.transport.activated
          suspendTransition := .none } := by
      unfold stepPci stepPciWriteCommon
      simp only [PCI_COMMON_STATUS, hSt, hTO, hTA, Bool.and_self]
      rw [hVal]
      simp [hFok, hDok]
    have hNe0 : (STATUS_INIT_FEATURES_OK == 0) = false := by decide
    unfold stepPciDevice stepPciBridged
    simp [hSt, hPO, hPA, hStep, hNe0]
  · intro tOut kOut hRes hNotOk
    unfold stepPciDevice at hRes ⊢
    dsimp only at hRes ⊢
    simp only [hSt, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
    by_cases hOk :
        (proto.profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
         proto.profile.acceptedFeaturesValid .pci cfg.offeredFeatures
           ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) = true
    · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rcases hBr : stepPciBridged cfg pol ds.bridged (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK) with
        ⟨bs', tOut', kOut'⟩
      dsimp only at hRes ⊢
      injection hRes with hTOutEq _
      subst hTOutEq
      cases tOut' with
      | ok t' => exact False.elim (hNotOk t' (by rw [hBr]))
      | readOk _ _ | featuresRejected _ | rejected _ _ => exact ⟨rfl, trivial⟩
    · simp only [Bool.eq_false_iff.mpr hOk, Bool.not_false, ↓reduceIte]
      exact ⟨trivial, trivial⟩

/-- **MMIO `FEATURES_OK` `onFeaturesLocked` Lifecycle Hook Soundness (§2.2, §3.1.1, §4.2, §5)**:
    Symmetric MMIO proof that `proto.onFeaturesLocked` runs iff `FEATURES_OK` succeeds. -/
theorem T_mmioDevice_features_ok_onFeaturesLocked {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER) :
    (proto.profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false = true →
     proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps false = true →
     deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps = true →
     driverAcceptedFeaturesValid .mmio cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps = true →
     let res := stepMmioDevice proto cfg pol ds (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK))
     res.1.bridged.transport.featuresLocked = true ∧
     res.1.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
     res.1.devState = proto.onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState ∧
     res.1.mem = ds.mem) ∧
    (∀ tOut kOut,
      (stepMmioDevice proto cfg pol ds (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK))).2 =
        .transportStep tOut kOut →
      (∀ t', tOut ≠ .ok t') →
      (stepMmioDevice proto cfg pol ds (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK))).1.devState = ds.devState ∧
      (stepMmioDevice proto cfg pol ds (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK))).1.mem = ds.mem) := by
  have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hPhNe : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDev
  have hMod : STATUS_INIT_FEATURES_OK % U32_MOD = STATUS_INIT_FEATURES_OK := by decide
  constructor
  · intro hPO hPA hTO hTA
    have hVal : validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK true
        (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND) =
        .advanced STATUS_INIT_FEATURES_OK := by
      cases (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND) <;>
        decide
    have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
    have hDok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK = false := by decide
    have hStep : stepMmio cfg ds.bridged.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK) =
        .ok { ds.bridged.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := ds.bridged.transport.activated
          suspendTransition := .none } := by
      unfold stepMmio stepMmioWrite
      have hNotCfg : ¬ (MMIO_REG_CONFIG_BASE ≤ 112) := by decide
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte, MMIO_REG_STATUS, hNotCfg, hMod, hSt, hTO, hTA, Bool.and_self]
      rw [hVal]
      simp [hFok, hDok]
    have hNe0 : (STATUS_INIT_FEATURES_OK == 0) = false := by decide
    have hNotQ : isMmioQueueConfigOffset 112 = false := by decide
    have hBrEq : stepMmioBridged cfg pol ds.bridged (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK) none =
        ({ transport := { ds.bridged.transport with
            status := STATUS_INIT_FEATURES_OK
            featuresLocked := true
            activated := ds.bridged.transport.activated
            suspendTransition := .none }
           activeQueues := ds.bridged.activeQueues },
         .ok { ds.bridged.transport with
            status := STATUS_INIT_FEATURES_OK
            featuresLocked := true
            activated := ds.bridged.transport.activated
            suspendTransition := .none },
         none) := by
      unfold stepMmioBridged
      rw [hStep]
      simp [hNotQ, MMIO_REG_STATUS, MMIO_REG_QUEUE_READY, MMIO_REG_QUEUE_NOTIFY, hMod, hNe0]
    unfold stepMmioDevice
    simp [hPhNe, hSt, hMod, hPO, hPA, hBrEq, hNe0]
  · intro tOut kOut hRes hNotOk
    unfold stepMmioDevice at hRes ⊢
    dsimp only at hRes ⊢
    simp only [hPhNe, hSt, hMod, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
    by_cases hOk :
        (proto.profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
         proto.profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
           ds.bridged.transport.driverFeatures cfg.featureDeps false) = true
    · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rcases hBr : stepMmioBridged cfg pol ds.bridged (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK) with
        ⟨bs', tOut', kOut'⟩
      dsimp only at hRes ⊢
      injection hRes with hTOutEq _
      subst hTOutEq
      cases tOut' with
      | ok t' => exact False.elim (hNotOk t' (by rw [hBr]))
      | readOk _ _ | featuresRejected _ | rejected _ _ => exact ⟨rfl, trivial⟩
    · simp only [Bool.eq_false_iff.mpr hOk, Bool.not_false, ↓reduceIte]
      exact ⟨trivial, trivial⟩

/-- **PCI `STATUS_SUSPENDING` Drain Soundness (§3.4.2, §5)**:
    During `isDeviceSuspendingDrain = true` (`STATUS_SUSPENDING` with `suspendTransition = .suspending`):
    1. Every new-buffer pop/serve queue action (`popSplit`, `popPacked`, `serveSplit`, `servePacked`)
       is blocked with `.blockedNotOperational` without mutating `bridged`, `mem`, or `devState`.
    2. Latching a device-protocol fault (`latchPciDeviceFault`) during suspending drain sets
       `DEVICE_NEEDS_RESET` (clearing both `isDeviceLive` and `isDeviceSuspendingDrain`), emits
       config-change IRQ (`pciConfigIrqWillDeliver`), and halts ALL subsequent `DeviceQueueAction`s
       (including `completeSplit`/`completePacked`/`checkSplitNotify`/`checkPackedNotify`). -/
theorem T_pciDevice_suspending_drain_sound {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = true) :
    (∀ qIdx aIdx aHead dDescs iDescs,
      stepPciDevice proto cfg pol ds (.queue (.popSplit qIdx aIdx aHead dDescs iDescs)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx aIdx aHead dDescs iDescs aFlags uEv,
      stepPciDevice proto cfg pol ds (.queue (.serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx dDescs iDescs,
      stepPciDevice proto cfg pol ds (.queue (.popPacked qIdx dDescs iDescs)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx dDescs iDescs mode evOff,
      stepPciDevice proto cfg pol ds (.queue (.servePacked qIdx dDescs iDescs mode evOff)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx nextAct,
      let (b', cfgIrq) := latchPciDeviceFault cfg ds.bridged qIdx
      let ds' : PciDeviceState σ := { ds with bridged := b' }
      statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      isDeviceSuspendingDrain ds'.bridged.transport.status ds'.bridged.transport.suspendTransition = false ∧
      cfgIrq = pciConfigIrqWillDeliver cfg ds.bridged.transport ∧
      (stepPciDevice proto cfg pol ds' (.queue nextAct)).2 = .queueStep .blockedNotOperational) := by
  have hParts :
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true ∧
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
    unfold isDeviceSuspendingDrain at hDrain
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDrain
    exact ⟨hDrain.1.1.1.1, hDrain.1.1.1.2, hDrain.1.2⟩
  have hNotLive : isDeviceLive ds.bridged.transport.status = false := by
    unfold isDeviceLive; simp [hParts.2.1]
  have hBlockOp : ∀ qIdx op, op.isRawReset = false → op.isSuspendDrainOp = false →
      stepPciBridgedQueueOp cfg pol ds.bridged qIdx op = (ds.bridged, .blockedNotOperational) := by
    intro qIdx op hNR hND
    unfold stepPciBridgedQueueOp
    cases lookupPciQueue? cfg ds.bridged.transport qIdx <;>
      simp [canStepBridgedQueue, hNotLive, hNR, hND]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro qIdx aIdx aHead dDescs iDescs
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx aIdx aHead dDescs iDescs aFlags uEv
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs mode evOff
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx nextAct
    have hNrSet : statusHasBit (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
      unfold latchPciDeviceFault
      simp only [hParts.2.2, Bool.not_false, ↓reduceIte, stepPci, hParts.1, PciStepOutcome.state]
      have hEqSt : (deliverPciConfigIrq cfg
          { ds.bridged.transport with
            status := ds.bridged.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
            suspendTransition := .none
            deferredConfigChange := false
            pendingConfigSpace := none }).status =
          (ds.bridged.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) := by
        unfold deliverPciConfigIrq; repeat (first | rfl | split)
      rw [hEqSt]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [nat_or_64_and_64]; decide
    have hNotLive' : isDeviceLive (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
      unfold isDeviceLive; simp [hNrSet]
    have hNoDrain' : isDeviceSuspendingDrain (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
        (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
      unfold isDeviceSuspendingDrain; simp [hNrSet]
    have hIrq : (latchPciDeviceFault cfg ds.bridged qIdx).2 = pciConfigIrqWillDeliver cfg ds.bridged.transport := by
      unfold latchPciDeviceFault; simp [hParts.1, hParts.2.2]
    have hBlk := T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged proto cfg pol
      { ds with bridged := (latchPciDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
    exact ⟨hNrSet, hNoDrain', hIrq, hBlk.2.2.2⟩

/-- **MMIO `STATUS_SUSPENDING` Drain Soundness (§3.4.2, §4.2, §5)**:
    Symmetric MMIO proof that during `isDeviceSuspendingDrain = true`, new-buffer pops/serves are
    blocked while protocol faults still latch `DEVICE_NEEDS_RESET` + `MMIO_INT_CONFIG_CHANGE`
    and halt all subsequent queue operations. -/
theorem T_mmioDevice_suspending_drain_sound {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = true) :
    (∀ qIdx aIdx aHead dDescs iDescs,
      stepMmioDevice proto cfg pol ds (.queue (.popSplit qIdx aIdx aHead dDescs iDescs)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx aIdx aHead dDescs iDescs aFlags uEv,
      stepMmioDevice proto cfg pol ds (.queue (.serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx dDescs iDescs,
      stepMmioDevice proto cfg pol ds (.queue (.popPacked qIdx dDescs iDescs)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx dDescs iDescs mode evOff,
      stepMmioDevice proto cfg pol ds (.queue (.servePacked qIdx dDescs iDescs mode evOff)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx nextAct,
      let (b', cfgIrq) := latchMmioDeviceFault cfg ds.bridged qIdx
      let ds' : MmioDeviceState σ := { ds with bridged := b' }
      statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      isDeviceSuspendingDrain ds'.bridged.transport.status ds'.bridged.transport.suspendTransition = false ∧
      cfgIrq = true ∧
      (stepMmioDevice proto cfg pol ds' (.queue nextAct)).2 = .queueStep .blockedNotOperational) := by
  have hParts :
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true ∧
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
    unfold isDeviceSuspendingDrain at hDrain
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDrain
    exact ⟨hDrain.1.1.1.1, hDrain.1.1.1.2, hDrain.1.2⟩
  have hNotLive : isDeviceLive ds.bridged.transport.status = false := by
    unfold isDeviceLive; simp [hParts.2.1]
  have hBlockOp : ∀ qIdx op, op.isRawReset = false → op.isSuspendDrainOp = false →
      stepMmioBridgedQueueOp cfg pol ds.bridged qIdx op = (ds.bridged, .blockedNotOperational) := by
    intro qIdx op hNR hND
    unfold stepMmioBridgedQueueOp
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [canStepBridgedQueue, hNotLive, hNR, hND]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro qIdx aIdx aHead dDescs iDescs
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx aIdx aHead dDescs iDescs aFlags uEv
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs mode evOff
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx nextAct
    have hNrSet : statusHasBit (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
      unfold latchMmioDeviceFault
      simp only [hParts.2.2, Bool.not_false, ↓reduceIte, stepMmio, MmioStepOutcome.state]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [nat_or_64_and_64]; decide
    have hNotLive' : isDeviceLive (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
      unfold isDeviceLive; simp [hNrSet]
    have hNoDrain' : isDeviceSuspendingDrain (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
        (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
      unfold isDeviceSuspendingDrain; simp [hNrSet]
    have hIrq : (latchMmioDeviceFault cfg ds.bridged qIdx).2 = true := by
      unfold latchMmioDeviceFault; simp [hParts.1, hParts.2.2]
    have hBlk := T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged proto cfg pol
      { ds with bridged := (latchMmioDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
    exact ⟨hNrSet, hNoDrain', hIrq, hBlk.2.2.2⟩

end LeanVirtio.Device
