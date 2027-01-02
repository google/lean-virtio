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
     `proto.onEvent .reset`, and preserves guest `ByteMem` (`T_{pci,mmio}Device_reset_wipes_queues_and_resets_dev`)
   - Per-queue reset (`VIRTIO_F_RING_RESET`) wipes only the target queue's in-flight requests,
     calls `.queueReset`, isolates all sibling queues, and preserves guest `ByteMem`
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
public import LeanVirtio.Proofs.Device.Contract
public import LeanVirtio.Proofs.Transport.Runtime
import all LeanVirtio.Proofs.Transport.Pci
import all LeanVirtio.Proofs.Transport.Mmio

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
          · by_cases hLen : d.len.toNat > 0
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
            · have hZ : d.len.toNat = 0 := by omega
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
                · cases hInd : walkSplitIndirectTable pol ram cfg.features.inOrder
                      (d.len.toNat / splitDescStride) indRd (min (fuel' + 1) (d.len.toNat / splitDescStride))
                      (step + 1) 0 seenWrite readAcc writeAcc totalBytes with
                  | error e => simp [hInd] at hOk
                  | ok indVc =>
                    simp only [hInd] at hOk
                    cases hOk
                    exact walkSplitIndirectTable_writable_covers pol ram cfg.features.inOrder
                      (d.len.toNat / splitDescStride) indRd (min (fuel' + 1) (d.len.toNat / splitDescStride))
                      (step + 1) 0 seenWrite readAcc writeAcc totalBytes indVc hAcc hInd
        · split at hOk
          · cases hOk
          · by_cases hLen : d.len.toNat > 0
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
            · have hZ : d.len.toNat = 0 := by omega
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
@[oasis_helper] theorem chainSpecWithIndirect_writable_covers
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (headIdx : Nat) (vc : ValidatedChain)
    (hOk : chainSpecWithIndirect pol cfg ram directRd indRd headIdx = .ok vc) :
    ∀ w ∈ vc.writable, ram.Covers w :=
  walkSplitChainWithIndirect_writable_covers pol cfg ram directRd indRd cfg.size 0 headIdx false [] [] 0 vc
    (fun _ hw => by cases hw) hOk

private theorem walkPackedIndirectTable_writable_covers
    (pol : ChainPolicy) (ram : RamLayout) (tableEntries : Nat)
    (indRd : PackedIndirectOracle) (headBufferId : BitVec 16) (nextAvail : PackedIndex) (ptrReg : GuestRange)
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
        · by_cases hLen : d.len.toNat > 0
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
          · have hZ : d.len.toNat = 0 := by omega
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
          · by_cases hLen : d.len.toNat > 0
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
            · have hZ : d.len.toNat = 0 := by omega
              simp only [hZ, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, Bool.not_true] at hOk
              split at hOk
              · cases hOk
              · split at hOk
                · exact ih _ _ _ _ _ _ hAcc hOk
                · cases hOk; exact hAcc

/-- Every writable buffer range accepted by `packedChainSpecWithIndirect` is covered by guest RAM (§2.8.15). -/
@[oasis_helper] theorem packedChainSpecWithIndirect_writable_covers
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
                    · cases hInd : walkPackedIndirectTable pol ram (d.len.toNat / packedDescStride)
                          indRd d.id (avail.stepOne cfg.size) d.toRange 1 0
                          (d.len.toNat / packedDescStride) false [] [] 0 with
                      | error e => simp [hInd] at hOk
                      | ok indVc =>
                        simp only [hInd] at hOk
                        cases hOk
                        exact walkPackedIndirectTable_writable_covers pol ram (d.len.toNat / packedDescStride) indRd
                          d.id (avail.stepOne cfg.size) d.toRange 1 0 (d.len.toNat / packedDescStride) false [] [] 0
                          vc (fun _ hw => by cases hw) hInd
          · exact walkPackedDirectChainNoIndirect_writable_covers pol cfg ram directRd cfg.size 0
              avail false [] [] 0 vc (fun _ hw => by cases hw) hOk

/-! ## 2. In-Flight RAM Coverage Invariant & Active-Queue Helpers -/

/-- Every in-flight request in an `ActiveQueueRuntime` has all writable buffer ranges covered
    by guest physical `ram` (§2.7.5.1, §2.8.15). -/
@[expose] def ActiveQueueInFlightRamValid (ram : RamLayout) : ActiveQueueRuntime → Prop
  | .split st  => ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, ram.Covers w
  | .packed st => ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, ram.Covers w

@[oasis_helper] theorem initActiveQueueRuntime_inFlight_ram (ram : RamLayout) (q : QueueSlotConfig) (features : Nat) :
    ActiveQueueInFlightRamValid ram (initActiveQueueRuntime q features) := by
  unfold initActiveQueueRuntime
  split
  · intro req hMem; cases hMem
  · intro req hMem; cases hMem

@[oasis_helper] theorem markActiveQueueNeedsReset_core (ram : RamLayout) (aq : ActiveQueueRuntime) :
    (markActiveQueueNeedsReset aq).vqConfig = aq.vqConfig ∧
    (markActiveQueueNeedsReset aq).isPacked = aq.isPacked ∧
    (markActiveQueueNeedsReset aq).needsReset = true ∧
    (ActiveQueueInFlightRamValid ram aq → ActiveQueueInFlightRamValid ram (markActiveQueueNeedsReset aq)) := by
  cases aq with
  | split st => exact ⟨rfl, rfl, rfl, id⟩
  | packed st => exact ⟨rfl, rfl, rfl, id⟩

@[oasis_helper] theorem stepSplitQueue_preserves_inFlight_ram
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

@[oasis_helper] theorem stepPackedQueue_preserves_inFlight_ram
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

@[oasis_helper] theorem activeQueueInFlightCount_nil (qIdx : Nat) :
    activeQueueInFlightCount [] qIdx = 0 := rfl

@[oasis_helper] theorem activeQueueInFlightCount_erase_eq (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) :
    activeQueueInFlightCount (eraseActiveQueue aqs qIdx) qIdx = 0 := by
  unfold activeQueueInFlightCount
  rw [lookupActiveQueue_erase_eq]

@[oasis_helper] theorem lookupSplitInFlight_erase_eq (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (headIdx : BitVec 16) :
    lookupSplitInFlight (eraseActiveQueue aqs qIdx) qIdx headIdx = none := by
  unfold lookupSplitInFlight
  rw [lookupActiveQueue_erase_eq]

@[oasis_helper] theorem lookupPackedInFlight_erase_eq (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (bufferId : Nat) :
    lookupPackedInFlight (eraseActiveQueue aqs qIdx) qIdx bufferId = none := by
  unfold lookupPackedInFlight
  rw [lookupActiveQueue_erase_eq]

/-! ## 3. Fault Latching & Bridged Invariant Preservation -/

private theorem stepPci_deviceSignalNeedsReset_inv_and_core
    (cfg : PciDeviceConfig) {st : PciState} (hInv : PciInv cfg st) :
    let st' := (stepPci cfg st (.device .signalNeedsReset)).state
    PciInv cfg st' ∧
    st'.status = (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    st'.queues = st.queues ∧
    st'.adminQueues = st.adminQueues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  have hI' := stepPci_preserves_inv cfg hInv (.device .signalNeedsReset)
  refine ⟨hI', ?_⟩
  simp only [stepPci]
  split
  · unfold deliverPciConfigIrq
    repeat (first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | split)
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem stepMmio_deviceSignalNeedsReset_inv_and_core
    (cfg : MmioDeviceConfig) {st : MmioState} (hInv : MmioInv cfg st) :
    let st' := (stepMmio cfg st (.device .signalNeedsReset)).state
    MmioInv cfg st' ∧
    st'.status = (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    st'.queues = st.queues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  have hI' := stepMmio_preserves_inv cfg hInv (.device .signalNeedsReset)
  refine ⟨hI', ?_⟩
  simp only [stepMmio]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `latchPciDeviceFault` preserves `PciBridgedInv` and in-flight RAM coverage while setting
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET` (§2.1.2). -/
@[oasis_helper] theorem latchPciDeviceFault_preserves_inv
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
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport) ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).queues = bs.transport.queues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).adminQueues = bs.transport.adminQueues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).driverFeatures = bs.transport.driverFeatures ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).featuresLocked = bs.transport.featuresLocked ∧
      statusHasBit
        (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
           (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).status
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
      rw [bv8_or_64_and_64]
      decide
  have hLkpEq : ∀ idx, lookupPciQueue? cfg
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport) idx =
      lookupPciQueue? cfg bs.transport idx := by
    intro idx
    unfold lookupPciQueue? pciAdminVqActive PciState.negotiated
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
@[oasis_helper] theorem latchMmioDeviceFault_preserves_inv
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
         (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport) ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).queues = bs.transport.queues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).driverFeatures = bs.transport.driverFeatures ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).featuresLocked = bs.transport.featuresLocked ∧
      statusHasBit
        (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
           (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).status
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
      rw [bv8_or_64_and_64]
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

@[oasis_helper] theorem stepPciBridgedQueueOp_preserves_inFlight_ram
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

@[oasis_helper] theorem stepPciBridged_preserves_inFlight_ram
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (act : PciAction) (memAvailIdx : Option (BitVec 16) := none)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepPciBridged cfg pol bs act memAvailIdx).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepPciBridged
  cases hOut : stepPci cfg bs.transport act with
  | readOk _ _ | featuresRejected _ | rejected _ _ => exact hRam
  | ok t' =>
    rcases act with op | op <;> cases op
    case driver.writeCommon offset width val =>
      dsimp only
      split
      · intro p hp; cases hp
      · split
        · cases hq : lookupPciQueue? cfg t' bs.transport.queueSelect.toNat with
          | none => exact hRam
          | some q =>
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
            · exact hRam p hOld
        · exact hRam
    case device.completeQueueReset qIdx =>
      intro p hp
      exact hRam p (mem_eraseActiveQueue hp).2
    case driver.notifyQueue _ rawVal =>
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
    case driver.readCommon _ _ | driver.readIsr | driver.readDeviceConfig _ _ | driver.writeDeviceConfig _ _ _
      | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeResume _ =>
      exact hRam
    case device.completeSuspend _ =>
      dsimp only; split <;> exact hRam

@[oasis_helper] theorem stepMmioBridgedQueueOp_preserves_inFlight_ram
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

@[oasis_helper] theorem stepMmioBridged_preserves_inFlight_ram
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (act : MmioAction) (memAvailIdx : Option (BitVec 16) := none)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepMmioBridged cfg pol bs act memAvailIdx).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepMmioBridged
  cases hOut : stepMmio cfg bs.transport act with
  | readOk _ _ | featuresRejected _ | rejected _ _ => exact hRam
  | ok t' =>
    rcases act with op | op <;> cases op
    case driver.writeReg offset width val =>
      dsimp only
      split
      · intro p hp; cases hp
      · split
        · cases hq : t'.queues[bs.transport.queueSelect.toNat]? with
          | none => exact hRam
          | some q =>
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · cases hLook : lookupActiveQueue bs.activeQueues bs.transport.queueSelect.toNat with
              | none => exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
              | some existing =>
                dsimp only
                split
                · exact hRam (bs.transport.queueSelect.toNat, existing) (lookupActiveQueue_mem hLook)
                · exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
            · exact hRam p hOld
        · split
          · exact hRam
          · split
            · intro p hp; exact hRam p (mem_eraseActiveQueue hp).2
            · split
              · cases lookupActiveQueue bs.activeQueues
                    (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                      (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD) with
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
    case device.completeQueueReset qIdx =>
      intro p hp
      exact hRam p (mem_eraseActiveQueue hp).2
    case driver.readReg _ _ | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeResume _ =>
      exact hRam
    case device.completeSuspend _ =>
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
    (stepPci cfg st (.device .signalNeedsReset)).state.featuresLocked = st.featuresLocked ∧
    (stepPci cfg st (.device .signalNeedsReset)).state.driverFeatures = st.driverFeatures := by
  unfold stepPci
  cases statusHasBit st.status VIRTIO_STATUS_DRIVER_OK with
  | true =>
    simp only [↓reduceIte, PciStepOutcome.state]
    exact deliverPciConfigIrq_features_unchanged cfg _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state, and_self]

private theorem stepMmio_deviceSignalNeedsReset_features_unchanged
    (cfg : MmioDeviceConfig) (st : MmioState) :
    (stepMmio cfg st (.device .signalNeedsReset)).state.featuresLocked = st.featuresLocked ∧
    (stepMmio cfg st (.device .signalNeedsReset)).state.driverFeatures = st.driverFeatures := by
  unfold stepMmio
  exact ⟨rfl, rfl⟩

/-- `latchPciDeviceFault` leaves `featuresLocked` and `driverFeatures` unmodified (§2.1.2). -/
@[oasis_helper] theorem latchPciDeviceFault_features_unchanged
    (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) :
    (latchPciDeviceFault cfg bs qIdx).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (latchPciDeviceFault cfg bs qIdx).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold latchPciDeviceFault
  dsimp only
  split
  · exact stepPci_deviceSignalNeedsReset_features_unchanged cfg bs.transport
  · exact ⟨rfl, rfl⟩

/-- `latchMmioDeviceFault` leaves `featuresLocked` and `driverFeatures` unmodified (§2.1.2). -/
@[oasis_helper] theorem latchMmioDeviceFault_features_unchanged
    (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) :
    (latchMmioDeviceFault cfg bs qIdx).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (latchMmioDeviceFault cfg bs qIdx).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold latchMmioDeviceFault
  dsimp only
  split
  · exact stepMmio_deviceSignalNeedsReset_features_unchanged cfg bs.transport
  · exact ⟨rfl, rfl⟩

/-- `stepPciBridgedQueueOp` leaves `featuresLocked` and `driverFeatures` unmodified (§2.2, §4.1). -/
@[oasis_helper] theorem stepPciBridgedQueueOp_features_unchanged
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
@[oasis_helper] theorem stepMmioBridgedQueueOp_features_unchanged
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
    (curStatus : BitVec 8) (newStatus : Nat) (nextStatus : BitVec 8) (acc suspNeg : Bool)
    (hAdv : validateStatusWrite curStatus newStatus acc suspNeg = .advanced nextStatus)
    (hFok : statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK = true) :
    (curStatus = STATUS_INIT_DRIVER ∧ newStatus = STATUS_INIT_FEATURES_OK.toNat) ∨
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
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · exact ⟨updatePciQueue_featuresLocked cfg st st.queueSelect.toNat upd,
               updatePciQueue_driverFeatures cfg st st.queueSelect.toNat upd⟩

private theorem stepPci_preserves_features_locked_prop
    (P : Nat → Prop) (cfg : PciDeviceConfig) (st : PciState) (act : PciAction)
    (hTInv : PciInv cfg st)
    (hPrev : st.featuresLocked = true → P st.driverFeatures)
    (hGuard : ∀ offset width val, act = .driver (.writeCommon offset width val) →
      offset = pciCommonOffset .deviceStatus → width = pciAccessWidth .deviceStatus →
      st.status = STATUS_INIT_DRIVER → val = STATUS_INIT_FEATURES_OK.toNat →
      P st.driverFeatures) :
    (stepPci cfg st act).state.featuresLocked = true →
    P (stepPci cfg st act).state.driverFeatures := by
  rcases act with op | op <;> cases op
  case driver.readCommon offset width =>
    have hEq := stepPciReadCommon_features_unchanged cfg st offset width
    simpa [stepPci, hEq.1, hEq.2] using hPrev
  case driver.readIsr => exact hPrev
  case driver.notifyQueue width rawVal =>
    unfold stepPci; dsimp only
    repeat (first | exact hPrev | split)
  case driver.readDeviceConfig offset width =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases st.configSpace.readLE? offset width <;> exact hPrev
  case driver.writeDeviceConfig offset width val =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases st.configSpace.writeLE? offset width val <;> exact hPrev
  case device.updateConfig offset newBytes =>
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
  case device.signalUsed qIdx =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases lookupPciQueue? cfg st qIdx with
      | none => exact hPrev
      | some q =>
        dsimp only; split
        · have hEq := deliverPciQueueIrq_features_unchanged cfg st qIdx
          simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
        · exact hPrev
  case device.signalNeedsReset =>
    have hEq := stepPci_deviceSignalNeedsReset_features_unchanged cfg st
    simpa [hEq.1, hEq.2] using hPrev
  case device.completeQueueReset qIdx =>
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
  case device.completeSuspend succeeded =>
    unfold stepPci; dsimp only
    split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEq := deliverPciConfigIrq_features_unchanged cfg
          { st with status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET, suspendTransition := .none, deferredConfigChange := false, pendingConfigSpace := none }
        simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
      · simp only [↓reduceIte]; exact hPrev
    · exact hPrev
  case device.completeResume succeeded =>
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
  case driver.writeCommon offset width val =>
    simp only [stepPci]
    unfold stepPciWriteCommon
    dsimp only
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
    · cases hVal : validateStatusWrite st.status val
          (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
           driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)
          (st.negotiated VIRTIO_F_SUSPEND) with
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
          · rename_i hAccess
            obtain ⟨hOff, hWidth⟩ := Prod.mk.inj hAccess
            exact hGuard offset width val rfl hOff hWidth hStDrv hNewFok
          · have hWasLocked : st.featuresLocked = true :=
              hTInv.2.1 (by rw [hStFok]; decide)
            exact hPrev hWasLocked
    · split <;> exact hPrev
    · cases lookupPciQueue? cfg st st.queueSelect.toNat with
      | none => exact hPrev
      | some _ =>
        dsimp only
        repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)
    · split
      · exact hPrev
      · cases lookupPciQueue? cfg st st.queueSelect.toNat with
        | none => exact hPrev
        | some _ =>
          dsimp only
          repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)
    · repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split | (cases lookupPciQueue? cfg st st.queueSelect.toNat with | none => exact hPrev | some _ => dsimp only; repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)))
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with descLo := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with descHi := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with driverLo := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with driverHi := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with deviceLo := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with deviceHi := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split | (cases lookupPciQueue? cfg st st.queueSelect.toNat with | none => exact hPrev | some _ => dsimp only; repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)))
    · exact hPrev

private theorem stepPciBridged_preserves_features_locked_prop
    (P : Nat → Prop) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (bs : PciBridgedState) (act : PciAction) (memAvailIdx : Option (BitVec 16))
    (hTInv : PciInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true → P bs.transport.driverFeatures)
    (hGuard : ∀ offset width val, act = .driver (.writeCommon offset width val) →
      offset = pciCommonOffset .deviceStatus → width = pciAccessWidth .deviceStatus →
      bs.transport.status = STATUS_INIT_DRIVER → val = STATUS_INIT_FEATURES_OK.toNat →
      P bs.transport.driverFeatures) :
    (stepPciBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    P (stepPciBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures := by
  have hStep := stepPci_preserves_features_locked_prop P cfg bs.transport act hTInv hPrev hGuard
  unfold stepPciBridged
  cases hOut : stepPci cfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hStep; exact hStep
  | ok t' =>
    rw [hOut] at hStep; dsimp only [PciStepOutcome.state] at hStep
    rcases act with op | op <;> cases op
    case driver.writeCommon offset width val =>
      dsimp only
      split
      · exact hStep
      · split
        · cases lookupPciQueue? cfg t' bs.transport.queueSelect.toNat <;> exact hStep
        · exact hStep
    case driver.notifyQueue width rawVal =>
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
    case device.completeQueueReset _ | driver.readCommon _ _ | driver.readIsr | driver.readDeviceConfig _ _
      | driver.writeDeviceConfig _ _ _ | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeResume _ =>
      exact hStep
    case device.completeSuspend _ =>
      dsimp only; split
      · exact hPrev
      · exact hStep

private theorem stepPciBridged_preserves_profile_features_locked
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (bs : PciBridgedState) (act : PciAction) (memAvailIdx : Option (BitVec 16))
    (hTInv : PciInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true →
      profile.acceptedFeaturesValid .pci cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true)
    (hGuard : ∀ offset width val, act = .driver (.writeCommon offset width val) →
      offset = pciCommonOffset .deviceStatus → width = pciAccessWidth .deviceStatus →
      bs.transport.status = STATUS_INIT_DRIVER → val = STATUS_INIT_FEATURES_OK.toNat →
      profile.acceptedFeaturesValid .pci cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true) :
    (stepPciBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    profile.acceptedFeaturesValid .pci cfg.offeredFeatures
      (stepPciBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true :=
  stepPciBridged_preserves_features_locked_prop
    (fun df => profile.acceptedFeaturesValid .pci cfg.offeredFeatures df cfg.featureDeps cfg.sriovCap = true)
    cfg pol bs act memAvailIdx hTInv hPrev hGuard

private theorem stepMmioRead_features_unchanged
    (cfg : MmioDeviceConfig) (st : MmioState) (offset width : Nat) :
    (stepMmioRead cfg st offset width).state.featuresLocked = st.featuresLocked ∧
    (stepMmioRead cfg st offset width).state.driverFeatures = st.driverFeatures := by
  unfold stepMmioRead
  repeat (first | exact ⟨rfl, rfl⟩ | split | (cases st.configSpace.readLE? (offset - mmioRegisterLayout.size) width <;> exact ⟨rfl, rfl⟩) | (cases st.queues[st.queueSelect.toNat]? <;> exact ⟨rfl, rfl⟩) | (cases st.shmRegions[st.shmSel]? <;> exact ⟨rfl, rfl⟩))

private theorem writeMmioQueueAddrHalf_features_unchanged
    (st : MmioState) (upd : QueueSlotConfig → QueueSlotConfig) :
    (writeMmioQueueAddrHalf st upd).state.featuresLocked = st.featuresLocked ∧
    (writeMmioQueueAddrHalf st upd).state.driverFeatures = st.driverFeatures := by
  unfold writeMmioQueueAddrHalf
  dsimp only
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem stepMmio_preserves_features_locked_prop
    (P : Nat → Prop) (cfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction)
    (hTInv : MmioInv cfg st)
    (hPrev : st.featuresLocked = true → P st.driverFeatures)
    (hGuard : ∀ offset width val, act = .driver (.writeReg offset width val) →
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      offset = mmioOffset .status → width = 4 →
      st.status = STATUS_INIT_DRIVER → val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat →
      P st.driverFeatures) :
    (stepMmio cfg st act).state.featuresLocked = true →
    P (stepMmio cfg st act).state.driverFeatures := by
  rcases act with op | op <;> cases op
  case driver.readReg offset width =>
    have hEq := stepMmioRead_features_unchanged cfg st offset width
    simpa [stepMmio, hEq.1, hEq.2] using hPrev
  case device.signalUsed qIdx =>
    unfold stepMmio; dsimp only; split
    · exact hPrev
    · cases st.queues[qIdx]? with
      | none => exact hPrev
      | some _ => dsimp only; split <;> exact hPrev
  case device.updateConfig offset newBytes =>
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
  case device.signalNeedsReset =>
    exact hPrev
  case device.completeQueueReset qIdx =>
    unfold stepMmio; dsimp only
    split
    · exact hPrev
    · cases st.queues[qIdx]? with
      | none => exact hPrev
      | some _ => dsimp only; split <;> exact hPrev
  case device.completeSuspend succeeded =>
    unfold stepMmio; dsimp only
    split
    · cases succeeded <;> exact hPrev
    · exact hPrev
  case device.completeResume succeeded =>
    unfold stepMmio; dsimp only
    split
    · cases succeeded <;> exact hPrev
    · exact hPrev
  case driver.writeReg offset width val =>
    unfold stepMmio stepMmioWrite
    by_cases hPh : cfg.deviceId = MMIO_DEVICE_ID_PLACEHOLDER
    · simp only [hPh, beq_self_eq_true, ↓reduceIte]; exact hPrev
    · have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hPh
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · exact hPrev
        · cases st.configSpace.writeLE? (offset - mmioRegisterLayout.size) width val <;> exact hPrev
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
          · cases st.queues[st.queueSelect.toNat]? with
            | none => exact hPrev
            | some _ => dsimp only; repeat (first | exact hPrev | split)
          · cases st.queues[st.queueSelect.toNat]? with
            | none => exact hPrev
            | some _ => dsimp only; repeat (first | exact hPrev | split)
          · split
            · exact hPrev
            · repeat (first | exact hPrev | split)
          · split <;> exact hPrev
          · cases hVal : validateStatusWrite st.status (BitVec.ofNat 32 val).toNat
                (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
                 driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
                (st.negotiated VIRTIO_F_SUSPEND) with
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
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with descLo := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with descHi := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with driverLo := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with driverHi := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with deviceLo := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with deviceHi := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · split <;> exact hPrev
          · repeat (first | exact hPrev | split | (cases st.queues[st.queueSelect.toNat]? <;> exact hPrev))
          · exact hPrev

private theorem stepMmioBridged_preserves_features_locked_prop
    (P : Nat → Prop) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (bs : MmioBridgedState) (act : MmioAction) (memAvailIdx : Option (BitVec 16))
    (hTInv : MmioInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true → P bs.transport.driverFeatures)
    (hGuard : ∀ offset width val, act = .driver (.writeReg offset width val) →
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      offset = mmioOffset .status → width = 4 →
      bs.transport.status = STATUS_INIT_DRIVER → val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat →
      P bs.transport.driverFeatures) :
    (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    P (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures := by
  have hStep := stepMmio_preserves_features_locked_prop P cfg bs.transport act hTInv hPrev hGuard
  unfold stepMmioBridged
  cases hOut : stepMmio cfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hStep; exact hStep
  | ok t' =>
    rw [hOut] at hStep; dsimp only [MmioStepOutcome.state] at hStep
    rcases act with op | op <;> cases op
    case driver.writeReg offset width val =>
      dsimp only
      split
      · exact hStep
      · split
        · cases t'.queues[bs.transport.queueSelect.toNat]? <;> exact hStep
        · split
          · exact hStep
          · split
            · exact hStep
            · split
              · let qIdx := if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                    (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD
                cases lookupActiveQueue bs.activeQueues qIdx with
                | none => exact hStep
                | some aq =>
                  cases aq with
                  | split st =>
                    have hQ := stepMmioBridgedQueueOp_features_unchanged cfg pol
                      { transport := t', activeQueues := bs.activeQueues }
                      (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                        (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD)
                      (.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st memAvailIdx))
                    rw [hQ.1, hQ.2]; exact hStep
                  | packed st =>
                    have hQ := stepMmioBridgedQueueOp_features_unchanged cfg pol
                      { transport := t', activeQueues := bs.activeQueues }
                      (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                        (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD)
                      (.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st))
                    rw [hQ.1, hQ.2]; exact hStep
              · exact hStep
    case device.completeQueueReset _ | driver.readReg _ _ | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeResume _ =>
      exact hStep
    case device.completeSuspend _ =>
      dsimp only; split
      · exact hPrev
      · exact hStep

private theorem stepMmioBridged_preserves_profile_features_locked
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (bs : MmioBridgedState) (act : MmioAction) (memAvailIdx : Option (BitVec 16))
    (hTInv : MmioInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true →
      profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps false = true)
    (hGuard : ∀ offset width val, act = .driver (.writeReg offset width val) →
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      offset = mmioOffset .status → width = 4 →
      bs.transport.status = STATUS_INIT_DRIVER → val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat →
      profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps false = true) :
    (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
      (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures cfg.featureDeps false = true :=
  stepMmioBridged_preserves_features_locked_prop
    (fun df => profile.acceptedFeaturesValid .mmio cfg.offeredFeatures df cfg.featureDeps false = true)
    cfg pol bs act memAvailIdx hTInv hPrev hGuard

/-! ## 4. Full Inductive Device Invariants (`PciDeviceInv` & `MmioDeviceInv`) -/

@[oasis_helper] theorem applyQueueFeatureMask_length (allow : Nat → Bool) (qs : List QueueSlotConfig) :
    (applyQueueFeatureMask allow qs).length = qs.length := by
  simp [applyQueueFeatureMask]

@[oasis_helper] theorem applyQueueFeatureMask_getElem? (allow : Nat → Bool) (qs : List QueueSlotConfig) (i : Nat) :
    (applyQueueFeatureMask allow qs)[i]? =
      qs[i]?.map (fun q => if allow i then q else { q with maxSize := 0, size := 0 }) := by
  unfold applyQueueFeatureMask
  rw [List.getElem?_mapIdx]

@[oasis_helper] theorem applyQueueFeatureMask_bounds (allow : Nat → Bool) (qs : List QueueSlotConfig)
    {i : Nat} {q' : QueueSlotConfig}
    (h : (applyQueueFeatureMask allow qs)[i]? = some q') :
    ∃ q, qs[i]? = some q ∧
      q'.enabled = q.enabled ∧
      q'.maxSize ≤ q.maxSize ∧
      (q' = q ∨ (q'.maxSize = 0 ∧ q'.size = 0)) := by
  rw [applyQueueFeatureMask_getElem?] at h
  cases hq : qs[i]? with
  | none => simp [hq] at h
  | some q =>
    simp only [hq, Option.map_some, Option.some.injEq] at h
    subst h
    by_cases ha : allow i = true
    · exact ⟨q, rfl, by simp [ha], by simp [ha], Or.inl (by simp [ha])⟩
    · have haF : allow i = false := Bool.eq_false_iff.mpr ha
      exact ⟨q, rfl, by simp [haF], by simp [haF], Or.inr (by simp [haF])⟩

private theorem pciBridgedInv_with_configBytes
    {cfg : PciDeviceConfig} {bs : PciBridgedState} (h : PciBridgedInv cfg bs) (newBytes : List UInt8) :
    PciBridgedInv cfg
      { bs with transport := { bs.transport with
        configSpace := { bs.transport.configSpace with deviceConfig := newBytes } } } := by
  rcases h with ⟨hT, hA, hE⟩
  refine ⟨hT, hA, ?_⟩
  intro i q hLkp hEn
  exact hE i q hLkp hEn

private theorem mmioBridgedInv_with_configBytes
    {cfg : MmioDeviceConfig} {bs : MmioBridgedState} (h : MmioBridgedInv cfg bs) (newBytes : List UInt8) :
    MmioBridgedInv cfg
      { bs with transport := { bs.transport with
        configSpace := { bs.transport.configSpace with deviceConfig := newBytes } } } := by
  rcases h with ⟨hT, hA, hE⟩
  exact ⟨hT, hA, hE⟩

private theorem pciBridgedInv_applyQueueFeatureMask_of_unlocked
    {cfg : PciDeviceConfig} {bs : PciBridgedState} (h : PciBridgedInv cfg bs)
    (allow : Nat → Bool)
    (hNoActive : bs.activeQueues = [])
    (hAllDis : ∀ (i : Nat) (q : QueueSlotConfig), bs.transport.queues[i]? = some q → q.enabled = false) :
    PciBridgedInv cfg
      { bs with transport := { bs.transport with
        queues := applyQueueFeatureMask allow bs.transport.queues } } := by
  rcases h with ⟨⟨hQLen, hFok, hFeat, hQEn, hAdmLen, hAdmEn⟩, _, hE⟩
  refine ⟨⟨?_, hFok, hFeat, ?_, hAdmLen, hAdmEn⟩, ?_, ?_⟩
  · dsimp only; rw [applyQueueFeatureMask_length]; exact hQLen
  · intro i q' hq' hEn
    dsimp only at hq'
    rcases applyQueueFeatureMask_bounds allow bs.transport.queues hq' with ⟨q, hq, hEnEq, _, _⟩
    rw [hAllDis i q hq] at hEnEq
    rw [hEnEq] at hEn; cases hEn
  · intro p hp; dsimp only at hp; rw [hNoActive] at hp; cases hp
  · intro i q' hLkp hEn
    unfold lookupPciQueue? at hLkp
    dsimp only at hLkp
    rw [applyQueueFeatureMask_getElem?] at hLkp
    cases hq : bs.transport.queues[i]? with
    | some q =>
      rw [hq] at hLkp
      simp only [Option.map_some, Option.some.injEq] at hLkp
      subst hLkp
      have hDis := hAllDis i q hq
      by_cases ha : allow i = true <;> simp [ha, hDis] at hEn
    | none =>
      rw [hq] at hLkp
      simp only [Option.map_none] at hLkp
      have hOld : lookupPciQueue? cfg bs.transport i = some q' := by
        unfold lookupPciQueue?
        rw [hq]
        simpa [pciAdminVqActive, PciState.negotiated, applyQueueFeatureMask_length] using hLkp
      rcases hE i q' hOld hEn with ⟨aq, hAq, _⟩
      rw [hNoActive] at hAq; simp [lookupActiveQueue] at hAq

private theorem mmioBridgedInv_applyQueueFeatureMask_of_unlocked
    {cfg : MmioDeviceConfig} {bs : MmioBridgedState} (h : MmioBridgedInv cfg bs)
    (allow : Nat → Bool)
    (hNoActive : bs.activeQueues = [])
    (hAllDis : ∀ (i : Nat) (q : QueueSlotConfig), bs.transport.queues[i]? = some q → q.enabled = false) :
    MmioBridgedInv cfg
      { bs with transport := { bs.transport with
        queues := applyQueueFeatureMask allow bs.transport.queues } } := by
  rcases h with ⟨⟨hQLen, hFok, hFeat, hQEn⟩, _, _⟩
  refine ⟨⟨?_, hFok, hFeat, ?_⟩, ?_, ?_⟩
  · dsimp only; rw [applyQueueFeatureMask_length]; exact hQLen
  · intro i q' hq' hEn
    dsimp only at hq'
    rcases applyQueueFeatureMask_bounds allow bs.transport.queues hq' with ⟨q, hq, hEnEq, _, _⟩
    rw [hAllDis i q hq] at hEnEq
    rw [hEnEq] at hEn; cases hEn
  · intro p hp; dsimp only at hp; rw [hNoActive] at hp; cases hp
  · intro i q' hq' hEn
    dsimp only at hq'
    rcases applyQueueFeatureMask_bounds allow bs.transport.queues hq' with ⟨q, hq, hEnEq, _, _⟩
    rw [hAllDis i q hq] at hEnEq
    rw [hEnEq] at hEn; cases hEn

private theorem pciBridged_unlocked_queues_disabled
    {cfg : PciDeviceConfig} {bs : PciBridgedState} (h : PciBridgedInv cfg bs)
    (hUnl : bs.transport.featuresLocked = false) :
    bs.activeQueues = [] ∧ (∀ (i : Nat) (q : QueueSlotConfig), bs.transport.queues[i]? = some q → q.enabled = false) := by
  rcases h with ⟨hT, hA, _⟩
  constructor
  · cases hAq : bs.activeQueues with
    | nil => rfl
    | cons p rest =>
      have hL := (hA p (by rw [hAq]; exact List.mem_cons_self)).1
      rw [hUnl] at hL; cases hL
  · intro i q hq
    cases hEn : q.enabled with
    | false => rfl
    | true =>
      have hL := (hT.2.2.2.1 i q hq hEn).1
      rw [hUnl] at hL; cases hL

private theorem mmioBridged_unlocked_queues_disabled
    {cfg : MmioDeviceConfig} {bs : MmioBridgedState} (h : MmioBridgedInv cfg bs)
    (hUnl : bs.transport.featuresLocked = false) :
    bs.activeQueues = [] ∧ (∀ (i : Nat) (q : QueueSlotConfig), bs.transport.queues[i]? = some q → q.enabled = false) := by
  rcases h with ⟨hT, hA, _⟩
  constructor
  · cases hAq : bs.activeQueues with
    | nil => rfl
    | cons p rest =>
      have hL := (hA p (by rw [hAq]; exact List.mem_cons_self)).1
      rw [hUnl] at hL; cases hL
  · intro i q hq
    cases hEn : q.enabled with
    | false => rfl
    | true =>
      have hL := (hT.2.2.2 i q hq hEn).1
      rw [hUnl] at hL; cases hL

private theorem stepPciBridged_featuresOk_preserves_queues
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (memAvailIdx : Option (BitVec 16))
    (hSt : bs.transport.status = STATUS_INIT_DRIVER) :
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.queues =
      bs.transport.queues ∧
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.activeQueues =
      bs.activeQueues := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  unfold stepPciBridged stepPci stepPciWriteCommon
  simp only [pciCommonAccess, pciCommonRegisterABI, hSt]
  cases hB : (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap)
  · simp [hRej]
  · simp [hAdv, hNe0]

private theorem stepMmioBridged_featuresOk_preserves_queues
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (memAvailIdx : Option (BitVec 16))
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    {val : Nat} (hVal : val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat) :
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.queues =
      bs.transport.queues ∧
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.activeQueues =
      bs.activeQueues := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hNotQ : isMmioQueueConfigOffset (mmioOffset .status) = false := by decide
  have hNotReady : (mmioOffset .status == mmioOffset .queueReady) = false := by decide
  have hNotNotif : (mmioOffset .status == mmioOffset .queueNotify) = false := by decide
  have hBv : (BitVec.ofNat 32 val).toNat = STATUS_INIT_FEATURES_OK.toNat := by
    simpa [BitVec.toNat_ofNat, U32_MOD] using hVal
  by_cases hPh : cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER
  · unfold stepMmioBridged stepMmio stepMmioWrite
    simp [hPh]
  · cases hB : (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
        driverAcceptedFeaturesValid .mmio cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps)
    · unfold stepMmioBridged stepMmio stepMmioWrite
      simp [hPh, mmioRegisterABI, hBv, hSt, hB, hRej]
    · have hStep : stepMmio cfg bs.transport (.driver (.writeReg (mmioOffset .status) 4 val)) =
          .ok { bs.transport with
            status := STATUS_INIT_FEATURES_OK
            featuresLocked := true
            activated := bs.transport.activated || statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK
            suspendTransition := .none } := by
        unfold stepMmio stepMmioWrite
        have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
        simp only [hPh, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI, hBv, hSt, hB]
        rw [hAdv]
        simp [hFok]
      unfold stepMmioBridged
      rw [hStep]
      simp [hVal, hNe0, hNotReady, hNotNotif, hNotQ]

private theorem isPciQueueReadyForPop_of_not_live {σ : Type}
    (ds : PciDeviceState σ) (qIdx : Nat) (isPacked : Bool)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false) :
    isPciQueueReadyForPop ds qIdx isPacked = false := by
  unfold isPciQueueReadyForPop
  cases ds.bridged.transport.queues[qIdx]? with
  | none => rfl
  | some q =>
    cases isPacked <;> simp [canStepBridgedQueue, BridgedQueueOp.isSuspendDrainOp, hNotLive]

private theorem isMmioQueueReadyForPop_of_not_live {σ : Type}
    (ds : MmioDeviceState σ) (qIdx : Nat) (isPacked : Bool)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false) :
    isMmioQueueReadyForPop ds qIdx isPacked = false := by
  unfold isMmioQueueReadyForPop
  cases ds.bridged.transport.queues[qIdx]? with
  | none => rfl
  | some q =>
    cases isPacked <;> simp [canStepBridgedQueue, BridgedQueueOp.isSuspendDrainOp, hNotLive]

/-- Full inductive invariant for a bridged VirtIO 1.4 PCI device (§4.1, §5):
    1. Static transport configuration complies with `profile` (`pciConfigValid`).
    2. Phase 2 `PciBridgedInv cfg ds.bridged` holds (including Phase 1a `layoutWF` on enabled queues).
    3. Every in-flight Split/Packed request's writable ranges lie within guest RAM `cfg.ram`.
    4. Once `FEATURES_OK` locks features (`featuresLocked = true`), `driverFeatures` satisfies
       `profile.acceptedFeaturesValid` (including all `deviceFeatureDeps`, §2.2, §6). -/
@[expose] def PciDeviceInv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (ds : PciDeviceState σ) : Prop :=
  profile.pciConfigValid cfg = true ∧
  PciBridgedInv cfg ds.bridged ∧
  (∀ p ∈ ds.bridged.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
  (ds.bridged.transport.featuresLocked = true →
    profile.acceptedFeaturesValid .pci cfg.offeredFeatures
      ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true)

/-- Full inductive invariant for a bridged VirtIO 1.4 MMIO device (§4.2, §5):
    1. Static transport configuration complies with `profile` (`mmioConfigValid`).
    2. Phase 2 `MmioBridgedInv cfg ds.bridged` holds (including Phase 1a `layoutWF` on enabled queues).
    3. Every in-flight Split/Packed request's writable ranges lie within guest RAM `cfg.ram`.
    4. Once `FEATURES_OK` locks features (`featuresLocked = true`), `driverFeatures` satisfies
       `profile.acceptedFeaturesValid` (including all `deviceFeatureDeps`, §2.2, §6). -/
@[expose] def MmioDeviceInv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (ds : MmioDeviceState σ) : Prop :=
  profile.mmioConfigValid cfg = true ∧
  MmioBridgedInv cfg ds.bridged ∧
  (∀ p ∈ ds.bridged.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
  (ds.bridged.transport.featuresLocked = true →
    profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
      ds.bridged.transport.driverFeatures cfg.featureDeps false = true)

@[oasis_helper] theorem initPciDeviceState_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hCfg : profile.pciConfigValid cfg = true) :
    PciDeviceInv profile cfg (initPciDeviceState proto cfg mem) := by
  unfold initPciDeviceState
  dsimp only
  split
  · exact ⟨hCfg, initPciBridgedState_inv cfg, (fun _ hp => by cases hp),
      (fun h => by simp [initPciBridgedState, initPciState] at h)⟩
  · exact ⟨hCfg, pciBridgedInv_with_configBytes (initPciBridgedState_inv cfg) _,
      (fun _ hp => by cases hp),
      (fun h => by simp [initPciBridgedState, initPciState] at h)⟩

@[oasis_helper] theorem initMmioDeviceState_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hCfg : profile.mmioConfigValid cfg = true) :
    MmioDeviceInv profile cfg (initMmioDeviceState proto cfg mem) := by
  unfold initMmioDeviceState
  dsimp only
  split
  · exact ⟨hCfg, initMmioBridgedState_inv cfg, (fun _ hp => by cases hp),
      (fun h => by simp [initMmioBridgedState, initMmioState] at h)⟩
  · exact ⟨hCfg, mmioBridgedInv_with_configBytes (initMmioBridgedState_inv cfg) _,
      (fun _ hp => by cases hp),
      (fun h => by simp [initMmioBridgedState, initMmioState] at h)⟩

@[oasis_helper] theorem stepPciDevicePopSplit_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (availIdx availHead : BitVec 16) (directDescs indDescs : List (Nat × SplitDesc)) :
    PciDeviceInv profile cfg (stepPciDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs).1 := by
  unfold stepPciDevicePopSplit
  cases ds.bridged.transport.queues[qIdx]? with
  | none => dsimp only; split <;> exact hInv
  | some _ =>
    have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
      (.split (.popAvail availIdx availHead directDescs indDescs))
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
      stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDeviceCompleteSplit_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (headIdx : BitVec 16) :
    PciDeviceInv profile cfg (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 := by
  have hQInv : ∀ op, PciDeviceInv profile cfg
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
                | deferred _ _ => exact hInv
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

@[oasis_helper] theorem stepPciDeviceCheckSplitNotify_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (availFlags usedEvent : BitVec 16) :
    PciDeviceInv profile cfg (stepPciDeviceCheckSplitNotify cfg pol ds qIdx availFlags usedEvent).1 := by
  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.checkUsedNotify availFlags usedEvent))
  exact ⟨hInv.1,
    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepPciDeviceCheckSplitNotify, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDevicePopPacked_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc)) :
    PciDeviceInv profile cfg (stepPciDevicePopPacked cfg pol ds qIdx directDescs indDescs).1 := by
  unfold stepPciDevicePopPacked
  cases ds.bridged.transport.queues[qIdx]? with
  | none => dsimp only; split <;> exact hInv
  | some _ =>
    have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
      (.packed (.popAvail directDescs indDescs))
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
      stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDeviceCompletePacked_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    PciDeviceInv profile cfg (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 := by
  have hQInv : ∀ op, PciDeviceInv profile cfg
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
                | deferred _ _ => exact hInv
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

@[oasis_helper] theorem stepPciDeviceCheckPackedNotify_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex) :
    PciDeviceInv profile cfg (stepPciDeviceCheckPackedNotify cfg pol ds qIdx mode eventOff).1 := by
  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.checkUsedNotify mode eventOff))
  exact ⟨hInv.1,
    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepPciDeviceCheckPackedNotify, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem serveSplit_step_prop {S : Type} {P : S → Prop}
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

@[oasis_helper] theorem servePacked_step_prop {S : Type} {P : S → Prop}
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

@[oasis_helper] theorem stepPciDeviceQueue_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (act : DeviceQueueAction) :
    PciDeviceInv profile cfg (stepPciDeviceQueue proto cfg pol ds act).1 := by
  cases act with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp only [stepPciDeviceQueue]
    split
    · exact hInv
    · exact stepPciDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
  | completeSplit qIdx headIdx =>
    exact stepPciDeviceCompleteSplit_preserves_inv profile proto cfg pol hInv qIdx headIdx
  | checkSplitNotify qIdx aFlags uEv =>
    exact stepPciDeviceCheckSplitNotify_preserves_inv profile cfg pol hInv qIdx aFlags uEv
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    simp only [stepPciDeviceQueue]
    split
    · exact hInv
    · have h1 := stepPciDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
      exact serveSplit_step_prop
        (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
        (fun req => stepPciDeviceCompleteSplit proto cfg pol
          (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
        (fun s => stepPciDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
        h1
        (fun req _ => stepPciDeviceCompleteSplit_preserves_inv profile proto cfg pol h1 qIdx req.headIdx)
        (fun req _ _ _ _ =>
          stepPciDeviceCheckSplitNotify_preserves_inv profile cfg pol
            (stepPciDeviceCompleteSplit_preserves_inv profile proto cfg pol h1 qIdx req.headIdx) qIdx aFlags uEv)
  | popPacked qIdx dDescs iDescs =>
    simp only [stepPciDeviceQueue]
    split
    · exact hInv
    · exact stepPciDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
  | completePacked qIdx bufId =>
    exact stepPciDeviceCompletePacked_preserves_inv profile proto cfg pol hInv qIdx bufId
  | checkPackedNotify qIdx mode evOff =>
    exact stepPciDeviceCheckPackedNotify_preserves_inv profile cfg pol hInv qIdx mode evOff
  | servePacked qIdx dDescs iDescs mode evOff =>
    simp only [stepPciDeviceQueue]
    split
    · exact hInv
    · have h1 := stepPciDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
      exact servePacked_step_prop
        (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs)
        (fun req => stepPciDeviceCompletePacked proto cfg pol
          (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
        (fun s => stepPciDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
        h1
        (fun req _ => stepPciDeviceCompletePacked_preserves_inv profile proto cfg pol h1 qIdx req.bufferId)
        (fun req _ _ _ _ _ =>
          stepPciDeviceCheckPackedNotify_preserves_inv profile cfg pol
            (stepPciDeviceCompletePacked_preserves_inv profile proto cfg pol h1 qIdx req.bufferId) qIdx mode evOff)

@[oasis_helper] theorem stepPciDevice_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (act : PciDeviceAction) :
    PciDeviceInv profile cfg (stepPciDevice profile proto cfg pol ds act).1 := by
  cases act with
  | transport tAct memAvailIdx =>
    unfold stepPciDevice
    rcases tAct with op | op <;> cases op
    case driver.writeDeviceConfig offset width val =>
      dsimp only
      cases proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
          ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
      | delegateTransport =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hInv.1,
          stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepPciBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
      | handled dev' newBytes? =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases newBytes? with
          | none =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
          | some newBytes =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hL : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨hInv.1, pciBridgedInv_with_configBytes hInv.2.1 newBytes, hInv.2.2.1, hInv.2.2.2⟩
              · simp only [↓reduceIte]; exact hInv
            · simp only [↓reduceIte]; exact hInv
        · simp only [↓reduceIte]; exact hInv
      | rejectReadOnly =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
      | rejectNotAllowed =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
    case device.updateConfig offset newBytes =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · exact ⟨hInv.1,
          stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepPciBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
    case driver.writeCommon offset width val =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · rename_i hNotBlocked
        have hGuard : ∀ off w v, PciAction.driver (.writeCommon offset width val) = .driver (.writeCommon off w v) →
            off = pciCommonOffset .deviceStatus → w = pciAccessWidth .deviceStatus →
            ds.bridged.transport.status = STATUS_INIT_DRIVER → v = STATUS_INIT_FEATURES_OK.toNat →
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true := by
          intro off w v hEq hOff hW hSt hVal
          cases hEq
          simp only [pciCommonAccess, hOff, hW, hSt, hVal, beq_self_eq_true, Bool.true_and,
            Bool.not_eq_true'] at hNotBlocked
          cases hP : (profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) with
          | false => exact False.elim (hNotBlocked hP)
          | true => exact (Bool.and_eq_true _ _).mp hP |>.2
        have hBrInv : PciBridgedInv cfg (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1 :=
          stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx
        have hRam : ∀ p ∈ (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.activeQueues,
            ActiveQueueInFlightRamValid cfg.ram p.2 :=
          stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1
        have hFeat : (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.transport.featuresLocked = true →
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.transport.driverFeatures
              cfg.featureDeps cfg.sriovCap = true :=
          stepPciBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 hGuard
        dsimp only
        cases hTOut : (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).2.1 with
        | ok _ =>
          dsimp only
          split
          · split
            · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
            · exact ⟨hInv.1, pciBridgedInv_with_configBytes hBrInv _, hRam, hFeat⟩
          · split
            · rename_i hCond
              simp only [pciCommonAccess, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
              rcases hCond with ⟨⟨⟨⟨hOff, hW⟩, hSt⟩, hUnl⟩, hVal⟩
              subst hOff hW hVal
              split
              · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
              · have hDis0 := pciBridged_unlocked_queues_disabled hInv.2.1 hUnl
                have hPres := stepPciBridged_featuresOk_preserves_queues cfg pol ds.bridged memAvailIdx hSt
                have hNoAq : (stepPciBridged cfg pol ds.bridged (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.activeQueues = [] :=
                  hPres.2.trans hDis0.1
                have hAllDis : ∀ (i : Nat) (q : QueueSlotConfig),
                    (stepPciBridged cfg pol ds.bridged (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.queues[i]? = some q →
                    q.enabled = false := by
                  rw [hPres.1]; exact hDis0.2
                exact ⟨hInv.1, pciBridgedInv_applyQueueFeatureMask_of_unlocked hBrInv _ hNoAq hAllDis, hRam, hFeat⟩
            · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
        | readOk _ _ | featuresRejected _ | rejected _ _ =>
          exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hInv.1,
        stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
        stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
        stepPciBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
          hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
  | queue qAct =>
    exact stepPciDeviceQueue_preserves_inv profile proto cfg pol hInv qAct

/-- **Inductive PCI Device Trace Invariant Preservation (§4.1, §5)**:
    any finite sequence of `PciDeviceAction`s starting from a valid `PciDeviceInv` state
    preserves `PciDeviceInv`. -/
@[oasis_helper] theorem T_pciDevice_trace_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (acts : List PciDeviceAction)
    (hInv : PciDeviceInv profile cfg ds) :
    PciDeviceInv profile cfg (runPciDeviceTrace profile proto cfg pol ds acts).1 := by
  have hFold : ∀ (xs : List PciDeviceAction) (cur : PciDeviceState σ) (acc : List PciDeviceStepResult),
      PciDeviceInv profile cfg cur →
      PciDeviceInv profile cfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepPciDevice profile proto cfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepPciDevice_preserves_inv profile proto cfg pol h a)
  exact hFold acts ds [] hInv

@[oasis_helper] theorem stepMmioDevicePopSplit_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (availIdx availHead : BitVec 16) (directDescs indDescs : List (Nat × SplitDesc)) :
    MmioDeviceInv profile cfg (stepMmioDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.popAvail availIdx availHead directDescs indDescs))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDevicePopSplit, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDeviceCompleteSplit_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (headIdx : BitVec 16) :
    MmioDeviceInv profile cfg (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 := by
  have hQInv : ∀ op, MmioDeviceInv profile cfg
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
                | deferred _ _ => exact hInv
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

@[oasis_helper] theorem stepMmioDeviceCheckSplitNotify_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (availFlags usedEvent : BitVec 16) :
    MmioDeviceInv profile cfg (stepMmioDeviceCheckSplitNotify cfg pol ds qIdx availFlags usedEvent).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.checkUsedNotify availFlags usedEvent))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDeviceCheckSplitNotify, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDevicePopPacked_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc)) :
    MmioDeviceInv profile cfg (stepMmioDevicePopPacked cfg pol ds qIdx directDescs indDescs).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.popAvail directDescs indDescs))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDevicePopPacked, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDeviceCompletePacked_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    MmioDeviceInv profile cfg (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 := by
  have hQInv : ∀ op, MmioDeviceInv profile cfg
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
                | deferred _ _ => exact hInv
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

@[oasis_helper] theorem stepMmioDeviceCheckPackedNotify_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex) :
    MmioDeviceInv profile cfg (stepMmioDeviceCheckPackedNotify cfg pol ds qIdx mode eventOff).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.checkUsedNotify mode eventOff))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDeviceCheckPackedNotify, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDeviceQueue_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (act : DeviceQueueAction) :
    MmioDeviceInv profile cfg (stepMmioDeviceQueue proto cfg pol ds act).1 := by
  cases act with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp only [stepMmioDeviceQueue]
    split
    · exact hInv
    · exact stepMmioDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
  | completeSplit qIdx headIdx =>
    exact stepMmioDeviceCompleteSplit_preserves_inv profile proto cfg pol hInv qIdx headIdx
  | checkSplitNotify qIdx aFlags uEv =>
    exact stepMmioDeviceCheckSplitNotify_preserves_inv profile cfg pol hInv qIdx aFlags uEv
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    simp only [stepMmioDeviceQueue]
    split
    · exact hInv
    · have h1 := stepMmioDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
      exact serveSplit_step_prop
        (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
        (fun req => stepMmioDeviceCompleteSplit proto cfg pol
          (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
        (fun s => stepMmioDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
        h1
        (fun req _ => stepMmioDeviceCompleteSplit_preserves_inv profile proto cfg pol h1 qIdx req.headIdx)
        (fun req _ _ _ _ =>
          stepMmioDeviceCheckSplitNotify_preserves_inv profile cfg pol
            (stepMmioDeviceCompleteSplit_preserves_inv profile proto cfg pol h1 qIdx req.headIdx) qIdx aFlags uEv)
  | popPacked qIdx dDescs iDescs =>
    simp only [stepMmioDeviceQueue]
    split
    · exact hInv
    · exact stepMmioDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
  | completePacked qIdx bufId =>
    exact stepMmioDeviceCompletePacked_preserves_inv profile proto cfg pol hInv qIdx bufId
  | checkPackedNotify qIdx mode evOff =>
    exact stepMmioDeviceCheckPackedNotify_preserves_inv profile cfg pol hInv qIdx mode evOff
  | servePacked qIdx dDescs iDescs mode evOff =>
    simp only [stepMmioDeviceQueue]
    split
    · exact hInv
    · have h1 := stepMmioDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
      exact servePacked_step_prop
        (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs)
        (fun req => stepMmioDeviceCompletePacked proto cfg pol
          (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
        (fun s => stepMmioDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
        h1
        (fun req _ => stepMmioDeviceCompletePacked_preserves_inv profile proto cfg pol h1 qIdx req.bufferId)
        (fun req _ _ _ _ _ =>
          stepMmioDeviceCheckPackedNotify_preserves_inv profile cfg pol
            (stepMmioDeviceCompletePacked_preserves_inv profile proto cfg pol h1 qIdx req.bufferId) qIdx mode evOff)

@[oasis_helper] theorem stepMmioDevice_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (act : MmioDeviceAction) :
    MmioDeviceInv profile cfg (stepMmioDevice profile proto cfg pol ds act).1 := by
  cases act with
  | transport tAct memAvailIdx =>
    unfold stepMmioDevice
    rcases tAct with op | op <;> cases op
    case device.updateConfig offset newBytes =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · exact ⟨hInv.1,
          stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepMmioBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
    case driver.writeReg offset width val =>
      have hFallback : MmioDeviceInv profile cfg
          (let blockedProfileFeatures :=
            cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER &&
            offset == mmioOffset .status && width == 4 &&
            ds.bridged.transport.status == STATUS_INIT_DRIVER &&
            (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat &&
            !(profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
              profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
                ds.bridged.transport.driverFeatures cfg.featureDeps false)
          if blockedProfileFeatures then
            (ds, MmioDeviceStepResult.transportStep (.featuresRejected ds.bridged.transport) none)
          else
            let (b', tOut, kOut) := stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx
            let devState' :=
              match tOut, MmioAction.driver (.writeReg offset width val) with
              | .ok _, .driver (.writeReg offset width val) =>
                if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
                  proto.onEvent .reset ds.devState
                else if offset == mmioOffset .status && width == 4 &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat then
                  proto.onEvent (.featuresLocked b'.transport.driverFeatures) ds.devState
                else if isMmioQueueConfigOffset offset && width == 4 then
                  proto.onEvent (.queueReset ds.bridged.transport.queueSelect.toNat) ds.devState
                else
                  ds.devState
              | .ok _, .device (.completeQueueReset qIdx) => proto.onEvent (.queueReset qIdx) ds.devState
              | _, _ => ds.devState
            let (bFinal, tOutFinal) :=
              match MmioAction.driver (.writeReg offset width val), tOut with
              | .driver (.writeReg offset width val), .ok _ =>
                if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
                  let initBytes := proto.initConfigBytes cfg.configSpaceSize
                  if initBytes == b'.transport.configSpace.deviceConfig then (b', tOut)
                  else
                    let cs' := { b'.transport.configSpace with deviceConfig := initBytes }
                    let t' := { b'.transport with configSpace := cs' }
                    ({ b' with transport := t' }, .ok t')
                else if offset == mmioOffset .status && width == 4 &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    !ds.bridged.transport.featuresLocked &&
                    (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat then
                  let qs' := applyQueueFeatureMask
                    (proto.queueAllowedAfterFeatures b'.transport.driverFeatures) b'.transport.queues
                  if qs' == b'.transport.queues then (b', tOut)
                  else
                    let t' := { b'.transport with queues := qs' }
                    ({ b' with transport := t' }, .ok t')
                else (b', tOut)
              | _, _ => (b', tOut)
            ({ bridged := bFinal, mem := ds.mem, devState := devState' }, MmioDeviceStepResult.transportStep tOutFinal kOut)).1 := by
        dsimp only
        split
        · exact hInv
        · rename_i hNotBlocked
          have hGuard : ∀ off w v, MmioAction.driver (.writeReg offset width val) = .driver (.writeReg off w v) →
              cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
              off = mmioOffset .status → w = 4 →
              ds.bridged.transport.status = STATUS_INIT_DRIVER → v % U32_MOD = STATUS_INIT_FEATURES_OK.toNat →
              profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
                ds.bridged.transport.driverFeatures cfg.featureDeps false = true := by
            intro off w v hEq hNotPh hOff hW hSt hVal
            cases hEq
            have hNeB : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hNotPh
            simp only [hNeB, hOff, hW, hSt, hVal, beq_self_eq_true, Bool.true_and,
              Bool.not_eq_true'] at hNotBlocked
            cases hP : (profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
              profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
                ds.bridged.transport.driverFeatures cfg.featureDeps false) with
            | false => exact False.elim (hNotBlocked hP)
            | true => exact (Bool.and_eq_true _ _).mp hP |>.2
          have hBrInv : MmioBridgedInv cfg (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1 :=
            stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx
          have hRam : ∀ p ∈ (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.activeQueues,
              ActiveQueueInFlightRamValid cfg.ram p.2 :=
            stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1
          have hFeat : (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.featuresLocked = true →
              profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
                (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.driverFeatures
                cfg.featureDeps false = true :=
            stepMmioBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
              hInv.2.1.1 hInv.2.2.2 hGuard
          cases hTOut : (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).2.1 with
          | ok _ =>
            dsimp only
            split
            · split
              · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
              · exact ⟨hInv.1, mmioBridgedInv_with_configBytes hBrInv _, hRam, hFeat⟩
            · split
              · rename_i hCond
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
                rcases hCond with ⟨⟨⟨⟨hOff, hW⟩, hSt⟩, hUnl⟩, hVal⟩
                subst hOff hW
                split
                · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
                · have hDis0 := mmioBridged_unlocked_queues_disabled hInv.2.1 hUnl
                  have hPres := stepMmioBridged_featuresOk_preserves_queues cfg pol ds.bridged memAvailIdx hSt hVal
                  have hNoAq : (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.activeQueues = [] :=
                    hPres.2.trans hDis0.1
                  have hAllDis : ∀ (i : Nat) (q : QueueSlotConfig),
                      (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.queues[i]? = some q →
                      q.enabled = false := by
                    rw [hPres.1]; exact hDis0.2
                  exact ⟨hInv.1, mmioBridgedInv_applyQueueFeatureMask_of_unlocked hBrInv _ hNoAq hAllDis, hRam, hFeat⟩
              · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
          | readOk _ _ | featuresRejected _ | rejected _ _ =>
            exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
      dsimp only
      by_cases hOff : offset ≥ mmioRegisterLayout.size
      · simp only [hOff, ↓reduceIte]
        cases proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
            (offset - mmioRegisterLayout.size) width val) ds.devState with
        | delegateTransport =>
          exact hFallback
        | handled dev' newBytes? =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases newBytes? with
              | none =>
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
                  simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
              | some newBytes =>
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hL : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hInv.1, mmioBridgedInv_with_configBytes hInv.2.1 newBytes, hInv.2.2.1, hInv.2.2.2⟩
                  · simp only [↓reduceIte]; exact hInv
                · simp only [↓reduceIte]; exact hInv
            · simp only [↓reduceIte]; exact hInv
          · simp only [↓reduceIte]; exact hInv
        | rejectReadOnly =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
          · simp only [↓reduceIte]; exact hInv
        | rejectNotAllowed =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
          · simp only [↓reduceIte]; exact hInv
      · simp only [hOff, ↓reduceIte]
        exact hFallback
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hInv.1,
        stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
        stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
        stepMmioBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
          hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
  | queue qAct =>
    exact stepMmioDeviceQueue_preserves_inv profile proto cfg pol hInv qAct

/-- **Inductive MMIO Device Trace Invariant Preservation (§4.2, §5)**:
    any finite sequence of `MmioDeviceAction`s starting from a valid `MmioDeviceInv` state
    preserves `MmioDeviceInv`. -/
@[oasis_helper] theorem T_mmioDevice_trace_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (acts : List MmioDeviceAction)
    (hInv : MmioDeviceInv profile cfg ds) :
    MmioDeviceInv profile cfg (runMmioDeviceTrace profile proto cfg pol ds acts).1 := by
  have hFold : ∀ (xs : List MmioDeviceAction) (cur : MmioDeviceState σ) (acc : List MmioDeviceStepResult),
      MmioDeviceInv profile cfg cur →
      MmioDeviceInv profile cfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepMmioDevice profile proto cfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepMmioDevice_preserves_inv profile proto cfg pol h a)
  exact hFold acts ds [] hInv

/-! ## 5. Downstream Semantic Consequence Theorems -/

/-- **PCI Full Reset Wiping Theorem (§2.4, §4.1.4.3.1)**:
    Writing `0` to PCI `device_status` from ANY state wipes ALL active queues and in-flight
    requests (`activeQueues = []`, `activeQueueInFlightCount = 0`), invokes `proto.onEvent .reset`,
    sets `status = 0`, and leaves guest `ByteMem` completely unmodified. -/
@[oasis_helper] theorem T_pciDevice_reset_wipes_queues_and_resets_dev {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) :
    let res := stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus 0)))
    res.1.bridged.transport.status = 0 ∧
    res.1.bridged.activeQueues = [] ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    res.1.devState = proto.onEvent .reset ds.devState ∧
    res.1.mem = ds.mem := by
  have hT := (T_pci_reset_complete cfg ds.bridged.transport).1
  have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
  unfold stepPciDevice stepPciBridged
  simp only [pciCommonAccess, hT, hNe, beq_self_eq_true, Bool.and_self,
    Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  split <;> exact ⟨by simp [resetPciState, initPciState], rfl, rfl, trivial, trivial⟩

/-- **MMIO Full Reset Wiping Theorem (§2.4, §4.2.2.1)**:
    On any non-placeholder MMIO device (`cfg.deviceId ≠ 0`), writing `0` to MMIO `Status` wipes
    ALL active queues and in-flight requests, invokes `proto.onEvent .reset`, sets `status = 0`, and
    leaves guest `ByteMem` completely unmodified. -/
@[oasis_helper] theorem T_mmioDevice_reset_wipes_queues_and_resets_dev {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
    let res := stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 0)))
    res.1.bridged.transport.status = 0 ∧
    res.1.bridged.activeQueues = [] ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    res.1.devState = proto.onEvent .reset ds.devState ∧
    res.1.mem = ds.mem := by
  have hT := (T_mmio_reset_complete cfg ds.bridged.transport hDev).1
  have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
  unfold stepMmioDevice stepMmioBridged
  simp only [hNotCfg, hT, hNe, Nat.zero_mod, beq_self_eq_true,
    Bool.and_self, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  split <;> exact ⟨by simp [resetMmioState, initMmioState], rfl, rfl, trivial, trivial⟩

/-- **PCI Per-Queue Reset Isolation Theorem (`VIRTIO_F_RING_RESET`, §2.6.1, §4.1.4.3.1)**:
    Completing a per-queue reset on a resetting queue `qIdx` erases `qIdx` (wiping all its
    in-flight requests), calls `proto.onEvent (.queueReset qIdx)`, leaves every sibling queue `j ≠ qIdx`
    completely intact, and leaves guest `ByteMem` unmodified. -/
@[oasis_helper] theorem T_pciDevice_ring_reset_wipes_inflight_and_isolates_siblings {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let res := stepPciDevice profile proto cfg pol ds (.transport (.device (.completeQueueReset qIdx)))
    lookupActiveQueue res.1.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue res.1.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.devState = proto.onEvent (.queueReset qIdx) ds.devState ∧
    res.1.mem = ds.mem := by
  have hStep : stepPci cfg ds.bridged.transport (.device (.completeQueueReset qIdx)) =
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
    in-flight requests), calls `proto.onEvent (.queueReset qIdx)`, leaves every sibling queue `j ≠ qIdx`
    intact, and leaves guest `ByteMem` unmodified. -/
@[oasis_helper] theorem T_mmioDevice_ring_reset_wipes_inflight_and_isolates_siblings {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let res := stepMmioDevice profile proto cfg pol ds (.transport (.device (.completeQueueReset qIdx)))
    lookupActiveQueue res.1.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue res.1.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.devState = proto.onEvent (.queueReset qIdx) ds.devState ∧
    res.1.mem = ds.mem := by
  have hStep : stepMmio cfg ds.bridged.transport (.device (.completeQueueReset qIdx)) =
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
@[oasis_helper] theorem T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let res := stepPciDevice profile proto cfg pol ds (.queue qAct)
    res.1.bridged = ds.bridged ∧
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    res.2 = .queueStep .blockedNotOperational := by
  cases qAct with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      isPciQueueReadyForPop_of_not_live ds qIdx false hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hNotLive, stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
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
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      isPciQueueReadyForPop_of_not_live ds qIdx false hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hNotLive, stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
        classifyPopBridgeOutcome]
  | popPacked qIdx dDescs iDescs =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      isPciQueueReadyForPop_of_not_live ds qIdx true hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hNotLive, stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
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
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      isPciQueueReadyForPop_of_not_live ds qIdx true hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hNotLive, stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
        classifyPopBridgeOutcome]

/-- **MMIO Pre-`DRIVER_OK` / Non-Live Gating Theorem (§2.1.2, §3.4)**:
    Whenever `isDeviceLive = false` and `isDeviceSuspendingDrain = false`, EVERY `DeviceQueueAction`
    returns `.blockedNotOperational` and leaves state and guest `ByteMem` completely unchanged. -/
@[oasis_helper] theorem T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let res := stepMmioDevice profile proto cfg pol ds (.queue qAct)
    res.1.bridged = ds.bridged ∧
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    res.2 = .queueStep .blockedNotOperational := by
  cases qAct with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      isMmioQueueReadyForPop_of_not_live ds qIdx false hNotLive,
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
      isMmioQueueReadyForPop_of_not_live ds qIdx false hNotLive,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | popPacked qIdx dDescs iDescs =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      isMmioQueueReadyForPop_of_not_live ds qIdx true hNotLive,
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
      isMmioQueueReadyForPop_of_not_live ds qIdx true hNotLive,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]

/-- **PCI Device-Fault Propagation & Halting Theorem (§2.1.2, §3.2.1)**:
    When `latchPciDeviceFault` latches a device-protocol fault on a live PCI device, it sets
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET`, delivers a PCI config-change IRQ iff
    `pciConfigIrqWillDeliver cfg ds.bridged.transport`, and halts ALL subsequent
    `DeviceQueueAction`s with `.blockedNotOperational` while leaving guest `ByteMem` intact. -/
@[oasis_helper] theorem T_pciDevice_fault_propagates_needs_reset_and_halts {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (nextAct : DeviceQueueAction)
    (hLive : isDeviceLive ds.bridged.transport.status = true) :
    let (b', cfgIrq) := latchPciDeviceFault cfg ds.bridged qIdx
    let ds' : PciDeviceState σ := { ds with bridged := b' }
    statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    isDeviceLive ds'.bridged.transport.status = false ∧
    cfgIrq = pciConfigIrqWillDeliver cfg ds.bridged.transport ∧
    (stepPciDevice profile proto cfg pol ds' (.queue nextAct)).2 = .queueStep .blockedNotOperational ∧
    (stepPciDevice profile proto cfg pol ds' (.queue nextAct)).1.mem = ds.mem := by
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
    rw [bv8_or_64_and_64]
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
  have hBlocked := T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged profile proto cfg pol
    { ds with bridged := (latchPciDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
  exact ⟨hNrSet, hNotLive', hIrq, hBlocked.2.2.2, hBlocked.2.1⟩

/-- **MMIO Device-Fault Propagation & Halting Theorem (§2.1.2, §3.2.1, §4.2.2)**:
    When `latchMmioDeviceFault` latches a device-protocol fault on a live MMIO device, it sets
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET` AND `MMIO_INT_CONFIG_CHANGE` (`cfgIrq = true`), and
    halts ALL subsequent `DeviceQueueAction`s with `.blockedNotOperational` while leaving
    guest `ByteMem` intact. -/
@[oasis_helper] theorem T_mmioDevice_fault_propagates_needs_reset_and_halts {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (nextAct : DeviceQueueAction)
    (hLive : isDeviceLive ds.bridged.transport.status = true) :
    let (b', cfgIrq) := latchMmioDeviceFault cfg ds.bridged qIdx
    let ds' : MmioDeviceState σ := { ds with bridged := b' }
    statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    isDeviceLive ds'.bridged.transport.status = false ∧
    cfgIrq = true ∧
    (ds'.bridged.transport.interruptStatus &&& MMIO_INT_CONFIG_CHANGE) = MMIO_INT_CONFIG_CHANGE ∧
    (stepMmioDevice profile proto cfg pol ds' (.queue nextAct)).2 = .queueStep .blockedNotOperational ∧
    (stepMmioDevice profile proto cfg pol ds' (.queue nextAct)).1.mem = ds.mem := by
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
    rw [bv8_or_64_and_64]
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
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases MMIO_INT_CONFIG_CHANGE.getLsbD i <;> simp
  have hBlocked := T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged profile proto cfg pol
    { ds with bridged := (latchMmioDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
  exact ⟨hNrSet, hNotLive', hIrq, hCfgBit, hBlocked.2.2.2, hBlocked.2.1⟩

/-- **PCI Device-Profile Feature Enforcement Theorem (§2.2, §4.1, §6)**:
    Under `PciDeviceInv profile cfg ds` (for ANY `profile`, including non-empty
    `deviceFeatureDeps`), once `FEATURES_OK` locks features (`ds.bridged.transport.featuresLocked = true`),
    the negotiated `driverFeatures` is guaranteed to satisfy `DeviceProfileAcceptedFeaturesProp`
    (no undefined device-specific feature bit or unsatisfied device feature dependency can ever
    be negotiated). -/
@[oasis_helper] theorem T_pciDevice_profile_features_enforced {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (ds : PciDeviceState σ)
    (hInv : PciDeviceInv profile cfg ds)
    (hLocked : ds.bridged.transport.featuresLocked = true) :
    DeviceProfileAcceptedFeaturesProp profile .pci
      cfg.offeredFeatures ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap :=
  (DeviceProfile.acceptedFeaturesValid_iff profile .pci cfg.offeredFeatures
    ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap).mp (hInv.2.2.2 hLocked)

/-- **MMIO Device-Profile Feature Enforcement Theorem (§2.2, §4.2, §6)**:
    Under `MmioDeviceInv profile cfg ds` (for ANY `profile`, including non-empty
    `deviceFeatureDeps`), once `FEATURES_OK` locks features, the negotiated `driverFeatures` is
    guaranteed to satisfy `DeviceProfileAcceptedFeaturesProp` (no undefined device-specific,
    PCI-only, or dependency-violating bit can ever be negotiated). -/
@[oasis_helper] theorem T_mmioDevice_profile_features_enforced {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (ds : MmioDeviceState σ)
    (hInv : MmioDeviceInv profile cfg ds)
    (hLocked : ds.bridged.transport.featuresLocked = true) :
    DeviceProfileAcceptedFeaturesProp profile .mmio
      cfg.offeredFeatures ds.bridged.transport.driverFeatures cfg.featureDeps false :=
  (DeviceProfile.acceptedFeaturesValid_iff profile .mmio cfg.offeredFeatures
    ds.bridged.transport.driverFeatures cfg.featureDeps false).mp (hInv.2.2.2 hLocked)

/-- **PCI `FEATURES_OK` Dynamic Profile-Enforcement Theorem (§2.2, §4.1, §5, §6)**:
    Writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER` rejects with `.featuresRejected`
    and preserves state whenever `profile.offeredFeaturesValid` or
    `profile.acceptedFeaturesValid` fails (including `deviceFeatureDeps` violations or
    undefined device-specific bits on non-compliant configs). -/
@[oasis_helper] theorem T_pciDevice_features_ok_enforces_profile {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hBad : profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = false ∨
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = false) :
    let res := stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))
    res.1 = ds ∧
    res.2 = .transportStep (.featuresRejected ds.bridged.transport) none := by
  have hAndFalse :
      (profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
       profile.acceptedFeaturesValid .pci cfg.offeredFeatures
         ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) = false := by
    rcases hBad with h | h <;> simp [h]
  unfold stepPciDevice
  simp [pciCommonAccess, hSt, hAndFalse]

/-- **MMIO `FEATURES_OK` Dynamic Profile-Enforcement Theorem (§2.2, §4.2, §5, §6)**:
    On any non-placeholder MMIO device, writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER`
    rejects with `.featuresRejected` and preserves state whenever `profile.offeredFeaturesValid`
    or `profile.acceptedFeaturesValid` fails. -/
@[oasis_helper] theorem T_mmioDevice_features_ok_enforces_profile {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hBad : profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false = false ∨
            profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps false = false) :
    let res := stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))
    res.1 = ds ∧
    res.2 = .transportStep (.featuresRejected ds.bridged.transport) none := by
  have hAndFalse :
      (profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
       profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
         ds.bridged.transport.driverFeatures cfg.featureDeps false) = false := by
    rcases hBad with h | h <;> simp [h]
  have hNe : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := by
    simp [bne_iff_ne, hDev]
  have hMod : STATUS_INIT_FEATURES_OK.toNat % U32_MOD = STATUS_INIT_FEATURES_OK.toNat := by decide
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
  unfold stepMmioDevice
  simp [hNotCfg, hNe, hSt, hMod, hAndFalse]

/-- **PCI Halted-Queue Local `needsReset` Blocking Theorem (§2.1.2, §2.7, §2.8)**:
    Even if transport status is live, if the target active Split or Packed queue already has
    `st.needsReset = true`, `completeSplit` / `completePacked` return `.blockedNotOperational`
    without invoking `proto` or mutating guest `ByteMem`. -/
@[oasis_helper] theorem T_pciDevice_halted_queue_blocks_complete {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) :
    (∀ st headIdx,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.split st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) = true) →
      stepPciDevice profile proto cfg pol ds (.queue (.completeSplit qIdx headIdx)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ st bufferId,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.packed st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0)) = true) →
      stepPciDevice profile proto cfg pol ds (.queue (.completePacked qIdx bufferId)) =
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
@[oasis_helper] theorem T_mmioDevice_halted_queue_blocks_complete {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) :
    (∀ st headIdx,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.split st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) = true) →
      stepMmioDevice profile proto cfg pol ds (.queue (.completeSplit qIdx headIdx)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ st bufferId,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.packed st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0)) = true) →
      stepMmioDevice profile proto cfg pol ds (.queue (.completePacked qIdx bufferId)) =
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
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16)
    (hInv : PciDeviceInv profile cfg ds)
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
                | deferred _ _ => rfl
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
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hInv : PciDeviceInv profile cfg ds)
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
                | deferred _ _ => rfl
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
    Under `PciDeviceInv profile cfg ds`, ANY `PciDeviceAction` leaves every address outside
    `cfg.ram` completely unmodified; equivalently, every modified guest byte lies in `cfg.ram`
    (and strictly below `2^64`). -/
@[oasis_helper] theorem T_pciDevice_step_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction)
    (hInv : PciDeviceInv profile cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepPciDevice profile proto cfg pol ds act).1.mem a = ds.mem a := by
  cases act with
  | transport tAct _ =>
    unfold stepPciDevice
    rcases tAct with op | op <;> cases op
    case driver.writeDeviceConfig offset width val =>
      dsimp only
      cases proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
          ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
      | delegateTransport => simp only [Bool.false_eq_true, ↓reduceIte]
      | handled dev' newBytes? =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases newBytes? with
          | none =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
              simp only [Bool.false_eq_true, ↓reduceIte]
          | some newBytes =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hL : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length) <;>
                simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [↓reduceIte]
        · simp only [↓reduceIte]
      | rejectReadOnly =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
      | rejectNotAllowed =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
    case device.updateConfig _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    case driver.writeCommon _ _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  | queue qAct =>
    cases qAct with
    | popSplit qIdx _ _ _ _ =>
      simp only [stepPciDevice, stepPciDeviceQueue]; split
      · rfl
      · unfold stepPciDevicePopSplit; cases ds.bridged.transport.queues[qIdx]? <;> dsimp only <;> try split <;> rfl
    | completeSplit qIdx headIdx =>
      exact stepPciDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol ds qIdx headIdx hInv a hOut
    | checkSplitNotify _ _ _ => rfl
    | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
      simp only [stepPciDevice, stepPciDeviceQueue]
      split
      · rfl
      · have h1 := stepPciDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
        have hMem1 : (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1.mem a = ds.mem a := by
          unfold stepPciDevicePopSplit; cases ds.bridged.transport.queues[qIdx]? <;> dsimp only <;> try split <;> rfl
        exact serveSplit_step_prop (P := fun s => s.mem a = ds.mem a)
          (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
          (fun req => stepPciDeviceCompleteSplit proto cfg pol
            (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
          (fun s => stepPciDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
          hMem1
          (fun req _ => (stepPciDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol _ qIdx req.headIdx h1 a hOut).trans hMem1)
          (fun req _ _ _ _ => (stepPciDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol _ qIdx req.headIdx h1 a hOut).trans hMem1)
    | popPacked qIdx _ _ =>
      simp only [stepPciDevice, stepPciDeviceQueue]; split
      · rfl
      · unfold stepPciDevicePopPacked; cases ds.bridged.transport.queues[qIdx]? <;> dsimp only <;> try split <;> rfl
    | completePacked qIdx bufId =>
      exact stepPciDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol ds qIdx bufId hInv a hOut
    | checkPackedNotify _ _ _ => rfl
    | servePacked qIdx dDescs iDescs mode evOff =>
      simp only [stepPciDevice, stepPciDeviceQueue]
      split
      · rfl
      · have h1 := stepPciDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
        have hMem1 : (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs).1.mem a = ds.mem a := by
          unfold stepPciDevicePopPacked; cases ds.bridged.transport.queues[qIdx]? <;> dsimp only <;> try split <;> rfl
        exact servePacked_step_prop (P := fun s => s.mem a = ds.mem a)
          (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs)
          (fun req => stepPciDeviceCompletePacked proto cfg pol
            (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
          (fun s => stepPciDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
          hMem1
          (fun req _ => (stepPciDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol _ qIdx req.bufferId h1 a hOut).trans hMem1)
          (fun req _ _ _ _ _ => (stepPciDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol _ qIdx req.bufferId h1 a hOut).trans hMem1)

private theorem stepMmioDeviceCompleteSplit_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16)
    (hInv : MmioDeviceInv profile cfg ds)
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
                | deferred _ _ => rfl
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
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hInv : MmioDeviceInv profile cfg ds)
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
                | deferred _ _ => rfl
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
    Under `MmioDeviceInv profile cfg ds`, ANY `MmioDeviceAction` leaves every address outside
    `cfg.ram` completely unmodified. -/
@[oasis_helper] theorem T_mmioDevice_step_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction)
    (hInv : MmioDeviceInv profile cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepMmioDevice profile proto cfg pol ds act).1.mem a = ds.mem a := by
  cases act with
  | transport tAct _ =>
    unfold stepMmioDevice
    rcases tAct with op | op <;> cases op
    case device.updateConfig _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    case driver.writeReg offset width val =>
      dsimp only
      by_cases hOff : offset ≥ mmioRegisterLayout.size
      · simp only [hOff, ↓reduceIte]
        cases proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
            (offset - mmioRegisterLayout.size) width val) ds.devState with
        | delegateTransport => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
        | handled dev' newBytes? =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases newBytes? with
              | none =>
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
                  simp only [Bool.false_eq_true, ↓reduceIte]
              | some newBytes =>
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hL : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length) <;>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                · simp only [↓reduceIte]
            · simp only [↓reduceIte]
          · simp only [↓reduceIte]
        | rejectReadOnly =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
        | rejectNotAllowed =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
      · simp only [hOff, ↓reduceIte, Bool.false_eq_true]; split <;> rfl
    all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  | queue qAct =>
    cases qAct with
    | popSplit _ _ _ _ _ => simp only [stepMmioDevice, stepMmioDeviceQueue]; split <;> rfl
    | completeSplit qIdx headIdx =>
      exact stepMmioDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol ds qIdx headIdx hInv a hOut
    | checkSplitNotify _ _ _ => rfl
    | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
      simp only [stepMmioDevice, stepMmioDeviceQueue]
      split
      · rfl
      · have h1 := stepMmioDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
        exact serveSplit_step_prop (P := fun s => s.mem a = ds.mem a)
          (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
          (fun req => stepMmioDeviceCompleteSplit proto cfg pol
            (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
          (fun s => stepMmioDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
          rfl
          (fun req _ => stepMmioDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol _ qIdx req.headIdx h1 a hOut)
          (fun req _ _ _ _ => stepMmioDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol _ qIdx req.headIdx h1 a hOut)
    | popPacked _ _ _ => simp only [stepMmioDevice, stepMmioDeviceQueue]; split <;> rfl
    | completePacked qIdx bufId =>
      exact stepMmioDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol ds qIdx bufId hInv a hOut
    | checkPackedNotify _ _ _ => rfl
    | servePacked qIdx dDescs iDescs mode evOff =>
      simp only [stepMmioDevice, stepMmioDeviceQueue]
      split
      · rfl
      · have h1 := stepMmioDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
        exact servePacked_step_prop (P := fun s => s.mem a = ds.mem a)
          (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs)
          (fun req => stepMmioDeviceCompletePacked proto cfg pol
            (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
          (fun s => stepMmioDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
          rfl
          (fun req _ => stepMmioDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol _ qIdx req.bufferId h1 a hOut)
          (fun req _ _ _ _ _ => stepMmioDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol _ qIdx req.bufferId h1 a hOut)

/-- **PCI `FEATURES_OK` `.featuresLocked` Lifecycle Hook Soundness (§2.2, §3.1.1, §5)**:
    Writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER`:
    1. When both profile and transport accept features, locks `featuresLocked = true`, invokes
       `proto.onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState`, and preserves `mem`.
    2. When either profile or transport rejects features, leaves `devState`, `featuresLocked`,
       and `mem` unmodified (never invoking `.featuresLocked`). -/
@[oasis_helper] theorem T_pciDevice_features_ok_onFeaturesLocked {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER) :
    (profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true →
     profile.acceptedFeaturesValid .pci cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true →
     deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true →
     driverAcceptedFeaturesValid .pci cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true →
     let res := stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))
     res.1.bridged.transport.featuresLocked = true ∧
     res.1.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
     res.1.devState = proto.onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState ∧
     res.1.mem = ds.mem) ∧
    (∀ tOut kOut,
      (stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))).2 =
        .transportStep tOut kOut →
      (∀ t', tOut ≠ .ok t') →
      (stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))).1.devState = ds.devState ∧
      (stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))).1.mem = ds.mem) := by
  constructor
  · intro hPO hPA hTO hTA
    have hVal : validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true
        (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) =
        .advanced STATUS_INIT_FEATURES_OK := by
      cases (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) <;>
        decide
    have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
    have hDok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK = false := by decide
    have hStep : stepPci cfg ds.bridged.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) =
        .ok { ds.bridged.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := ds.bridged.transport.activated
          suspendTransition := .none } := by
      unfold stepPci stepPciWriteCommon
      simp only [pciCommonRegisterABI, hSt, hTO, hTA, Bool.and_self]
      rw [hVal]
      simp [hFok, hDok]
    have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
    have hNeQ : ((pciCommonOffset .deviceStatus, pciAccessWidth .deviceStatus) ==
        (pciCommonOffset .queueEnable, pciAccessWidth .queueEnable)) = false := by decide
    unfold stepPciDevice stepPciBridged
    dsimp only
    rw [hStep]
    simp only [pciCommonAccess, hSt, hPO, hPA, hNe0, hNeQ, beq_self_eq_true, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    split
    · split <;> exact ⟨rfl, rfl, rfl, trivial⟩
    · exact ⟨rfl, rfl, rfl, trivial⟩
  · intro tOut kOut hRes hNotOk
    unfold stepPciDevice at hRes ⊢
    dsimp only at hRes ⊢
    simp only [pciCommonAccess, hSt, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
    by_cases hOk :
        (profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
         profile.acceptedFeaturesValid .pci cfg.offeredFeatures
           ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) = true
    · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rcases hBr : stepPciBridged cfg pol ds.bridged (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) with
        ⟨bs', tOut', kOut'⟩
      dsimp only at hRes ⊢
      cases tOut' with
      | ok t' =>
        simp only [hBr] at hRes
        repeat (first | (split at hRes) | (injection hRes with hEq _; exact False.elim (hNotOk _ hEq.symm)))
      | readOk _ _ | featuresRejected _ | rejected _ _ => exact ⟨rfl, trivial⟩
    · simp only [Bool.eq_false_iff.mpr hOk, Bool.not_false, ↓reduceIte]
      exact ⟨trivial, trivial⟩

/-- **MMIO `FEATURES_OK` `.featuresLocked` Lifecycle Hook Soundness (§2.2, §3.1.1, §4.2, §5)**:
    Symmetric MMIO proof that `.featuresLocked` runs iff `FEATURES_OK` succeeds. -/
@[oasis_helper] theorem T_mmioDevice_features_ok_onFeaturesLocked {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER) :
    (profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false = true →
     profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps false = true →
     deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps = true →
     driverAcceptedFeaturesValid .mmio cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps = true →
     let res := stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))
     res.1.bridged.transport.featuresLocked = true ∧
     res.1.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
     res.1.devState = proto.onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState ∧
     res.1.mem = ds.mem) ∧
    (∀ tOut kOut,
      (stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))).2 =
        .transportStep tOut kOut →
      (∀ t', tOut ≠ .ok t') →
      (stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))).1.devState = ds.devState ∧
      (stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))).1.mem = ds.mem) := by
  have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hPhNe : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDev
  have hMod : STATUS_INIT_FEATURES_OK.toNat % U32_MOD = STATUS_INIT_FEATURES_OK.toNat := by decide
  constructor
  · intro hPO hPA hTO hTA
    have hVal : validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true
        (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) =
        .advanced STATUS_INIT_FEATURES_OK := by
      cases (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) <;>
        decide
    have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
    have hDok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK = false := by decide
    have hStep : stepMmio cfg ds.bridged.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) =
        .ok { ds.bridged.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := ds.bridged.transport.activated
          suspendTransition := .none } := by
      unfold stepMmio stepMmioWrite
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI,
        show (BitVec.ofNat 32 STATUS_INIT_FEATURES_OK.toNat).toNat = STATUS_INIT_FEATURES_OK.toNat by decide,
        hSt, hTO, hTA, Bool.and_self]
      rw [hVal]
      simp [hFok, hDok]
    have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
    have hNotQ : isMmioQueueConfigOffset 112 = false := by decide
    have hBrEq : stepMmioBridged cfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) none =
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
      simp [hNotQ, mmioRegisterABI, hMod, hNe0]
    have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
    unfold stepMmioDevice
    dsimp only
    rw [hBrEq]
    simp only [hNotCfg, hPhNe, hSt, hMod, hPO, hPA, hNe0, beq_self_eq_true,
      Bool.and_self, Bool.and_true, Bool.not_true, Bool.false_eq_true,
      Bool.and_false, ↓reduceIte]
    split
    · split <;> exact ⟨rfl, rfl, trivial, trivial⟩
    · exact ⟨rfl, rfl, trivial, trivial⟩
  · intro tOut kOut hRes hNotOk
    have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
    unfold stepMmioDevice at hRes ⊢
    dsimp only at hRes ⊢
    simp only [hNotCfg, hPhNe, hSt, hMod, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
    by_cases hOk :
        (profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
         profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
           ds.bridged.transport.driverFeatures cfg.featureDeps false) = true
    · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rcases hBr : stepMmioBridged cfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) with
        ⟨bs', tOut', kOut'⟩
      dsimp only at hRes ⊢
      cases tOut' with
      | ok t' =>
        simp only [hBr] at hRes
        repeat (first | (split at hRes) | (injection hRes with hEq _; exact False.elim (hNotOk _ hEq.symm)))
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
@[oasis_helper] theorem T_pciDevice_suspending_drain_sound {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = true) :
    (∀ qIdx aIdx aHead dDescs iDescs,
      stepPciDevice profile proto cfg pol ds (.queue (.popSplit qIdx aIdx aHead dDescs iDescs)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx aIdx aHead dDescs iDescs aFlags uEv,
      stepPciDevice profile proto cfg pol ds (.queue (.serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx dDescs iDescs,
      stepPciDevice profile proto cfg pol ds (.queue (.popPacked qIdx dDescs iDescs)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx dDescs iDescs mode evOff,
      stepPciDevice profile proto cfg pol ds (.queue (.servePacked qIdx dDescs iDescs mode evOff)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx nextAct,
      let (b', cfgIrq) := latchPciDeviceFault cfg ds.bridged qIdx
      let ds' : PciDeviceState σ := { ds with bridged := b' }
      statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      isDeviceSuspendingDrain ds'.bridged.transport.status ds'.bridged.transport.suspendTransition = false ∧
      cfgIrq = pciConfigIrqWillDeliver cfg ds.bridged.transport ∧
      (stepPciDevice profile proto cfg pol ds' (.queue nextAct)).2 = .queueStep .blockedNotOperational) := by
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
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      isPciQueueReadyForPop_of_not_live ds qIdx false hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hNotLive, hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
        classifyPopBridgeOutcome]
  · intro qIdx aIdx aHead dDescs iDescs aFlags uEv
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      isPciQueueReadyForPop_of_not_live ds qIdx false hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hNotLive, hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
        classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      isPciQueueReadyForPop_of_not_live ds qIdx true hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hNotLive, hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
        classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs mode evOff
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      isPciQueueReadyForPop_of_not_live ds qIdx true hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hNotLive, hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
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
      rw [bv8_or_64_and_64]; decide
    have hNotLive' : isDeviceLive (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
      unfold isDeviceLive; simp [hNrSet]
    have hNoDrain' : isDeviceSuspendingDrain (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
        (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
      unfold isDeviceSuspendingDrain; simp [hNrSet]
    have hIrq : (latchPciDeviceFault cfg ds.bridged qIdx).2 = pciConfigIrqWillDeliver cfg ds.bridged.transport := by
      unfold latchPciDeviceFault; simp [hParts.1, hParts.2.2]
    have hBlk := T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged profile proto cfg pol
      { ds with bridged := (latchPciDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
    exact ⟨hNrSet, hNoDrain', hIrq, hBlk.2.2.2⟩

/-- **MMIO `STATUS_SUSPENDING` Drain Soundness (§3.4.2, §4.2, §5)**:
    Symmetric MMIO proof that during `isDeviceSuspendingDrain = true`, new-buffer pops/serves are
    blocked while protocol faults still latch `DEVICE_NEEDS_RESET` + `MMIO_INT_CONFIG_CHANGE`
    and halt all subsequent queue operations. -/
@[oasis_helper] theorem T_mmioDevice_suspending_drain_sound {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = true) :
    (∀ qIdx aIdx aHead dDescs iDescs,
      stepMmioDevice profile proto cfg pol ds (.queue (.popSplit qIdx aIdx aHead dDescs iDescs)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx aIdx aHead dDescs iDescs aFlags uEv,
      stepMmioDevice profile proto cfg pol ds (.queue (.serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx dDescs iDescs,
      stepMmioDevice profile proto cfg pol ds (.queue (.popPacked qIdx dDescs iDescs)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx dDescs iDescs mode evOff,
      stepMmioDevice profile proto cfg pol ds (.queue (.servePacked qIdx dDescs iDescs mode evOff)) =
        (ds, .queueStep .blockedNotOperational)) ∧
    (∀ qIdx nextAct,
      let (b', cfgIrq) := latchMmioDeviceFault cfg ds.bridged qIdx
      let ds' : MmioDeviceState σ := { ds with bridged := b' }
      statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      isDeviceSuspendingDrain ds'.bridged.transport.status ds'.bridged.transport.suspendTransition = false ∧
      cfgIrq = true ∧
      (stepMmioDevice profile proto cfg pol ds' (.queue nextAct)).2 = .queueStep .blockedNotOperational) := by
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
      isMmioQueueReadyForPop_of_not_live ds qIdx false hNotLive,
      hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx aIdx aHead dDescs iDescs aFlags uEv
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      isMmioQueueReadyForPop_of_not_live ds qIdx false hNotLive,
      hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      isMmioQueueReadyForPop_of_not_live ds qIdx true hNotLive,
      hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs mode evOff
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      isMmioQueueReadyForPop_of_not_live ds qIdx true hNotLive,
      hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx nextAct
    have hNrSet : statusHasBit (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
      unfold latchMmioDeviceFault
      simp only [hParts.2.2, Bool.not_false, ↓reduceIte, stepMmio, MmioStepOutcome.state]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [bv8_or_64_and_64]; decide
    have hNotLive' : isDeviceLive (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
      unfold isDeviceLive; simp [hNrSet]
    have hNoDrain' : isDeviceSuspendingDrain (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
        (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
      unfold isDeviceSuspendingDrain; simp [hNrSet]
    have hIrq : (latchMmioDeviceFault cfg ds.bridged qIdx).2 = true := by
      unfold latchMmioDeviceFault; simp [hParts.1, hParts.2.2]
    have hBlk := T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged profile proto cfg pol
      { ds with bridged := (latchMmioDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
    exact ⟨hNrSet, hNoDrain', hIrq, hBlk.2.2.2⟩

/-! ## 6. Universal `DeviceCertified` PCI & MMIO Theorems (§2.2, §2.4, §2.5, §3.1.1, §3.4, §4.1, §4.2, §5) -/

/-- Full certified PCI runtime invariant combining static config validity, transport-bridged
    invariant (`PciDeviceInv`), declarative device invariant (`C.Inv`), profile-constrained
    protocol reachability (`ProtocolReachable`), and post-`FEATURES_OK` `C.FeaturesLockedInv`. -/
@[expose] def DevicePciInv {Cfg St : Type} {d : DeviceSpec Cfg St}
    (C : DeviceContract d) (cfg : Cfg) (pciCfg : PciDeviceConfig)
    (ds : PciDeviceState St) : Prop :=
  d.pciConfigValid cfg pciCfg = true ∧
  PciDeviceInv d.profile pciCfg ds ∧
  C.Inv cfg ds.devState ∧
  ProtocolReachable d C cfg ds.devState ∧
  (ds.bridged.transport.featuresLocked = true →
    C.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures ds.devState)

/-- Full certified MMIO runtime invariant combining static config validity, transport-bridged
    invariant (`MmioDeviceInv`), declarative device invariant (`C.Inv`), profile-constrained
    protocol reachability (`ProtocolReachable`), and post-`FEATURES_OK` `C.FeaturesLockedInv`. -/
@[expose] def DeviceMmioInv {Cfg St : Type} {d : DeviceSpec Cfg St}
    (C : DeviceContract d) (cfg : Cfg) (mmioCfg : MmioDeviceConfig)
    (ds : MmioDeviceState St) : Prop :=
  d.mmioConfigValid cfg mmioCfg = true ∧
  MmioDeviceInv d.profile mmioCfg ds ∧
  C.Inv cfg ds.devState ∧
  ProtocolReachable d C cfg ds.devState ∧
  (ds.bridged.transport.featuresLocked = true →
    C.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures ds.devState)

private theorem deviceSpec_pciConfigValid_parts {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig}
    (hValid : d.pciConfigValid cfg pciCfg = true) :
    d.profile.pciConfigValid pciCfg = true ∧
    C.ConfigValid cfg ∧
    C.TransportConfigCompat cfg pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize := by
  unfold DeviceSpec.pciConfigValid at hValid
  simp only [Bool.and_eq_true] at hValid
  exact ⟨hValid.1.2, (hCert.configValid_iff cfg).mp hValid.1.1,
    (hCert.transportConfigCompat_iff cfg _ _ _).mp hValid.2⟩

private theorem deviceSpec_mmioConfigValid_parts {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig}
    (hValid : d.mmioConfigValid cfg mmioCfg = true) :
    d.profile.mmioConfigValid mmioCfg = true ∧
    C.ConfigValid cfg ∧
    C.TransportConfigCompat cfg mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize := by
  unfold DeviceSpec.mmioConfigValid at hValid
  simp only [Bool.and_eq_true] at hValid
  exact ⟨hValid.1.2, (hCert.configValid_iff cfg).mp hValid.1.1,
    (hCert.transportConfigCompat_iff cfg _ _ _).mp hValid.2⟩

@[oasis_helper] theorem initPciDeviceState_certified_inv {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hValid : d.pciConfigValid cfg pciCfg = true) :
    DevicePciInv C cfg pciCfg (initPciDeviceState (d.protocol cfg) pciCfg mem) := by
  rcases deviceSpec_pciConfigValid_parts hCert hValid with ⟨hProf, hCfg, _⟩
  refine ⟨hValid, initPciDeviceState_inv d.profile (d.protocol cfg) pciCfg mem hProf,
    hCert.init_inv cfg hCfg, ProtocolReachable.init, ?_⟩
  intro hLocked
  unfold initPciDeviceState at hLocked
  dsimp only at hLocked
  split at hLocked <;> simp [initPciBridgedState, initPciState] at hLocked

@[oasis_helper] theorem initMmioDeviceState_certified_inv {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hValid : d.mmioConfigValid cfg mmioCfg = true) :
    DeviceMmioInv C cfg mmioCfg (initMmioDeviceState (d.protocol cfg) mmioCfg mem) := by
  rcases deviceSpec_mmioConfigValid_parts hCert hValid with ⟨hProf, hCfg, _⟩
  refine ⟨hValid, initMmioDeviceState_inv d.profile (d.protocol cfg) mmioCfg mem hProf,
    hCert.init_inv cfg hCfg, ProtocolReachable.init, ?_⟩
  intro hLocked
  unfold initMmioDeviceState at hLocked
  dsimp only at hLocked
  split at hLocked <;> simp [initMmioBridgedState, initMmioState] at hLocked

private theorem stepPciDeviceCompleteSplit_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : DevicePciInv C cfg pciCfg ds)
    (qIdx : Nat) (headIdx : BitVec 16) :
    DevicePciInv C cfg pciCfg (stepPciDeviceCompleteSplit (d.protocol cfg) pciCfg pol ds qIdx headIdx).1 := by
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hValid).2.1
  have hDevInv' := stepPciDeviceCompleteSplit_preserves_inv d.profile (d.protocol cfg) pciCfg pol hDevInv qIdx headIdx
  have hKeep : DevicePciInv C cfg pciCfg ds := ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hSameDev : ∀ b',
      PciDeviceInv d.profile pciCfg { ds with bridged := b' } →
      b'.transport.featuresLocked = ds.bridged.transport.featuresLocked →
      b'.transport.driverFeatures = ds.bridged.transport.driverFeatures →
      DevicePciInv C cfg pciCfg { ds with bridged := b' } := by
    intro b' hDI hFL hDF
    exact ⟨hValid, hDI, hCInv, hReach, fun hL => by rw [hDF]; exact hFLInv (by simpa [hFL] using hL)⟩
  unfold stepPciDeviceCompleteSplit at hDevInv' ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDevInv' ⊢
    split <;> exact hKeep
  | some q =>
    simp only [hQ] at hDevInv' ⊢
    split
    · split <;> exact hKeep
    · rename_i hCan
      simp only [hCan] at hDevInv'
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hKeep
      | some aq =>
        simp only [hAq] at hDevInv' ⊢
        cases aq with
        | packed _ => exact hKeep
        | split st =>
          dsimp only at hDevInv' ⊢
          split
          · exact hKeep
          · rename_i hNr
            simp only [hNr] at hDevInv'
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hDevInv' ⊢
              have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
              cases hOut : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ =>
                simp only [hOut] at hDevInv' ⊢
                cases sp <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
              | _ =>
                simp only [hOut] at hDevInv' ⊢
                exact hSameDev _ hDevInv' hEq.1 hEq.2
            | some req =>
              simp only [hReq] at hDevInv' ⊢
              split
              · rename_i hOrd
                simp only [hOrd, ↓reduceIte] at hDevInv'
                have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
                cases hOut : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ =>
                  simp only [hOut] at hDevInv' ⊢
                  cases sp <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
                | _ =>
                  simp only [hOut] at hDevInv' ⊢
                  exact hSameDev _ hDevInv' hEq.1 hEq.2
              · rename_i hOrd
                simp only [hOrd] at hDevInv'
                let r : ChainRequest := ⟨ds.mem, qIdx, req.readable, req.writable⟩
                have hAllowed := hCert.refines cfg ds.devState r hCfg hCInv
                have hPres := hCert.preserves cfg ds.devState r _ hCfg hCInv hAllowed
                have hReachStep := ProtocolReachable.step hReach r
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => exact hKeep
                | faulted devState' mem' reason =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := latchPciDeviceFault_features_unchanged pciCfg ds.bridged qIdx
                  have hOut : r.run (d.protocol cfg) ds.devState = .faulted devState' mem' reason := hEx
                  rw [hOut] at hPres hReachStep
                  exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                    fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                | completed devState' mem' usedLen =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))
                  have hOut : r.run (d.protocol cfg) ds.devState = .completed devState' mem' usedLen := hEx
                  rw [hOut] at hPres hReachStep
                  cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))).2 with
                  | splitStep sp _ _ _ =>
                    simp only [hOp] at hDevInv' ⊢
                    cases sp with
                    | completed _ _ =>
                      exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                        fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                    | _ => exact hSameDev _ hDevInv' hEq.1 hEq.2
                  | _ =>
                    simp only [hOp] at hDevInv' ⊢
                    exact hSameDev _ hDevInv' hEq.1 hEq.2

private theorem stepPciDeviceCompletePacked_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : DevicePciInv C cfg pciCfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    DevicePciInv C cfg pciCfg (stepPciDeviceCompletePacked (d.protocol cfg) pciCfg pol ds qIdx bufferId).1 := by
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hValid).2.1
  have hDevInv' := stepPciDeviceCompletePacked_preserves_inv d.profile (d.protocol cfg) pciCfg pol hDevInv qIdx bufferId
  have hKeep : DevicePciInv C cfg pciCfg ds := ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hSameDev : ∀ b',
      PciDeviceInv d.profile pciCfg { ds with bridged := b' } →
      b'.transport.featuresLocked = ds.bridged.transport.featuresLocked →
      b'.transport.driverFeatures = ds.bridged.transport.driverFeatures →
      DevicePciInv C cfg pciCfg { ds with bridged := b' } := by
    intro b' hDI hFL hDF
    exact ⟨hValid, hDI, hCInv, hReach, fun hL => by rw [hDF]; exact hFLInv (by simpa [hFL] using hL)⟩
  unfold stepPciDeviceCompletePacked at hDevInv' ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDevInv' ⊢
    split <;> exact hKeep
  | some q =>
    simp only [hQ] at hDevInv' ⊢
    split
    · split <;> exact hKeep
    · rename_i hCan
      simp only [hCan] at hDevInv'
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hKeep
      | some aq =>
        simp only [hAq] at hDevInv' ⊢
        cases aq with
        | split _ => exact hKeep
        | packed st =>
          dsimp only at hDevInv' ⊢
          split
          · exact hKeep
          · rename_i hNr
            simp only [hNr] at hDevInv'
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hDevInv' ⊢
              have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
              cases hOut : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ =>
                simp only [hOut] at hDevInv' ⊢
                cases pk <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
              | _ =>
                simp only [hOut] at hDevInv' ⊢
                exact hSameDev _ hDevInv' hEq.1 hEq.2
            | some req =>
              simp only [hReq] at hDevInv' ⊢
              split
              · rename_i hOrd
                simp only [hOrd, ↓reduceIte] at hDevInv'
                have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
                cases hOut : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ =>
                  simp only [hOut] at hDevInv' ⊢
                  cases pk <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
                | _ =>
                  simp only [hOut] at hDevInv' ⊢
                  exact hSameDev _ hDevInv' hEq.1 hEq.2
              · rename_i hOrd
                simp only [hOrd] at hDevInv'
                let r : ChainRequest := ⟨ds.mem, qIdx, req.readable, req.writable⟩
                have hAllowed := hCert.refines cfg ds.devState r hCfg hCInv
                have hPres := hCert.preserves cfg ds.devState r _ hCfg hCInv hAllowed
                have hReachStep := ProtocolReachable.step hReach r
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => exact hKeep
                | faulted devState' mem' reason =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := latchPciDeviceFault_features_unchanged pciCfg ds.bridged qIdx
                  have hOut : r.run (d.protocol cfg) ds.devState = .faulted devState' mem' reason := hEx
                  rw [hOut] at hPres hReachStep
                  exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                    fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                | completed devState' mem' usedLen =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))
                  have hOut : r.run (d.protocol cfg) ds.devState = .completed devState' mem' usedLen := hEx
                  rw [hOut] at hPres hReachStep
                  cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))).2 with
                  | packedStep pk _ _ _ =>
                    simp only [hOp] at hDevInv' ⊢
                    cases pk with
                    | completed _ _ _ =>
                      exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                        fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                    | _ => exact hSameDev _ hDevInv' hEq.1 hEq.2
                  | _ =>
                    simp only [hOp] at hDevInv' ⊢
                    exact hSameDev _ hDevInv' hEq.1 hEq.2

private theorem stepPciDeviceQueue_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : DevicePciInv C cfg pciCfg ds)
    (qAct : DeviceQueueAction) :
    DevicePciInv C cfg pciCfg (stepPciDeviceQueue (d.protocol cfg) pciCfg pol ds qAct).1 := by
  have hPopS : ∀ {s : PciDeviceState St}, DevicePciInv C cfg pciCfg s →
      ∀ qIdx aIdx aHead dD iD,
      DevicePciInv C cfg pciCfg (stepPciDevicePopSplit pciCfg pol s qIdx aIdx aHead dD iD).1 := by
    intro s hs qIdx aIdx aHead dD iD
    unfold stepPciDevicePopSplit
    cases hQs : s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hs
    | some _ =>
      have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))
      have hDI := stepPciDevicePopSplit_preserves_inv d.profile pciCfg pol hs.2.1 qIdx aIdx aHead dD iD
      have hDI' : PciDeviceInv d.profile pciCfg
          { s with bridged := (stepPciBridgedQueueOp pciCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))).1 } := by
        simpa [stepPciDevicePopSplit, hQs] using hDI
      exact ⟨hs.1, hDI', hs.2.2.1, hs.2.2.2.1, fun hL => by
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hNotS : ∀ {s : PciDeviceState St}, DevicePciInv C cfg pciCfg s →
      ∀ qIdx aF uE,
      DevicePciInv C cfg pciCfg (stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aF uE).1 := by
    intro s hs qIdx aF uE
    have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.checkUsedNotify aF uE))
    exact ⟨hs.1, stepPciDeviceCheckSplitNotify_preserves_inv d.profile pciCfg pol hs.2.1 qIdx aF uE,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepPciDeviceCheckSplitNotify] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hPopP : ∀ {s : PciDeviceState St}, DevicePciInv C cfg pciCfg s →
      ∀ qIdx dD iD,
      DevicePciInv C cfg pciCfg (stepPciDevicePopPacked pciCfg pol s qIdx dD iD).1 := by
    intro s hs qIdx dD iD
    unfold stepPciDevicePopPacked
    cases hQs : s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hs
    | some _ =>
      have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.popAvail dD iD))
      have hDI := stepPciDevicePopPacked_preserves_inv d.profile pciCfg pol hs.2.1 qIdx dD iD
      have hDI' : PciDeviceInv d.profile pciCfg
          { s with bridged := (stepPciBridgedQueueOp pciCfg pol s.bridged qIdx (.packed (.popAvail dD iD))).1 } := by
        simpa [stepPciDevicePopPacked, hQs] using hDI
      exact ⟨hs.1, hDI', hs.2.2.1, hs.2.2.2.1, fun hL => by
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hNotP : ∀ {s : PciDeviceState St}, DevicePciInv C cfg pciCfg s →
      ∀ qIdx m eO,
      DevicePciInv C cfg pciCfg (stepPciDeviceCheckPackedNotify pciCfg pol s qIdx m eO).1 := by
    intro s hs qIdx m eO
    have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.checkUsedNotify m eO))
    exact ⟨hs.1, stepPciDeviceCheckPackedNotify_preserves_inv d.profile pciCfg pol hs.2.1 qIdx m eO,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepPciDeviceCheckPackedNotify] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  cases qAct with
  | popSplit qIdx aIdx aHead dD iD =>
    simp only [stepPciDeviceQueue]; split
    · exact hInv
    · exact hPopS hInv qIdx aIdx aHead dD iD
  | completeSplit qIdx headIdx =>
    exact stepPciDeviceCompleteSplit_preserves_certified_inv hCert pol hInv qIdx headIdx
  | checkSplitNotify qIdx aF uE =>
    exact hNotS hInv qIdx aF uE
  | serveSplit qIdx aIdx aHead dD iD aF uE =>
    simp only [stepPciDeviceQueue]; split
    · exact hInv
    · have h1 := hPopS hInv qIdx aIdx aHead dD iD
      exact serveSplit_step_prop
        (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD)
        (fun req => stepPciDeviceCompleteSplit (d.protocol cfg) pciCfg pol
          (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).1 qIdx req.headIdx)
        (fun s => stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aF uE)
        h1
        (fun req _ => stepPciDeviceCompleteSplit_preserves_certified_inv hCert pol h1 qIdx req.headIdx)
        (fun req _ _ _ _ => hNotS (stepPciDeviceCompleteSplit_preserves_certified_inv hCert pol h1 qIdx req.headIdx) qIdx aF uE)
  | popPacked qIdx dD iD =>
    simp only [stepPciDeviceQueue]; split
    · exact hInv
    · exact hPopP hInv qIdx dD iD
  | completePacked qIdx bufferId =>
    exact stepPciDeviceCompletePacked_preserves_certified_inv hCert pol hInv qIdx bufferId
  | checkPackedNotify qIdx m eO =>
    exact hNotP hInv qIdx m eO
  | servePacked qIdx dD iD m eO =>
    simp only [stepPciDeviceQueue]; split
    · exact hInv
    · have h1 := hPopP hInv qIdx dD iD
      exact servePacked_step_prop
        (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD)
        (fun req => stepPciDeviceCompletePacked (d.protocol cfg) pciCfg pol
          (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).1 qIdx req.bufferId)
        (fun s => stepPciDeviceCheckPackedNotify pciCfg pol s qIdx m eO)
        h1
        (fun req _ => stepPciDeviceCompletePacked_preserves_certified_inv hCert pol h1 qIdx req.bufferId)
        (fun req _ _ _ _ _ => hNotP (stepPciDeviceCompletePacked_preserves_certified_inv hCert pol h1 qIdx req.bufferId) qIdx m eO)

private theorem stepPciBridged_featuresOk_non_ok_unchanged
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (memAvailIdx : Option (BitVec 16))
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    (hNotOk : ∀ t', (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).2.1 ≠ .ok t') :
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.featuresLocked =
      bs.transport.featuresLocked ∧
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.driverFeatures =
      bs.transport.driverFeatures := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  unfold stepPciBridged stepPci stepPciWriteCommon at hNotOk ⊢
  simp only [pciCommonRegisterABI, hSt] at hNotOk ⊢
  cases hB : (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap) with
  | false =>
    simp [hRej]
  | true =>
    simp only [hB, hAdv, hNe0, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at hNotOk
    exact False.elim (hNotOk _ rfl)

private theorem stepPciBridged_featuresOk_ok_df
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (memAvailIdx : Option (BitVec 16))
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    {t' : PciState}
    (hOk : (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).2.1 = .ok t') :
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.driverFeatures =
      bs.transport.driverFeatures := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  unfold stepPciBridged stepPci stepPciWriteCommon at hOk ⊢
  simp only [pciCommonAccess, pciCommonRegisterABI, hSt] at hOk ⊢
  cases hB : (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap) with
  | false => simp [hB, hRej] at hOk
  | true => simp [hAdv, hNe0]

@[oasis_helper] theorem stepPciDevice_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : DevicePciInv C cfg pciCfg ds)
    (act : PciDeviceAction) :
    DevicePciInv C cfg pciCfg (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds act).1 := by
  have hDevInv' := stepPciDevice_preserves_inv d.profile (d.protocol cfg) pciCfg pol hInv.2.1 act
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hValid).2.1
  have hTInv := hDevInv.2.1.1
  cases act with
  | queue qAct =>
    exact stepPciDeviceQueue_preserves_certified_inv hCert pol ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩ qAct
  | transport tAct memAvailIdx =>
    refine ⟨hValid, hDevInv', ?_, ?_, ?_⟩
    all_goals
      unfold stepPciDevice
      rcases tAct with op | op <;> cases op
      case driver.writeDeviceConfig offset width val =>
        dsimp only
        cases hCW : (d.protocol cfg).onEvent (.configWrite pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
        | delegateTransport =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (stepPciBridged pciCfg pol ds.bridged (.driver (.writeDeviceConfig offset width val)) memAvailIdx).2.1 <;>
          first
          | exact hCInv
          | exact hReach
          | exact stepPciBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              pciCfg pol ds.bridged (.driver (.writeDeviceConfig offset width val)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
        | handled dev' newBytes? =>
          dsimp only
          cases hG : (!d.profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) with
          | true =>
            simp only [↓reduceIte]
            first | exact hCInv | exact hReach | exact hFLInv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hHas : d.profile.hasConfigSpace = true := by
              cases hH : d.profile.hasConfigSpace <;> simp [hH] at hG ⊢
            have hAcc : ds.bridged.transport.configSpace.accessValid offset width = true := by
              cases hA : ds.bridged.transport.configSpace.accessValid offset width <;> simp [hA] at hG ⊢
            cases newBytes? with
            | none =>
              cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND with
              | true =>
                simp only [↓reduceIte]
                first | exact hCInv | exact hReach | exact hFLInv
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hSound := hCert.onConfigWrite_sound cfg _ _ _ _ _ _ _ _ _ _ hCfg hCInv hHas hAcc hS hCW
                first
                | exact hSound.1
                | exact ProtocolReachable.configWrite hReach hHas hAcc hS hCW
                | (intro hL; exact hSound.2.1 (hFLInv hL))
            | some newBytes =>
              cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND with
              | true =>
                simp only [↓reduceIte]
                first | exact hCInv | exact hReach | exact hFLInv
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hLen : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length) with
                | true =>
                  simp only [↓reduceIte]
                  first | exact hCInv | exact hReach | exact hFLInv
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hSound := hCert.onConfigWrite_sound cfg _ _ _ _ _ _ _ _ _ _ hCfg hCInv hHas hAcc hS hCW
                  first
                  | exact hSound.1
                  | exact ProtocolReachable.configWrite hReach hHas hAcc hS hCW
                  | (intro hL; exact hSound.2.1 (hFLInv hL))
        | rejectReadOnly =>
          dsimp only
          cases (!d.profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;>
            first | exact hCInv | exact hReach | exact hFLInv
        | rejectNotAllowed =>
          dsimp only
          cases (!d.profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;>
            first | exact hCInv | exact hReach | exact hFLInv
      case device.updateConfig offset newBytes =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · first | exact hCInv | exact hReach | exact hFLInv
        · cases (stepPciBridged pciCfg pol ds.bridged (.device (.updateConfig offset newBytes)) memAvailIdx).2.1 <;>
          first
          | exact hCInv
          | exact hReach
          | exact stepPciBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              pciCfg pol ds.bridged (.device (.updateConfig offset newBytes)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
      case device.completeQueueReset qIdx =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hQR := hCert.queueReset_preserves cfg qIdx ds.devState hCfg hCInv
        cases hTOut : (stepPciBridged pciCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx).2.1
        all_goals
          first
          | exact hQR.1
          | exact hCInv
          | exact ProtocolReachable.queueReset hReach qIdx
          | exact hReach
          | exact stepPciBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ((d.protocol cfg).onEvent (.queueReset qIdx) ds.devState))
              pciCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx hTInv
              (fun hL => hQR.2 _ (hFLInv hL)) (fun _ _ _ h => by cases h)
          | exact stepPciBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              pciCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
      case driver.writeCommon offset width val =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · first | exact hCInv | exact hReach | exact hFLInv
        · rename_i hNotBlocked
          dsimp only
          cases hTOut : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).2.1 with
          | ok tOutState =>
            dsimp only
            by_cases hRst : ((offset, width) == pciCommonAccess .deviceStatus && val == 0) = true
            · simp only [hRst, ↓reduceIte]
              have hResetEq : offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧ val = 0 := by
                simp only [Bool.and_eq_true, beq_iff_eq, pciCommonAccess, Prod.mk.injEq] at hRst; exact ⟨hRst.1.1, hRst.1.2, hRst.2⟩
              rcases hResetEq with ⟨rfl, rfl, rfl⟩
              have hStepRst := (T_pci_reset_complete pciCfg ds.bridged.transport).1
              have hBrRst : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommonField .deviceStatus 0)) memAvailIdx).1.transport.featuresLocked = false := by
                simp [pciCommonAccess, stepPciBridged, hStepRst, resetPciState, initPciState]
              first
              | exact (hCert.reset_sound cfg ds.devState hCfg hCInv).1
              | exact ProtocolReachable.reset hReach
              | (intro hL; split at hL <;> simp [hBrRst] at hL)
            · simp only [Bool.eq_false_iff.mpr hRst, Bool.false_eq_true, ↓reduceIte]
              by_cases hFok : ((offset, width) == pciCommonAccess .deviceStatus &&
                  ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                  val == STATUS_INIT_FEATURES_OK.toNat) = true
              · simp only [hFok, ↓reduceIte]
                have hFokEq : offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧
                    ds.bridged.transport.status = STATUS_INIT_DRIVER ∧ val = STATUS_INIT_FEATURES_OK.toNat := by
                  simp only [Bool.and_eq_true, beq_iff_eq, pciCommonAccess, Prod.mk.injEq] at hFok
                  exact ⟨hFok.1.1.1, hFok.1.1.2, hFok.1.2, hFok.2⟩
                rcases hFokEq with ⟨rfl, rfl, hStDrv, rfl⟩
                have hAccValid : d.profile.acceptedFeaturesValid .pci pciCfg.offeredFeatures
                    ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true := by
                  simp only [pciCommonAccess, hStDrv, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hNotBlocked
                  cases hP : (d.profile.offeredFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap &&
                      d.profile.acceptedFeaturesValid .pci pciCfg.offeredFeatures
                        ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap) with
                  | false => exact False.elim (hNotBlocked hP)
                  | true =>
                    exact ((Bool.and_eq_true _ _).mp hP).2
                have hDfEq := stepPciBridged_featuresOk_ok_df pciCfg pol ds.bridged memAvailIdx hStDrv hTOut
                have hLockValid : d.profile.lockFeaturesValid .pci
                    (stepPciBridged pciCfg pol ds.bridged
                      (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.driverFeatures = true := by
                  rw [hDfEq]
                  exact DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid hAccValid
                have hLockSound := hCert.lock_sound cfg .pci _ ds.devState hCfg hCInv hLockValid
                first
                | exact hLockSound.1
                | exact ProtocolReachable.lock hReach .pci _ hLockValid
                | (intro _
                   split
                   · split <;> exact hLockSound.2
                   · exact hLockSound.2)
              · simp only [Bool.eq_false_iff.mpr hFok, Bool.false_eq_true, ↓reduceIte]
                have hNoMask : ((offset, width) == pciCommonAccess .deviceStatus &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    !ds.bridged.transport.featuresLocked &&
                    val == STATUS_INIT_FEATURES_OK.toNat) = false := by
                  cases h1 : ((offset, width) == pciCommonAccess .deviceStatus) <;>
                    cases h3 : (ds.bridged.transport.status == STATUS_INIT_DRIVER) <;>
                    cases h4 : (val == STATUS_INIT_FEATURES_OK.toNat) <;> simp_all
                try simp only [hNoMask, Bool.false_eq_true, ↓reduceIte]
                first
                | exact hCInv
                | exact hReach
                | exact stepPciBridged_preserves_features_locked_prop
                    (fun df => C.FeaturesLockedInv cfg df ds.devState)
                    pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx hTInv hFLInv
                    (fun o w v hAct hO hW hS hV => by
                      cases hAct; subst hO hW hV
                      exact False.elim (hFok (by simp [pciCommonAccess, hS])))
          | readOk _ _ | featuresRejected _ | rejected _ _ =>
            first
            | exact hCInv
            | exact hReach
            | (by_cases hFok : offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧
                  ds.bridged.transport.status = STATUS_INIT_DRIVER ∧ val = STATUS_INIT_FEATURES_OK.toNat
               · rcases hFok with ⟨rfl, rfl, hStDrv, rfl⟩
                 have hEq := stepPciBridged_featuresOk_non_ok_unchanged pciCfg pol ds.bridged memAvailIdx hStDrv
                   (fun t' hEq => by rw [hTOut] at hEq; cases hEq)
                 intro hL; rw [hEq.2]; exact hFLInv (by simpa [hEq.1] using hL)
               · exact stepPciBridged_preserves_features_locked_prop
                   (fun df => C.FeaturesLockedInv cfg df ds.devState)
                   pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx hTInv hFLInv
                   (fun o w v hAct hO hW hS hV => by
                     cases hAct; exact False.elim (hFok ⟨hO, hW, hS, hV⟩)))
      case driver.readCommon _ _ | driver.readIsr | driver.notifyQueue _ _ | driver.readDeviceConfig _ _
        | device.signalUsed _ | device.signalNeedsReset | device.completeSuspend _ | device.completeResume _ =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases (stepPciBridged pciCfg pol ds.bridged _ memAvailIdx).2.1 <;>
        first
        | exact hCInv
        | exact hReach
        | (apply stepPciBridged_preserves_features_locked_prop
            (fun df => C.FeaturesLockedInv cfg df ds.devState)
            pciCfg pol ds.bridged _ memAvailIdx hTInv hFLInv
           intro _ _ _ h; cases h)

private theorem stepMmioDeviceCompleteSplit_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig} (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (qIdx : Nat) (headIdx : BitVec 16) :
    DeviceMmioInv C cfg mmioCfg (stepMmioDeviceCompleteSplit (d.protocol cfg) mmioCfg pol ds qIdx headIdx).1 := by
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hValid).2.1
  have hDevInv' := stepMmioDeviceCompleteSplit_preserves_inv d.profile (d.protocol cfg) mmioCfg pol hDevInv qIdx headIdx
  have hKeep : DeviceMmioInv C cfg mmioCfg ds := ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hSameDev : ∀ b',
      MmioDeviceInv d.profile mmioCfg { ds with bridged := b' } →
      b'.transport.featuresLocked = ds.bridged.transport.featuresLocked →
      b'.transport.driverFeatures = ds.bridged.transport.driverFeatures →
      DeviceMmioInv C cfg mmioCfg { ds with bridged := b' } := by
    intro b' hDI hFL hDF
    exact ⟨hValid, hDI, hCInv, hReach, fun hL => by rw [hDF]; exact hFLInv (by simpa [hFL] using hL)⟩
  unfold stepMmioDeviceCompleteSplit at hDevInv' ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDevInv' ⊢
    split <;> exact hKeep
  | some q =>
    simp only [hQ] at hDevInv' ⊢
    split
    · split <;> exact hKeep
    · rename_i hCan
      simp only [hCan] at hDevInv'
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hKeep
      | some aq =>
        simp only [hAq] at hDevInv' ⊢
        cases aq with
        | packed _ => exact hKeep
        | split st =>
          dsimp only at hDevInv' ⊢
          split
          · exact hKeep
          · rename_i hNr
            simp only [hNr] at hDevInv'
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hDevInv' ⊢
              have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
              cases hOut : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ =>
                simp only [hOut] at hDevInv' ⊢
                cases sp <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
              | _ =>
                simp only [hOut] at hDevInv' ⊢
                exact hSameDev _ hDevInv' hEq.1 hEq.2
            | some req =>
              simp only [hReq] at hDevInv' ⊢
              split
              · rename_i hOrd
                simp only [hOrd, ↓reduceIte] at hDevInv'
                have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
                cases hOut : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ =>
                  simp only [hOut] at hDevInv' ⊢
                  cases sp <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
                | _ =>
                  simp only [hOut] at hDevInv' ⊢
                  exact hSameDev _ hDevInv' hEq.1 hEq.2
              · rename_i hOrd
                simp only [hOrd] at hDevInv'
                let r : ChainRequest := ⟨ds.mem, qIdx, req.readable, req.writable⟩
                have hAllowed := hCert.refines cfg ds.devState r hCfg hCInv
                have hPres := hCert.preserves cfg ds.devState r _ hCfg hCInv hAllowed
                have hReachStep := ProtocolReachable.step hReach r
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => exact hKeep
                | faulted devState' mem' reason =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := latchMmioDeviceFault_features_unchanged mmioCfg ds.bridged qIdx
                  have hOut : r.run (d.protocol cfg) ds.devState = .faulted devState' mem' reason := hEx
                  rw [hOut] at hPres hReachStep
                  exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                    fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                | completed devState' mem' usedLen =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))
                  have hOut : r.run (d.protocol cfg) ds.devState = .completed devState' mem' usedLen := hEx
                  rw [hOut] at hPres hReachStep
                  cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))).2 with
                  | splitStep sp _ _ _ =>
                    simp only [hOp] at hDevInv' ⊢
                    cases sp with
                    | completed _ _ =>
                      exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                        fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                    | _ => exact hSameDev _ hDevInv' hEq.1 hEq.2
                  | _ =>
                    simp only [hOp] at hDevInv' ⊢
                    exact hSameDev _ hDevInv' hEq.1 hEq.2

private theorem stepMmioDeviceCompletePacked_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig} (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    DeviceMmioInv C cfg mmioCfg (stepMmioDeviceCompletePacked (d.protocol cfg) mmioCfg pol ds qIdx bufferId).1 := by
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hValid).2.1
  have hDevInv' := stepMmioDeviceCompletePacked_preserves_inv d.profile (d.protocol cfg) mmioCfg pol hDevInv qIdx bufferId
  have hKeep : DeviceMmioInv C cfg mmioCfg ds := ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hSameDev : ∀ b',
      MmioDeviceInv d.profile mmioCfg { ds with bridged := b' } →
      b'.transport.featuresLocked = ds.bridged.transport.featuresLocked →
      b'.transport.driverFeatures = ds.bridged.transport.driverFeatures →
      DeviceMmioInv C cfg mmioCfg { ds with bridged := b' } := by
    intro b' hDI hFL hDF
    exact ⟨hValid, hDI, hCInv, hReach, fun hL => by rw [hDF]; exact hFLInv (by simpa [hFL] using hL)⟩
  unfold stepMmioDeviceCompletePacked at hDevInv' ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDevInv' ⊢
    split <;> exact hKeep
  | some q =>
    simp only [hQ] at hDevInv' ⊢
    split
    · split <;> exact hKeep
    · rename_i hCan
      simp only [hCan] at hDevInv'
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hKeep
      | some aq =>
        simp only [hAq] at hDevInv' ⊢
        cases aq with
        | split _ => exact hKeep
        | packed st =>
          dsimp only at hDevInv' ⊢
          split
          · exact hKeep
          · rename_i hNr
            simp only [hNr] at hDevInv'
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hDevInv' ⊢
              have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
              cases hOut : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ =>
                simp only [hOut] at hDevInv' ⊢
                cases pk <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
              | _ =>
                simp only [hOut] at hDevInv' ⊢
                exact hSameDev _ hDevInv' hEq.1 hEq.2
            | some req =>
              simp only [hReq] at hDevInv' ⊢
              split
              · rename_i hOrd
                simp only [hOrd, ↓reduceIte] at hDevInv'
                have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
                cases hOut : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ =>
                  simp only [hOut] at hDevInv' ⊢
                  cases pk <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
                | _ =>
                  simp only [hOut] at hDevInv' ⊢
                  exact hSameDev _ hDevInv' hEq.1 hEq.2
              · rename_i hOrd
                simp only [hOrd] at hDevInv'
                let r : ChainRequest := ⟨ds.mem, qIdx, req.readable, req.writable⟩
                have hAllowed := hCert.refines cfg ds.devState r hCfg hCInv
                have hPres := hCert.preserves cfg ds.devState r _ hCfg hCInv hAllowed
                have hReachStep := ProtocolReachable.step hReach r
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => exact hKeep
                | faulted devState' mem' reason =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := latchMmioDeviceFault_features_unchanged mmioCfg ds.bridged qIdx
                  have hOut : r.run (d.protocol cfg) ds.devState = .faulted devState' mem' reason := hEx
                  rw [hOut] at hPres hReachStep
                  exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                    fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                | completed devState' mem' usedLen =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))
                  have hOut : r.run (d.protocol cfg) ds.devState = .completed devState' mem' usedLen := hEx
                  rw [hOut] at hPres hReachStep
                  cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))).2 with
                  | packedStep pk _ _ _ =>
                    simp only [hOp] at hDevInv' ⊢
                    cases pk with
                    | completed _ _ _ =>
                      exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                        fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                    | _ => exact hSameDev _ hDevInv' hEq.1 hEq.2
                  | _ =>
                    simp only [hOp] at hDevInv' ⊢
                    exact hSameDev _ hDevInv' hEq.1 hEq.2

private theorem stepMmioDeviceQueue_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig} (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (qAct : DeviceQueueAction) :
    DeviceMmioInv C cfg mmioCfg (stepMmioDeviceQueue (d.protocol cfg) mmioCfg pol ds qAct).1 := by
  have hPopS : ∀ {s : MmioDeviceState St}, DeviceMmioInv C cfg mmioCfg s →
      ∀ qIdx aIdx aHead dD iD,
      DeviceMmioInv C cfg mmioCfg (stepMmioDevicePopSplit mmioCfg pol s qIdx aIdx aHead dD iD).1 := by
    intro s hs qIdx aIdx aHead dD iD
    have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))
    exact ⟨hs.1, stepMmioDevicePopSplit_preserves_inv d.profile mmioCfg pol hs.2.1 qIdx aIdx aHead dD iD,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepMmioDevicePopSplit] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hNotS : ∀ {s : MmioDeviceState St}, DeviceMmioInv C cfg mmioCfg s →
      ∀ qIdx aF uE,
      DeviceMmioInv C cfg mmioCfg (stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aF uE).1 := by
    intro s hs qIdx aF uE
    have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.checkUsedNotify aF uE))
    exact ⟨hs.1, stepMmioDeviceCheckSplitNotify_preserves_inv d.profile mmioCfg pol hs.2.1 qIdx aF uE,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepMmioDeviceCheckSplitNotify] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hPopP : ∀ {s : MmioDeviceState St}, DeviceMmioInv C cfg mmioCfg s →
      ∀ qIdx dD iD,
      DeviceMmioInv C cfg mmioCfg (stepMmioDevicePopPacked mmioCfg pol s qIdx dD iD).1 := by
    intro s hs qIdx dD iD
    have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.popAvail dD iD))
    exact ⟨hs.1, stepMmioDevicePopPacked_preserves_inv d.profile mmioCfg pol hs.2.1 qIdx dD iD,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepMmioDevicePopPacked] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hNotP : ∀ {s : MmioDeviceState St}, DeviceMmioInv C cfg mmioCfg s →
      ∀ qIdx m eO,
      DeviceMmioInv C cfg mmioCfg (stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx m eO).1 := by
    intro s hs qIdx m eO
    have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.checkUsedNotify m eO))
    exact ⟨hs.1, stepMmioDeviceCheckPackedNotify_preserves_inv d.profile mmioCfg pol hs.2.1 qIdx m eO,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepMmioDeviceCheckPackedNotify] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  cases qAct with
  | popSplit qIdx aIdx aHead dD iD =>
    simp only [stepMmioDeviceQueue]; split
    · exact hInv
    · exact hPopS hInv qIdx aIdx aHead dD iD
  | completeSplit qIdx headIdx =>
    exact stepMmioDeviceCompleteSplit_preserves_certified_inv hCert pol hInv qIdx headIdx
  | checkSplitNotify qIdx aF uE =>
    exact hNotS hInv qIdx aF uE
  | serveSplit qIdx aIdx aHead dD iD aF uE =>
    simp only [stepMmioDeviceQueue]; split
    · exact hInv
    · have h1 := hPopS hInv qIdx aIdx aHead dD iD
      exact serveSplit_step_prop
        (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD)
        (fun req => stepMmioDeviceCompleteSplit (d.protocol cfg) mmioCfg pol
          (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD).1 qIdx req.headIdx)
        (fun s => stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aF uE)
        h1
        (fun req _ => stepMmioDeviceCompleteSplit_preserves_certified_inv hCert pol h1 qIdx req.headIdx)
        (fun req _ _ _ _ => hNotS (stepMmioDeviceCompleteSplit_preserves_certified_inv hCert pol h1 qIdx req.headIdx) qIdx aF uE)
  | popPacked qIdx dD iD =>
    simp only [stepMmioDeviceQueue]; split
    · exact hInv
    · exact hPopP hInv qIdx dD iD
  | completePacked qIdx bufferId =>
    exact stepMmioDeviceCompletePacked_preserves_certified_inv hCert pol hInv qIdx bufferId
  | checkPackedNotify qIdx m eO =>
    exact hNotP hInv qIdx m eO
  | servePacked qIdx dD iD m eO =>
    simp only [stepMmioDeviceQueue]; split
    · exact hInv
    · have h1 := hPopP hInv qIdx dD iD
      exact servePacked_step_prop
        (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD)
        (fun req => stepMmioDeviceCompletePacked (d.protocol cfg) mmioCfg pol
          (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD).1 qIdx req.bufferId)
        (fun s => stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx m eO)
        h1
        (fun req _ => stepMmioDeviceCompletePacked_preserves_certified_inv hCert pol h1 qIdx req.bufferId)
        (fun req _ _ _ _ _ => hNotP (stepMmioDeviceCompletePacked_preserves_certified_inv hCert pol h1 qIdx req.bufferId) qIdx m eO)

private theorem stepMmioBridged_featuresOk_non_ok_unchanged
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (memAvailIdx : Option (BitVec 16))
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    {val : Nat} (hMod : val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat)
    (hNotOk : ∀ t', (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).2.1 ≠ .ok t') :
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.featuresLocked =
      bs.transport.featuresLocked ∧
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.driverFeatures =
      bs.transport.driverFeatures := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ 112) := by decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hNotQ : isMmioQueueConfigOffset (mmioOffset .status) = false := by decide
  have hNotReady : (mmioOffset .status == mmioOffset .queueReady) = false := by decide
  have hNotNotif : (mmioOffset .status == mmioOffset .queueNotify) = false := by decide
  have hFokBit : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
  have hBv : (BitVec.ofNat 32 val).toNat = STATUS_INIT_FEATURES_OK.toNat := by
    simpa [BitVec.toNat_ofNat, U32_MOD] using hMod
  cases hB : (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
      driverAcceptedFeaturesValid .mmio cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps) with
  | false =>
    unfold stepMmioBridged stepMmio stepMmioWrite
    simp [hPhF, mmioRegisterABI, hBv, hSt, hB, hRej]
  | true =>
    have hStep : stepMmio cfg bs.transport (.driver (.writeReg (mmioOffset .status) 4 val)) =
        .ok { bs.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := bs.transport.activated || statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK
          suspendTransition := .none } := by
      unfold stepMmio stepMmioWrite
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI, hBv, hSt, hB]
      rw [hAdv]
      simp [hFokBit]
    unfold stepMmioBridged at hNotOk
    rw [hStep] at hNotOk
    simp only [hMod, hNe0, hNotReady, hNotNotif, hNotQ, Bool.false_eq_true,
      Bool.and_false, Bool.false_and, ↓reduceIte] at hNotOk
    exact False.elim (hNotOk _ rfl)

private theorem stepMmioBridged_featuresOk_ok_df
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (memAvailIdx : Option (BitVec 16))
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    {val : Nat} (hMod : val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat)
    {t' : MmioState}
    (hOk : (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).2.1 = .ok t') :
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.driverFeatures =
      bs.transport.driverFeatures := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ 112) := by decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hNotQ : isMmioQueueConfigOffset (mmioOffset .status) = false := by decide
  have hNotReady : (mmioOffset .status == mmioOffset .queueReady) = false := by decide
  have hNotNotif : (mmioOffset .status == mmioOffset .queueNotify) = false := by decide
  have hFokBit : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
  have hBv : (BitVec.ofNat 32 val).toNat = STATUS_INIT_FEATURES_OK.toNat := by
    simpa [BitVec.toNat_ofNat, U32_MOD] using hMod
  cases hB : (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
      driverAcceptedFeaturesValid .mmio cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps) with
  | false =>
    unfold stepMmioBridged stepMmio stepMmioWrite at hOk
    simp [hPhF, mmioRegisterABI, hBv, hSt, hB, hRej] at hOk
  | true =>
    have hStep : stepMmio cfg bs.transport (.driver (.writeReg (mmioOffset .status) 4 val)) =
        .ok { bs.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := bs.transport.activated || statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK
          suspendTransition := .none } := by
      unfold stepMmio stepMmioWrite
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI, hBv, hSt, hB]
      rw [hAdv]
      simp [hFokBit]
    unfold stepMmioBridged
    rw [hStep]
    simp [hMod, hNe0, hNotReady, hNotNotif, hNotQ]

@[oasis_helper] theorem stepMmioDevice_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig} (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (act : MmioDeviceAction) :
    DeviceMmioInv C cfg mmioCfg (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds act).1 := by
  have hDevInv' := stepMmioDevice_preserves_inv d.profile (d.protocol cfg) mmioCfg pol hInv.2.1 act
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hValid).2.1
  have hTInv := hDevInv.2.1.1
  cases act with
  | queue qAct =>
    exact stepMmioDeviceQueue_preserves_certified_inv hCert pol ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩ qAct
  | transport tAct memAvailIdx =>
    refine ⟨hValid, hDevInv', ?_, ?_, ?_⟩
    all_goals
      unfold stepMmioDevice
      rcases tAct with op | op <;> cases op
      case device.updateConfig offset newBytes =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · first | exact hCInv | exact hReach | exact hFLInv
        · cases (stepMmioBridged mmioCfg pol ds.bridged (.device (.updateConfig offset newBytes)) memAvailIdx).2.1 <;>
          first
          | exact hCInv
          | exact hReach
          | exact stepMmioBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              mmioCfg pol ds.bridged (.device (.updateConfig offset newBytes)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
      case device.completeQueueReset qIdx =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hQR := hCert.queueReset_preserves cfg qIdx ds.devState hCfg hCInv
        cases hTOut : (stepMmioBridged mmioCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx).2.1
        all_goals
          first
          | exact hQR.1
          | exact hCInv
          | exact ProtocolReachable.queueReset hReach qIdx
          | exact hReach
          | exact stepMmioBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ((d.protocol cfg).onEvent (.queueReset qIdx) ds.devState))
              mmioCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx hTInv
              (fun hL => hQR.2 _ (hFLInv hL)) (fun _ _ _ h => by cases h)
          | exact stepMmioBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              mmioCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
      case driver.writeReg offset width val =>
        dsimp only
        by_cases hCfgOff : mmioRegisterLayout.size ≤ offset
        · simp only [hCfgOff, ↓reduceIte]
          cases hCW : (d.protocol cfg).onEvent (.configWrite mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
              ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
              (offset - mmioRegisterLayout.size) width val) ds.devState with
          | delegateTransport =>
            have hNotStatus : (offset == mmioOffset .status) = false := by
              apply beq_false_of_ne; simp only [mmioRegisterABI] at *; omega
            have hNotQ : isMmioQueueConfigOffset offset = false := by
              unfold isMmioQueueConfigOffset
              simp only [mmioRegisterABI] at *
              have hGt : offset ≥ 256 := hCfgOff
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              repeat (first | constructor | omega)
            simp only [hNotStatus, Bool.false_and, Bool.and_false]
            cases hTOut : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).2.1
            all_goals
              dsimp only
              try simp only [hNotStatus, hNotQ, Bool.false_and]
              try simp only [↓reduceIte]
              first
              | exact hCInv
              | exact hReach
              | exact stepMmioBridged_preserves_features_locked_prop
                  (fun df => C.FeaturesLockedInv cfg df ds.devState)
                  mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx hTInv hFLInv
                  (fun o w v hAct _ hO _ _ _ => by cases hAct; rw [hO] at hNotStatus; simp at hNotStatus)
          | handled dev' newBytes? =>
            dsimp only
            cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) with
            | true =>
              simp only [↓reduceIte]
              first | exact hCInv | exact hReach | exact hFLInv
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hG : (!d.profile.hasConfigSpace ||
                  !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) with
              | true =>
                simp only [↓reduceIte]
                first | exact hCInv | exact hReach | exact hFLInv
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hHas : d.profile.hasConfigSpace = true := by
                  cases hH : d.profile.hasConfigSpace <;> simp [hH] at hG ⊢
                have hAcc : ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width = true := by
                  cases hA : ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width <;> simp [hA] at hG ⊢
                cases newBytes? with
                | none =>
                  cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND with
                  | true =>
                    simp only [↓reduceIte]
                    first | exact hCInv | exact hReach | exact hFLInv
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hSound := hCert.onConfigWrite_sound cfg _ _ _ _ _ _ _ _ _ _ hCfg hCInv hHas hAcc hS hCW
                    first
                    | exact hSound.1
                    | exact ProtocolReachable.configWrite hReach hHas hAcc hS hCW
                    | (intro hL; exact hSound.2.1 (hFLInv hL))
                | some newBytes =>
                  cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND with
                  | true =>
                    simp only [↓reduceIte]
                    first | exact hCInv | exact hReach | exact hFLInv
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hLen : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length) with
                    | true =>
                      simp only [↓reduceIte]
                      first | exact hCInv | exact hReach | exact hFLInv
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hSound := hCert.onConfigWrite_sound cfg _ _ _ _ _ _ _ _ _ _ hCfg hCInv hHas hAcc hS hCW
                      first
                      | exact hSound.1
                      | exact ProtocolReachable.configWrite hReach hHas hAcc hS hCW
                      | (intro hL; exact hSound.2.1 (hFLInv hL))
          | rejectReadOnly =>
            dsimp only
            cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (!d.profile.hasConfigSpace ||
                  !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;>
                first | exact hCInv | exact hReach | exact hFLInv
            · simp only [↓reduceIte]
              first | exact hCInv | exact hReach | exact hFLInv
          | rejectNotAllowed =>
            dsimp only
            cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (!d.profile.hasConfigSpace ||
                  !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;>
                first | exact hCInv | exact hReach | exact hFLInv
            · simp only [↓reduceIte]
              first | exact hCInv | exact hReach | exact hFLInv
        · simp only [hCfgOff, Bool.false_eq_true, ↓reduceIte]
          split
          · first | exact hCInv | exact hReach | exact hFLInv
          · rename_i hNotBlocked
            dsimp only
            cases hTOut : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).2.1 with
            | ok tOutState =>
              dsimp only
              by_cases hRst : (offset == mmioOffset .status && width == 4 && val % U32_MOD == 0) = true
              · simp only [hRst, ↓reduceIte]
                have hResetEq : offset = mmioOffset .status ∧ width = 4 ∧ val % U32_MOD = 0 := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRst; exact ⟨hRst.1.1, hRst.1.2, hRst.2⟩
                rcases hResetEq with ⟨rfl, rfl, hMod0⟩
                have hBrRst : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.featuresLocked = false := by
                  unfold stepMmioBridged stepMmio stepMmioWrite at hTOut ⊢
                  by_cases hPh : mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER
                  · simp [hPh] at hTOut
                  · have hNotC : ¬ (mmioRegisterLayout.size ≤ 112) := by decide
                    have hBv0 : (BitVec.ofNat 32 val).toNat = 0 := by
                      simpa [BitVec.toNat_ofNat, U32_MOD] using hMod0
                    have hV : ∀ b1 b2, validateStatusWrite ds.bridged.transport.status 0 b1 b2 = .reset :=
                      fun b1 b2 => by unfold validateStatusWrite; simp
                    simp [hPh, mmioRegisterABI, hMod0, hBv0, hV, resetMmioState, initMmioState]
                first
                | exact (hCert.reset_sound cfg ds.devState hCfg hCInv).1
                | exact ProtocolReachable.reset hReach
                | (intro hL; split at hL <;> simp [hBrRst] at hL)
              · simp only [Bool.eq_false_iff.mpr hRst, Bool.false_eq_true, ↓reduceIte]
                by_cases hFok : (offset == mmioOffset .status && width == 4 &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    val % U32_MOD == STATUS_INIT_FEATURES_OK.toNat) = true
                · simp only [hFok, ↓reduceIte]
                  have hFokEq : offset = mmioOffset .status ∧ width = 4 ∧
                      ds.bridged.transport.status = STATUS_INIT_DRIVER ∧ val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hFok
                    exact ⟨hFok.1.1.1, hFok.1.1.2, hFok.1.2, hFok.2⟩
                  rcases hFokEq with ⟨rfl, rfl, hStDrv, hModF⟩
                  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
                    intro hEq
                    unfold stepMmioBridged stepMmio stepMmioWrite at hTOut
                    simp [hEq] at hTOut
                  have hPhNe : (mmioCfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDevNe
                  have hAccValid : d.profile.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures
                      ds.bridged.transport.driverFeatures mmioCfg.featureDeps false = true := by
                    simp only [hPhNe, hStDrv, hModF, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hNotBlocked
                    cases hP : (d.profile.offeredFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps false &&
                        d.profile.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures
                          ds.bridged.transport.driverFeatures mmioCfg.featureDeps false) with
                    | false => exact False.elim (hNotBlocked hP)
                    | true =>
                      exact ((Bool.and_eq_true _ _).mp hP).2
                  have hDfEq := stepMmioBridged_featuresOk_ok_df mmioCfg pol ds.bridged memAvailIdx hDevNe hStDrv hModF hTOut
                  have hLockValid : d.profile.lockFeaturesValid .mmio
                      (stepMmioBridged mmioCfg pol ds.bridged
                        (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.driverFeatures = true := by
                    rw [hDfEq]
                    exact DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid hAccValid
                  have hLockSound := hCert.lock_sound cfg .mmio _ ds.devState hCfg hCInv hLockValid
                  first
                  | exact hLockSound.1
                  | exact ProtocolReachable.lock hReach .mmio _ hLockValid
                  | (intro _
                     split
                     · split <;> exact hLockSound.2
                     · exact hLockSound.2)
                · simp only [Bool.eq_false_iff.mpr hFok, Bool.false_eq_true, ↓reduceIte]
                  have hNoMask : (offset == mmioOffset .status && width == 4 &&
                      ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                      !ds.bridged.transport.featuresLocked &&
                      val % U32_MOD == STATUS_INIT_FEATURES_OK.toNat) = false := by
                    cases h1 : (offset == mmioOffset .status) <;> cases h2 : (width == 4) <;>
                      cases h3 : (ds.bridged.transport.status == STATUS_INIT_DRIVER) <;>
                      cases h4 : (val % U32_MOD == STATUS_INIT_FEATURES_OK.toNat) <;> simp_all
                  try simp only [hNoMask, Bool.false_eq_true, ↓reduceIte]
                  have hQR := hCert.queueReset_preserves cfg ds.bridged.transport.queueSelect.toNat ds.devState hCfg hCInv
                  split
                  · first
                    | exact hQR.1
                    | exact ProtocolReachable.queueReset hReach ds.bridged.transport.queueSelect.toNat
                    | exact stepMmioBridged_preserves_features_locked_prop
                        (fun df => C.FeaturesLockedInv cfg df
                          ((d.protocol cfg).onEvent (.queueReset ds.bridged.transport.queueSelect.toNat) ds.devState))
                        mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx hTInv
                        (fun hL => hQR.2 _ (hFLInv hL))
                        (fun o w v hAct _ hO hW hS hM => by
                          cases hAct; subst hO hW
                          exact False.elim (hFok (by simp [hS, hM])))
                  · first
                    | exact hCInv
                    | exact hReach
                    | exact stepMmioBridged_preserves_features_locked_prop
                        (fun df => C.FeaturesLockedInv cfg df ds.devState)
                        mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx hTInv hFLInv
                        (fun o w v hAct _ hO hW hS hM => by
                          cases hAct; subst hO hW
                          exact False.elim (hFok (by simp [hS, hM])))
            | readOk _ _ | featuresRejected _ | rejected _ _ =>
              first
              | exact hCInv
              | exact hReach
              | (by_cases hFok : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER ∧
                    offset = mmioOffset .status ∧ width = 4 ∧
                    ds.bridged.transport.status = STATUS_INIT_DRIVER ∧
                    val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat
                 · rcases hFok with ⟨hDevNe, rfl, rfl, hStDrv, hModF⟩
                   have hEq := stepMmioBridged_featuresOk_non_ok_unchanged mmioCfg pol ds.bridged memAvailIdx
                     hDevNe hStDrv hModF (fun t' hEq => by rw [hTOut] at hEq; cases hEq)
                   intro hL; rw [hEq.2]; exact hFLInv (by simpa [hEq.1] using hL)
                 · exact stepMmioBridged_preserves_features_locked_prop
                     (fun df => C.FeaturesLockedInv cfg df ds.devState)
                     mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx hTInv hFLInv
                     (fun o w v hAct hDev hO hW hS hM => by
                       cases hAct; exact False.elim (hFok ⟨hDev, hO, hW, hS, hM⟩)))
      case driver.readReg _ _ | device.signalUsed _ | device.signalNeedsReset
        | device.completeSuspend _ | device.completeResume _ =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases (stepMmioBridged mmioCfg pol ds.bridged _ memAvailIdx).2.1 <;>
        first
        | exact hCInv
        | exact hReach
        | (apply stepMmioBridged_preserves_features_locked_prop
            (fun df => C.FeaturesLockedInv cfg df ds.devState)
            mmioCfg pol ds.bridged _ memAvailIdx hTInv hFLInv
           intro _ _ _ h; cases h)

/-- **Universal PCI Certified Trace Invariant (§4.1, §5)**:
    any finite trace starting from a certified `DevicePciInv` state preserves `DevicePciInv`
    (`PciDeviceInv`, `C.Inv`, `ProtocolReachable`, and post-`FEATURES_OK` `C.FeaturesLockedInv`). -/
@[oasis_helper] theorem T_device_pci_trace_preserves_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (acts : List PciDeviceAction)
    (hInv : DevicePciInv C cfg pciCfg ds) :
    DevicePciInv C cfg pciCfg (runPciDeviceTrace d.profile (d.protocol cfg) pciCfg pol ds acts).1 := by
  unfold runPciDeviceTrace
  suffices ∀ (acc : List PciDeviceStepResult) (cur : PciDeviceState St),
      DevicePciInv C cfg pciCfg cur →
      DevicePciInv C cfg pciCfg (acts.foldl (fun (cur, acc) act =>
        let (cur', res) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol cur act
        (cur', acc ++ [res])) (cur, acc)).1 from this [] ds hInv
  induction acts with
  | nil => intro acc cur h; exact h
  | cons a rest ih =>
    intro acc cur h
    exact ih _ _ (stepPciDevice_preserves_certified_inv hCert pol h a)

/-- **Universal MMIO Certified Trace Invariant (§4.2, §5)**:
    any finite trace starting from a certified `DeviceMmioInv` state preserves `DeviceMmioInv`
    (`MmioDeviceInv`, `C.Inv`, `ProtocolReachable`, and post-`FEATURES_OK` `C.FeaturesLockedInv`). -/
@[oasis_helper] theorem T_device_mmio_trace_preserves_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (acts : List MmioDeviceAction)
    (hInv : DeviceMmioInv C cfg mmioCfg ds) :
    DeviceMmioInv C cfg mmioCfg (runMmioDeviceTrace d.profile (d.protocol cfg) mmioCfg pol ds acts).1 := by
  unfold runMmioDeviceTrace
  suffices ∀ (acc : List MmioDeviceStepResult) (cur : MmioDeviceState St),
      DeviceMmioInv C cfg mmioCfg cur →
      DeviceMmioInv C cfg mmioCfg (acts.foldl (fun (cur, acc) act =>
        let (cur', res) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol cur act
        (cur', acc ++ [res])) (cur, acc)).1 from this [] ds hInv
  induction acts with
  | nil => intro acc cur h; exact h
  | cons a rest ih =>
    intro acc cur h
    exact ih _ _ (stepMmioDevice_preserves_certified_inv hCert pol h a)

/-- **Universal PCI Multi-Step Guest RAM Spatial Confinement (§2.7, §2.8, §4.1, §5)**:
    every finite trace of a certified PCI device leaves all guest physical addresses outside
    `pciCfg.ram` completely unmodified. -/
@[oasis_helper] theorem T_device_pci_trace_writes_confined_to_ram {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (acts : List PciDeviceAction)
    (hInv : DevicePciInv C cfg pciCfg ds)
    (addr : Nat) (hOut : ¬ pciCfg.ram.ContainsAddr addr) :
    (runPciDeviceTrace d.profile (d.protocol cfg) pciCfg pol ds acts).1.mem addr = ds.mem addr := by
  unfold runPciDeviceTrace
  suffices ∀ (acc : List PciDeviceStepResult) (cur : PciDeviceState St),
      DevicePciInv C cfg pciCfg cur →
      (acts.foldl (fun (cur, acc) act =>
        let (cur', res) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol cur act
        (cur', acc ++ [res])) (cur, acc)).1.mem addr = cur.mem addr from this [] ds hInv
  induction acts with
  | nil => intro acc cur _; rfl
  | cons a rest ih =>
    intro acc cur h
    have hNext := stepPciDevice_preserves_certified_inv hCert pol h a
    have hStep := T_pciDevice_step_writes_confined_to_ram d.profile (d.protocol cfg) pciCfg pol cur a h.2.1 addr hOut
    exact (ih _ _ hNext).trans hStep

/-- **Universal MMIO Multi-Step Guest RAM Spatial Confinement (§2.7, §2.8, §4.2, §5)**:
    every finite trace of a certified MMIO device leaves all guest physical addresses outside
    `mmioCfg.ram` completely unmodified. -/
@[oasis_helper] theorem T_device_mmio_trace_writes_confined_to_ram {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (acts : List MmioDeviceAction)
    (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (addr : Nat) (hOut : ¬ mmioCfg.ram.ContainsAddr addr) :
    (runMmioDeviceTrace d.profile (d.protocol cfg) mmioCfg pol ds acts).1.mem addr = ds.mem addr := by
  unfold runMmioDeviceTrace
  suffices ∀ (acc : List MmioDeviceStepResult) (cur : MmioDeviceState St),
      DeviceMmioInv C cfg mmioCfg cur →
      (acts.foldl (fun (cur, acc) act =>
        let (cur', res) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol cur act
        (cur', acc ++ [res])) (cur, acc)).1.mem addr = cur.mem addr from this [] ds hInv
  induction acts with
  | nil => intro acc cur _; rfl
  | cons a rest ih =>
    intro acc cur h
    have hNext := stepMmioDevice_preserves_certified_inv hCert pol h a
    have hStep := T_mmioDevice_step_writes_confined_to_ram d.profile (d.protocol cfg) mmioCfg pol cur a h.2.1 addr hOut
    exact (ih _ _ hNext).trans hStep

private theorem classifyPopBridgeOutcome_ne_deferred (out : BridgeStepOutcome) :
    classifyPopBridgeOutcome out ≠ .deferred := by
  cases out with
  | splitStep sp _ _ _ => cases sp <;> intro h <;> cases h
  | packedStep pk _ _ _ => cases pk <;> intro h <;> cases h
  | _ => intro h; cases h

private theorem classifyNotifyBridgeOutcome_ne_deferred (out : BridgeStepOutcome) :
    classifyNotifyBridgeOutcome out ≠ .deferred := by
  cases out with
  | splitStep sp _ _ _ => cases sp <;> intro h <;> cases h
  | packedStep pk _ _ _ => cases pk <;> intro h <;> cases h
  | _ => intro h; cases h

private theorem stepPciDeviceCompleteSplit_deferred_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16)
    (hDef : (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).2 = .deferred) :
    (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 = ds ∧
    proto.canStart ds.devState qIdx = false := by
  unfold stepPciDeviceCompleteSplit at hDef ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDef; split at hDef <;> cases hDef
  | some q =>
    simp only [hQ] at hDef ⊢
    split at hDef
    · split at hDef <;> cases hDef
    · rename_i hCan
      simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hDef
      | some aq =>
        simp only [hAq] at hDef ⊢
        cases aq with
        | packed _ => simp at hDef
        | split st =>
          dsimp only at hDef ⊢
          split at hDef
          · cases hDef
          · rename_i hNr
            simp only [hNr]
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hDef
              cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
              | _ => simp only [hOp] at hDef; cases hDef
            | some req =>
              simp only [hReq] at hDef ⊢
              split at hDef
              · cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
                | _ => simp only [hOp] at hDef; cases hDef
              · rename_i hOrd
                simp only [hOrd]
                cases hEx : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ =>
                  exact ⟨rfl, (execDeviceProtocolChain_deferred_inv proto ds.devState _ ds.mem _ qIdx req.readable req.writable hEx).2.2⟩
                | faulted _ _ _ => simp [hEx] at hDef
                | completed _ _ usedLen =>
                  simp only [hEx] at hDef
                  cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))).2 with
                  | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
                  | _ => simp only [hOp] at hDef; cases hDef

private theorem stepPciDeviceCompletePacked_deferred_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hDef : (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).2 = .deferred) :
    (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 = ds ∧
    proto.canStart ds.devState qIdx = false := by
  unfold stepPciDeviceCompletePacked at hDef ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDef; split at hDef <;> cases hDef
  | some q =>
    simp only [hQ] at hDef ⊢
    split at hDef
    · split at hDef <;> cases hDef
    · rename_i hCan
      simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hDef
      | some aq =>
        simp only [hAq] at hDef ⊢
        cases aq with
        | split _ => simp at hDef
        | packed st =>
          dsimp only at hDef ⊢
          split at hDef
          · cases hDef
          · rename_i hNr
            simp only [hNr]
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hDef
              cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
              | _ => simp only [hOp] at hDef; cases hDef
            | some req =>
              simp only [hReq] at hDef ⊢
              split at hDef
              · cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
                | _ => simp only [hOp] at hDef; cases hDef
              · rename_i hOrd
                simp only [hOrd]
                cases hEx : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ =>
                  exact ⟨rfl, (execDeviceProtocolChain_deferred_inv proto ds.devState _ ds.mem _ qIdx req.readable req.writable hEx).2.2⟩
                | faulted _ _ _ => simp [hEx] at hDef
                | completed _ _ usedLen =>
                  simp only [hEx] at hDef
                  cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))).2 with
                  | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
                  | _ => simp only [hOp] at hDef; cases hDef

private theorem stepPciDevicePopSplit_popped_ready {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (aIdx aHead : BitVec 16) (dD iD : List (Nat × SplitDesc))
    (req : SplitInFlightReq)
    (hQ : ds.bridged.transport.queues[qIdx]?.isSome = true)
    (hPop : (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dD iD).2 = .poppedSplit req) :
    isPciQueueReadyForPop ds qIdx false = true := by
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none => simp [hQs] at hQ
  | some q =>
    unfold stepPciDevicePopSplit at hPop
    simp only [hQs, stepPciBridgedQueueOp, lookupPciQueue?_of_queues cfg _ hQs] at hPop
    unfold isPciQueueReadyForPop
    simp only [hQs, Bool.false_eq_true, ↓reduceIte]
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.popAvail aIdx aHead dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [hCan, Bool.not_false, ↓reduceIte] at hPop
      repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.split (.popAvail 0 0 [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
      | some aq =>
        cases aq with
        | packed _ => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
        | split st =>
          simp only [hCan, hAq, Bool.not_false, Bool.true_and] at hPop ⊢
          cases hNr : st.needsReset with
          | false => rfl
          | true =>
            have hHalt : stepSplitQueue pol cfg.ram st (.popAvail aIdx aHead dD iD) = (st, .haltedNeedsReset) := by
              unfold stepSplitQueue; simp [hNr]
            simp [hHalt, classifyPopBridgeOutcome] at hPop

private theorem stepPciDevicePopPacked_popped_ready {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (dD iD : List (Nat × PackedDesc))
    (req : PackedInFlightReq)
    (hQ : ds.bridged.transport.queues[qIdx]?.isSome = true)
    (hPop : (stepPciDevicePopPacked cfg pol ds qIdx dD iD).2 = .poppedPacked req) :
    isPciQueueReadyForPop ds qIdx true = true := by
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none => simp [hQs] at hQ
  | some q =>
    unfold stepPciDevicePopPacked at hPop
    simp only [hQs, stepPciBridgedQueueOp, lookupPciQueue?_of_queues cfg _ hQs] at hPop
    unfold isPciQueueReadyForPop
    simp only [hQs, ↓reduceIte]
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q (.packed (.popAvail dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [hCan, Bool.not_false, ↓reduceIte] at hPop
      repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.packed (.popAvail [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
      | some aq =>
        cases aq with
        | split _ => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
        | packed st =>
          simp only [hCan, hAq] at hPop ⊢
          cases hNr : st.needsReset with
          | false => rfl
          | true =>
            have hHalt : stepPackedQueue pol cfg.ram st (.popAvail dD iD) = (st, .haltedNeedsReset) := by
              unfold stepPackedQueue; simp [hNr]
            simp [hHalt, classifyPopBridgeOutcome] at hPop

private theorem stepPciDevicePopSplit_ne_deferred {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (aIdx aHead : BitVec 16) (dD iD : List (Nat × SplitDesc)) :
    (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dD iD).2 ≠ .deferred := by
  unfold stepPciDevicePopSplit
  cases ds.bridged.transport.queues[qIdx]? with
  | none => dsimp only; split <;> intro h <;> cases h
  | some _ => exact classifyPopBridgeOutcome_ne_deferred _

private theorem stepPciDevicePopPacked_ne_deferred {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (dD iD : List (Nat × PackedDesc)) :
    (stepPciDevicePopPacked cfg pol ds qIdx dD iD).2 ≠ .deferred := by
  unfold stepPciDevicePopPacked
  cases ds.bridged.transport.queues[qIdx]? with
  | none => dsimp only; split <;> intro h <;> cases h
  | some _ => exact classifyPopBridgeOutcome_ne_deferred _

/-- **Universal PCI Deferral No-Op Theorem (§2.7, §2.8, §4.1, §5)**:
    whenever any PCI step yields `.queueStep .deferred`, the entire `PciDeviceState`
    (`bridged`, `mem`, and `devState`) is completely unchanged (no descriptor consumed, no
    guest RAM written, no device state mutated). -/
@[oasis_helper] theorem T_device_pci_step_deferred_preserves_all {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction)
    (hDef : (stepPciDevice profile proto pciCfg pol ds act).2 = .queueStep .deferred) :
    (stepPciDevice profile proto pciCfg pol ds act).1 = ds := by
  cases act with
  | transport tAct memAvailIdx =>
    exfalso
    simp only [stepPciDevice] at hDef
    rcases tAct with op | op <;> cases op
    case driver.writeDeviceConfig offset width val =>
      cases hCW : proto.onEvent (.configWrite pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
          ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
      | delegateTransport =>
        simp [hCW] at hDef
      | handled _ newBytes? =>
        simp only [hCW] at hDef
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [hG, Bool.false_eq_true, ↓reduceIte] at hDef
        · cases newBytes? with
          | none =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
              simp [hS] at hDef
          | some bs =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
              simp only [hS, Bool.false_eq_true, ↓reduceIte] at hDef
            · cases hL : (bs.length != ds.bridged.transport.configSpace.deviceConfig.length) <;>
                simp [hL] at hDef
            · cases hDef
        · cases hDef
      | rejectReadOnly | rejectNotAllowed =>
        simp only [hCW] at hDef
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp [hG] at hDef
    case device.updateConfig offset newBytes =>
      dsimp only at hDef; split at hDef <;> cases hDef
    case driver.writeCommon offset width val =>
      dsimp only at hDef
      split at hDef
      · cases hDef
      · split at hDef
        · cases hDef
        · cases hDef
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hDef; cases hDef
  | queue qAct =>
    simp only [stepPciDevice] at hDef ⊢
    cases qAct with
    | popSplit qIdx aIdx aHead dD iD =>
      simp only [stepPciDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · exact absurd (PciDeviceStepResult.queueStep.inj hDef) (stepPciDevicePopSplit_ne_deferred _ _ _ _ _ _ _ _)
    | completeSplit qIdx headIdx =>
      exact (stepPciDeviceCompleteSplit_deferred_eq proto pciCfg pol ds qIdx headIdx
        (PciDeviceStepResult.queueStep.inj hDef)).1
    | checkSplitNotify qIdx aF uE =>
      exact absurd (PciDeviceStepResult.queueStep.inj hDef) (classifyNotifyBridgeOutcome_ne_deferred _)
    | serveSplit qIdx aIdx aHead dD iD aF uE =>
      simp only [stepPciDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · rename_i hNotDef
        rcases hPop : stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD with ⟨ds1, popOut⟩
        simp only [hPop] at hDef
        cases popOut with
        | poppedSplit req =>
          rcases hComp : stepPciDeviceCompleteSplit proto pciCfg pol ds1 qIdx req.headIdx with ⟨ds2, compOut⟩
          simp only [hComp] at hDef
          cases compOut with
          | completedSplit elem usedLen =>
            rcases hN : stepPciDeviceCheckSplitNotify pciCfg pol ds2 qIdx aF uE with ⟨ds3, notifOut⟩
            simp only [hN] at hDef
            cases notifOut <;> cases hDef
          | deferred =>
            have hComp2 : (stepPciDeviceCompleteSplit proto pciCfg pol ds1 qIdx req.headIdx).2 = .deferred := by
              rw [hComp]
            have hCanFalse := (stepPciDeviceCompleteSplit_deferred_eq proto pciCfg pol ds1 qIdx req.headIdx hComp2).2
            have hDs1Eq : ds1 = (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).1 := by
              rw [hPop]
            rw [hDs1Eq] at hCanFalse
            have hPop2 : (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).2 = .poppedSplit req := by
              rw [hPop]
            have hQSome : ds.bridged.transport.queues[qIdx]?.isSome = true := by
              cases hQs : ds.bridged.transport.queues[qIdx]? with
              | some _ => rfl
              | none => simp [stepPciDevicePopSplit, hQs] at hPop2; split at hPop2 <;> cases hPop2
            have hDevEq : (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).1.devState = ds.devState := by
              unfold stepPciDevicePopSplit
              cases hQs : ds.bridged.transport.queues[qIdx]? with
              | none => simp [hQs] at hQSome
              | some _ => rfl
            rw [hDevEq] at hCanFalse
            have hReady := stepPciDevicePopSplit_popped_ready pciCfg pol ds qIdx aIdx aHead dD iD req hQSome hPop2
            exact False.elim (hNotDef (by simp [hReady, hCanFalse]))
          | _ => cases hDef
        | deferred =>
          have hPop2 : (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).2 = .deferred := by
            rw [hPop]
          exact False.elim (stepPciDevicePopSplit_ne_deferred _ _ _ _ _ _ _ _ hPop2)
        | _ => cases hDef
    | popPacked qIdx dD iD =>
      simp only [stepPciDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · exact absurd (PciDeviceStepResult.queueStep.inj hDef) (stepPciDevicePopPacked_ne_deferred _ _ _ _ _ _)
    | completePacked qIdx bufferId =>
      exact (stepPciDeviceCompletePacked_deferred_eq proto pciCfg pol ds qIdx bufferId
        (PciDeviceStepResult.queueStep.inj hDef)).1
    | checkPackedNotify qIdx m eO =>
      exact absurd (PciDeviceStepResult.queueStep.inj hDef) (classifyNotifyBridgeOutcome_ne_deferred _)
    | servePacked qIdx dD iD m eO =>
      simp only [stepPciDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · rename_i hNotDef
        rcases hPop : stepPciDevicePopPacked pciCfg pol ds qIdx dD iD with ⟨ds1, popOut⟩
        simp only [hPop] at hDef
        cases popOut with
        | poppedPacked req =>
          rcases hComp : stepPciDeviceCompletePacked proto pciCfg pol ds1 qIdx req.bufferId with ⟨ds2, compOut⟩
          simp only [hComp] at hDef
          cases compOut with
          | completedPacked bid written usedIdx =>
            rcases hN : stepPciDeviceCheckPackedNotify pciCfg pol ds2 qIdx m eO with ⟨ds3, notifOut⟩
            simp only [hN] at hDef
            cases notifOut <;> cases hDef
          | deferred =>
            have hComp2 : (stepPciDeviceCompletePacked proto pciCfg pol ds1 qIdx req.bufferId).2 = .deferred := by
              rw [hComp]
            have hCanFalse := (stepPciDeviceCompletePacked_deferred_eq proto pciCfg pol ds1 qIdx req.bufferId hComp2).2
            have hDs1Eq : ds1 = (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).1 := by
              rw [hPop]
            rw [hDs1Eq] at hCanFalse
            have hPop2 : (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).2 = .poppedPacked req := by
              rw [hPop]
            have hQSome : ds.bridged.transport.queues[qIdx]?.isSome = true := by
              cases hQs : ds.bridged.transport.queues[qIdx]? with
              | some _ => rfl
              | none => simp [stepPciDevicePopPacked, hQs] at hPop2; split at hPop2 <;> cases hPop2
            have hDevEq : (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).1.devState = ds.devState := by
              unfold stepPciDevicePopPacked
              cases hQs : ds.bridged.transport.queues[qIdx]? with
              | none => simp [hQs] at hQSome
              | some _ => rfl
            rw [hDevEq] at hCanFalse
            have hReady := stepPciDevicePopPacked_popped_ready pciCfg pol ds qIdx dD iD req hQSome hPop2
            exact False.elim (hNotDef (by simp [hReady, hCanFalse]))
          | _ => cases hDef
        | deferred =>
          have hPop2 : (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).2 = .deferred := by
            rw [hPop]
          exact False.elim (stepPciDevicePopPacked_ne_deferred _ _ _ _ _ _ hPop2)
        | _ => cases hDef

private theorem stepMmioDeviceCompleteSplit_deferred_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16)
    (hDef : (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).2 = .deferred) :
    (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 = ds ∧
    proto.canStart ds.devState qIdx = false := by
  unfold stepMmioDeviceCompleteSplit at hDef ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDef; split at hDef <;> cases hDef
  | some q =>
    simp only [hQ] at hDef ⊢
    split at hDef
    · split at hDef <;> cases hDef
    · rename_i hCan
      simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hDef
      | some aq =>
        simp only [hAq] at hDef ⊢
        cases aq with
        | packed _ => simp at hDef
        | split st =>
          dsimp only at hDef ⊢
          split at hDef
          · cases hDef
          · rename_i hNr
            simp only [hNr]
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hDef
              cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
              | _ => simp only [hOp] at hDef; cases hDef
            | some req =>
              simp only [hReq] at hDef ⊢
              split at hDef
              · cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
                | _ => simp only [hOp] at hDef; cases hDef
              · rename_i hOrd
                simp only [hOrd]
                cases hEx : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ =>
                  exact ⟨rfl, (execDeviceProtocolChain_deferred_inv proto ds.devState _ ds.mem _ qIdx req.readable req.writable hEx).2.2⟩
                | faulted _ _ _ => simp [hEx] at hDef
                | completed _ _ usedLen =>
                  simp only [hEx] at hDef
                  cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))).2 with
                  | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
                  | _ => simp only [hOp] at hDef; cases hDef

private theorem stepMmioDeviceCompletePacked_deferred_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hDef : (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).2 = .deferred) :
    (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 = ds ∧
    proto.canStart ds.devState qIdx = false := by
  unfold stepMmioDeviceCompletePacked at hDef ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDef; split at hDef <;> cases hDef
  | some q =>
    simp only [hQ] at hDef ⊢
    split at hDef
    · split at hDef <;> cases hDef
    · rename_i hCan
      simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hDef
      | some aq =>
        simp only [hAq] at hDef ⊢
        cases aq with
        | split _ => simp at hDef
        | packed st =>
          dsimp only at hDef ⊢
          split at hDef
          · cases hDef
          · rename_i hNr
            simp only [hNr]
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hDef
              cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
              | _ => simp only [hOp] at hDef; cases hDef
            | some req =>
              simp only [hReq] at hDef ⊢
              split at hDef
              · cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
                | _ => simp only [hOp] at hDef; cases hDef
              · rename_i hOrd
                simp only [hOrd]
                cases hEx : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ =>
                  exact ⟨rfl, (execDeviceProtocolChain_deferred_inv proto ds.devState _ ds.mem _ qIdx req.readable req.writable hEx).2.2⟩
                | faulted _ _ _ => simp [hEx] at hDef
                | completed _ _ usedLen =>
                  simp only [hEx] at hDef
                  cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))).2 with
                  | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
                  | _ => simp only [hOp] at hDef; cases hDef

private theorem stepMmioDevicePopSplit_popped_ready {σ : Type}
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (qIdx : Nat) (aIdx aHead : BitVec 16) (dD iD : List (Nat × SplitDesc))
    (req : SplitInFlightReq)
    (hPop : (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dD iD).2 = .poppedSplit req) :
    isMmioQueueReadyForPop ds qIdx false = true := by
  unfold stepMmioDevicePopSplit stepMmioBridgedQueueOp at hPop
  unfold isMmioQueueReadyForPop
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQs] at hPop
    repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
  | some q =>
    simp only [hQs, Bool.false_eq_true, ↓reduceIte] at hPop ⊢
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.popAvail aIdx aHead dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [hCan, Bool.not_false, ↓reduceIte] at hPop
      repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.split (.popAvail 0 0 [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
      | some aq =>
        cases aq with
        | packed _ => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
        | split st =>
          simp only [hCan, hAq, Bool.not_false, Bool.true_and] at hPop ⊢
          cases hNr : st.needsReset with
          | false => rfl
          | true =>
            have hHalt : stepSplitQueue pol cfg.ram st (.popAvail aIdx aHead dD iD) = (st, .haltedNeedsReset) := by
              unfold stepSplitQueue; simp [hNr]
            simp [hHalt, classifyPopBridgeOutcome] at hPop

private theorem stepMmioDevicePopPacked_popped_ready {σ : Type}
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (qIdx : Nat) (dD iD : List (Nat × PackedDesc))
    (req : PackedInFlightReq)
    (hPop : (stepMmioDevicePopPacked cfg pol ds qIdx dD iD).2 = .poppedPacked req) :
    isMmioQueueReadyForPop ds qIdx true = true := by
  unfold stepMmioDevicePopPacked stepMmioBridgedQueueOp at hPop
  unfold isMmioQueueReadyForPop
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQs] at hPop
    repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
  | some q =>
    simp only [hQs, ↓reduceIte] at hPop ⊢
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q (.packed (.popAvail dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [hCan, Bool.not_false, ↓reduceIte] at hPop
      repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.packed (.popAvail [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
      | some aq =>
        cases aq with
        | split _ => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
        | packed st =>
          simp only [hCan, hAq] at hPop ⊢
          cases hNr : st.needsReset with
          | false => rfl
          | true =>
            have hHalt : stepPackedQueue pol cfg.ram st (.popAvail dD iD) = (st, .haltedNeedsReset) := by
              unfold stepPackedQueue; simp [hNr]
            simp [hHalt, classifyPopBridgeOutcome] at hPop

/-- **Universal MMIO Deferral No-Op Theorem (§2.7, §2.8, §4.2, §5)**:
    whenever any MMIO step yields `.queueStep .deferred`, the entire `MmioDeviceState`
    (`bridged`, `mem`, and `devState`) is completely unchanged. -/
@[oasis_helper] theorem T_device_mmio_step_deferred_preserves_all {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction)
    (hDef : (stepMmioDevice profile proto mmioCfg pol ds act).2 = .queueStep .deferred) :
    (stepMmioDevice profile proto mmioCfg pol ds act).1 = ds := by
  cases act with
  | transport tAct memAvailIdx =>
    exfalso
    simp only [stepMmioDevice] at hDef
    rcases tAct with op | op <;> cases op
    case driver.writeReg offset width val =>
      dsimp only at hDef
      by_cases hCfgOff : mmioRegisterLayout.size ≤ offset
      · simp only [hCfgOff, ↓reduceIte] at hDef
        cases hCW : proto.onEvent (.configWrite mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
            (offset - mmioRegisterLayout.size) width val) ds.devState with
        | delegateTransport =>
          simp only [hCW, Bool.false_eq_true, ↓reduceIte] at hDef
          split at hDef <;> cases hDef
        | handled _ newBytes? =>
          simp only [hCW] at hDef
          cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
            simp only [hPh, Bool.false_eq_true, ↓reduceIte] at hDef
          · cases hG : (!profile.hasConfigSpace ||
                !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [hG, Bool.false_eq_true, ↓reduceIte] at hDef
            · cases newBytes? with
              | none =>
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
                  simp [hS] at hDef
              | some bs =>
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
                  simp only [hS, Bool.false_eq_true, ↓reduceIte] at hDef
                · cases hL : (bs.length != ds.bridged.transport.configSpace.deviceConfig.length) <;>
                    simp [hL] at hDef
                · cases hDef
            · cases hDef
          · cases hDef
        | rejectReadOnly | rejectNotAllowed =>
          simp only [hCW] at hDef
          cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
            simp only [hPh, Bool.false_eq_true, ↓reduceIte] at hDef
          · cases hG : (!profile.hasConfigSpace ||
                !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp [hG] at hDef
          · cases hDef
      · simp only [hCfgOff, Bool.false_eq_true, ↓reduceIte] at hDef
        split at hDef <;> cases hDef
    case device.updateConfig offset newBytes =>
      dsimp only at hDef; split at hDef <;> cases hDef
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hDef; cases hDef
  | queue qAct =>
    simp only [stepMmioDevice] at hDef ⊢
    cases qAct with
    | popSplit qIdx aIdx aHead dD iD =>
      simp only [stepMmioDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · exact absurd (MmioDeviceStepResult.queueStep.inj hDef) (classifyPopBridgeOutcome_ne_deferred _)
    | completeSplit qIdx headIdx =>
      exact (stepMmioDeviceCompleteSplit_deferred_eq proto mmioCfg pol ds qIdx headIdx
        (MmioDeviceStepResult.queueStep.inj hDef)).1
    | checkSplitNotify qIdx aF uE =>
      exact absurd (MmioDeviceStepResult.queueStep.inj hDef) (classifyNotifyBridgeOutcome_ne_deferred _)
    | serveSplit qIdx aIdx aHead dD iD aF uE =>
      simp only [stepMmioDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · rename_i hNotDef
        rcases hPop : stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD with ⟨ds1, popOut⟩
        simp only [hPop] at hDef
        cases popOut with
        | poppedSplit req =>
          rcases hComp : stepMmioDeviceCompleteSplit proto mmioCfg pol ds1 qIdx req.headIdx with ⟨ds2, compOut⟩
          simp only [hComp] at hDef
          cases compOut with
          | completedSplit elem usedLen =>
            rcases hN : stepMmioDeviceCheckSplitNotify mmioCfg pol ds2 qIdx aF uE with ⟨ds3, notifOut⟩
            simp only [hN] at hDef
            cases notifOut <;> cases hDef
          | deferred =>
            have hComp2 : (stepMmioDeviceCompleteSplit proto mmioCfg pol ds1 qIdx req.headIdx).2 = .deferred := by
              rw [hComp]
            have hCanFalse := (stepMmioDeviceCompleteSplit_deferred_eq proto mmioCfg pol ds1 qIdx req.headIdx hComp2).2
            have hDs1Eq : ds1 = (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD).1 := by
              rw [hPop]
            rw [hDs1Eq] at hCanFalse
            simp only [stepMmioDevicePopSplit] at hCanFalse
            have hPop2 : (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD).2 = .poppedSplit req := by
              rw [hPop]
            have hReady := stepMmioDevicePopSplit_popped_ready mmioCfg pol ds qIdx aIdx aHead dD iD req hPop2
            exact False.elim (hNotDef (by simp [hReady, hCanFalse]))
          | _ => cases hDef
        | deferred =>
          have hPop2 : (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD).2 = .deferred := by
            rw [hPop]
          exact False.elim (classifyPopBridgeOutcome_ne_deferred _ hPop2)
        | _ => cases hDef
    | popPacked qIdx dD iD =>
      simp only [stepMmioDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · exact absurd (MmioDeviceStepResult.queueStep.inj hDef) (classifyPopBridgeOutcome_ne_deferred _)
    | completePacked qIdx bufferId =>
      exact (stepMmioDeviceCompletePacked_deferred_eq proto mmioCfg pol ds qIdx bufferId
        (MmioDeviceStepResult.queueStep.inj hDef)).1
    | checkPackedNotify qIdx m eO =>
      exact absurd (MmioDeviceStepResult.queueStep.inj hDef) (classifyNotifyBridgeOutcome_ne_deferred _)
    | servePacked qIdx dD iD m eO =>
      simp only [stepMmioDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · rename_i hNotDef
        rcases hPop : stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD with ⟨ds1, popOut⟩
        simp only [hPop] at hDef
        cases popOut with
        | poppedPacked req =>
          rcases hComp : stepMmioDeviceCompletePacked proto mmioCfg pol ds1 qIdx req.bufferId with ⟨ds2, compOut⟩
          simp only [hComp] at hDef
          cases compOut with
          | completedPacked bid written usedIdx =>
            rcases hN : stepMmioDeviceCheckPackedNotify mmioCfg pol ds2 qIdx m eO with ⟨ds3, notifOut⟩
            simp only [hN] at hDef
            cases notifOut <;> cases hDef
          | deferred =>
            have hComp2 : (stepMmioDeviceCompletePacked proto mmioCfg pol ds1 qIdx req.bufferId).2 = .deferred := by
              rw [hComp]
            have hCanFalse := (stepMmioDeviceCompletePacked_deferred_eq proto mmioCfg pol ds1 qIdx req.bufferId hComp2).2
            have hDs1Eq : ds1 = (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD).1 := by
              rw [hPop]
            rw [hDs1Eq] at hCanFalse
            simp only [stepMmioDevicePopPacked] at hCanFalse
            have hPop2 : (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD).2 = .poppedPacked req := by
              rw [hPop]
            have hReady := stepMmioDevicePopPacked_popped_ready mmioCfg pol ds qIdx dD iD req hPop2
            exact False.elim (hNotDef (by simp [hReady, hCanFalse]))
          | _ => cases hDef
        | deferred =>
          have hPop2 : (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD).2 = .deferred := by
            rw [hPop]
          exact False.elim (classifyPopBridgeOutcome_ne_deferred _ hPop2)
        | _ => cases hDef

/-- **Universal PCI Split Completion Contract Refinement (§2.7.8, §4.1, §5)**:
    every completed Split request on a certified PCI device satisfies `C.Allowed` on the in-flight
    request's `ChainRequest` and leaves all guest bytes outside `(flatRanges req.writable).take usedLen`
    unmodified. -/
@[oasis_helper] theorem T_device_pci_completeSplit_allowed {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat) (headIdx : BitVec 16)
    (hInv : DevicePciInv C cfg pciCfg ds)
    {elem : UsedElem} {usedLen : Nat}
    (hComp : (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.queue (.completeSplit qIdx headIdx))).2 =
      .queueStep (.completedSplit elem usedLen)) :
    let ds' := (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.queue (.completeSplit qIdx headIdx))).1
    ∃ req : SplitInFlightReq,
      lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx = some req ∧
      C.Allowed cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩
        (.completed ds'.devState ds'.mem usedLen) ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hInv.1).2.1
  have hCInv := hInv.2.2.1
  simp only [stepPciDevice, stepPciDeviceQueue] at hComp ⊢
  have hC : (stepPciDeviceCompleteSplit (d.protocol cfg) pciCfg pol ds qIdx headIdx).2 =
      .completedSplit elem usedLen := PciDeviceStepResult.queueStep.inj hComp
  unfold stepPciDeviceCompleteSplit at hC ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hQ] at hC; split at hC <;> cases hC
  | some q =>
    simp only [hQ] at hC ⊢
    split at hC
    · split at hC <;> cases hC
    · rename_i hCan; simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hC
      | some aq =>
        simp only [hAq] at hC ⊢
        cases aq with
        | packed _ => simp at hC
        | split st =>
          dsimp only at hC ⊢
          split at hC
          · cases hC
          · rename_i hNr; simp only [hNr]
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hC
              cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ => simp only [hOp] at hC; cases sp <;> cases hC
              | _ => simp only [hOp] at hC; cases hC
            | some req =>
              simp only [hReq] at hC ⊢
              split at hC
              · cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ => simp only [hOp] at hC; cases sp <;> cases hC
                | _ => simp only [hOp] at hC; cases hC
              · rename_i hOrd; simp only [hOrd]
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => simp [hEx] at hC
                | faulted _ _ _ => simp [hEx] at hC
                | completed devState' mem' uLen =>
                  simp only [hEx] at hC ⊢
                  cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx uLen))).2 with
                  | splitStep sp _ _ _ =>
                    cases sp with
                    | completed e' _ =>
                      simp only [hOp] at hC ⊢
                      cases hC
                      refine ⟨req, rfl, ?_, ?_⟩
                      · have hA := hCert.refines cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩ hCfg hCInv
                        simpa [ChainRequest.run, hEx] using hA
                      · exact (execDeviceProtocolChain_writes_confined (d.protocol cfg)
                          ds.devState devState' ds.mem mem' qIdx req.readable req.writable usedLen hEx).1
                    | _ => simp [hOp] at hC
                  | _ => simp [hOp] at hC

/-- **Universal PCI Packed Completion Contract Refinement (§2.8.4, §4.1, §5)**:
    every completed Packed request on a certified PCI device satisfies `C.Allowed` on the in-flight
    request's `ChainRequest` and leaves all guest bytes outside `(flatRanges req.writable).take usedLen`
    unmodified. -/
@[oasis_helper] theorem T_device_pci_completePacked_allowed {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat) (bufferId : Nat)
    (hInv : DevicePciInv C cfg pciCfg ds)
    {bid usedLen : Nat} {usedIdx : PackedIndex}
    (hComp : (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.queue (.completePacked qIdx bufferId))).2 =
      .queueStep (.completedPacked bid usedLen usedIdx)) :
    let ds' := (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.queue (.completePacked qIdx bufferId))).1
    ∃ req : PackedInFlightReq,
      lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId = some req ∧
      C.Allowed cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩
        (.completed ds'.devState ds'.mem usedLen) ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hInv.1).2.1
  have hCInv := hInv.2.2.1
  simp only [stepPciDevice, stepPciDeviceQueue] at hComp ⊢
  have hC : (stepPciDeviceCompletePacked (d.protocol cfg) pciCfg pol ds qIdx bufferId).2 =
      .completedPacked bid usedLen usedIdx := PciDeviceStepResult.queueStep.inj hComp
  unfold stepPciDeviceCompletePacked at hC ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hQ] at hC; split at hC <;> cases hC
  | some q =>
    simp only [hQ] at hC ⊢
    split at hC
    · split at hC <;> cases hC
    · rename_i hCan; simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hC
      | some aq =>
        simp only [hAq] at hC ⊢
        cases aq with
        | split _ => simp at hC
        | packed st =>
          dsimp only at hC ⊢
          split at hC
          · cases hC
          · rename_i hNr; simp only [hNr]
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hC
              cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ => simp only [hOp] at hC; cases pk <;> cases hC
              | _ => simp only [hOp] at hC; cases hC
            | some req =>
              simp only [hReq] at hC ⊢
              split at hC
              · cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ => simp only [hOp] at hC; cases pk <;> cases hC
                | _ => simp only [hOp] at hC; cases hC
              · rename_i hOrd; simp only [hOrd]
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => simp [hEx] at hC
                | faulted _ _ _ => simp [hEx] at hC
                | completed devState' mem' uLen =>
                  simp only [hEx] at hC ⊢
                  cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId uLen))).2 with
                  | packedStep pk _ _ _ =>
                    cases pk with
                    | completed b' w' u' =>
                      simp only [hOp] at hC ⊢
                      cases hC
                      have hW : usedLen = uLen := by
                        have hCanU : canStepBridgedQueue ds.bridged.transport.status q
                            (.packed (.completeUsed bufferId uLen)) ds.bridged.transport.suspendTransition = true := by
                          have hCanT : canStepBridgedQueue ds.bridged.transport.status q
                              (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition = true := by
                            cases hC0 : canStepBridgedQueue ds.bridged.transport.status q
                                (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition <;> simp_all
                          simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCanT
                        unfold stepPciBridgedQueueOp at hOp
                        simp only [lookupPciQueue?_of_queues pciCfg _ hQ, hCanU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAq] at hOp
                        unfold stepPackedQueue at hOp
                        simp only [hNr] at hOp
                        cases hF : st.inFlight.find? (fun r => r.bufferId == bufferId) with
                        | none => simp [hF] at hOp
                        | some r =>
                          simp only [hF] at hOp
                          split at hOp
                          · cases hOp
                          · split at hOp
                            · cases hOp
                            · split at hOp
                              · cases hOp
                              · cases hOp; rfl
                      subst hW
                      refine ⟨req, rfl, ?_, ?_⟩
                      · have hA := hCert.refines cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩ hCfg hCInv
                        simpa [ChainRequest.run, hEx] using hA
                      · exact (execDeviceProtocolChain_writes_confined (d.protocol cfg)
                          ds.devState devState' ds.mem mem' qIdx req.readable req.writable usedLen hEx).1
                    | _ => simp [hOp] at hC
                  | _ => simp [hOp] at hC

/-- **Universal MMIO Split Completion Contract Refinement (§2.7.8, §4.2, §5)**. -/
@[oasis_helper] theorem T_device_mmio_completeSplit_allowed {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat) (headIdx : BitVec 16)
    (hInv : DeviceMmioInv C cfg mmioCfg ds)
    {elem : UsedElem} {usedLen : Nat}
    (hComp : (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.queue (.completeSplit qIdx headIdx))).2 =
      .queueStep (.completedSplit elem usedLen)) :
    let ds' := (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.queue (.completeSplit qIdx headIdx))).1
    ∃ req : SplitInFlightReq,
      lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx = some req ∧
      C.Allowed cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩
        (.completed ds'.devState ds'.mem usedLen) ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hInv.1).2.1
  have hCInv := hInv.2.2.1
  simp only [stepMmioDevice, stepMmioDeviceQueue] at hComp ⊢
  have hC : (stepMmioDeviceCompleteSplit (d.protocol cfg) mmioCfg pol ds qIdx headIdx).2 =
      .completedSplit elem usedLen := MmioDeviceStepResult.queueStep.inj hComp
  unfold stepMmioDeviceCompleteSplit at hC ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hQ] at hC; split at hC <;> cases hC
  | some q =>
    simp only [hQ] at hC ⊢
    split at hC
    · split at hC <;> cases hC
    · rename_i hCan; simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hC
      | some aq =>
        simp only [hAq] at hC ⊢
        cases aq with
        | packed _ => simp at hC
        | split st =>
          dsimp only at hC ⊢
          split at hC
          · cases hC
          · rename_i hNr; simp only [hNr]
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hC
              cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ => simp only [hOp] at hC; cases sp <;> cases hC
              | _ => simp only [hOp] at hC; cases hC
            | some req =>
              simp only [hReq] at hC ⊢
              split at hC
              · cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ => simp only [hOp] at hC; cases sp <;> cases hC
                | _ => simp only [hOp] at hC; cases hC
              · rename_i hOrd; simp only [hOrd]
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => simp [hEx] at hC
                | faulted _ _ _ => simp [hEx] at hC
                | completed devState' mem' uLen =>
                  simp only [hEx] at hC ⊢
                  cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx uLen))).2 with
                  | splitStep sp _ _ _ =>
                    cases sp with
                    | completed e' _ =>
                      simp only [hOp] at hC ⊢
                      cases hC
                      refine ⟨req, rfl, ?_, ?_⟩
                      · have hA := hCert.refines cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩ hCfg hCInv
                        simpa [ChainRequest.run, hEx] using hA
                      · exact (execDeviceProtocolChain_writes_confined (d.protocol cfg)
                          ds.devState devState' ds.mem mem' qIdx req.readable req.writable usedLen hEx).1
                    | _ => simp [hOp] at hC
                  | _ => simp [hOp] at hC

/-- **Universal MMIO Packed Completion Contract Refinement (§2.8.4, §4.2, §5)**. -/
@[oasis_helper] theorem T_device_mmio_completePacked_allowed {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat) (bufferId : Nat)
    (hInv : DeviceMmioInv C cfg mmioCfg ds)
    {bid usedLen : Nat} {usedIdx : PackedIndex}
    (hComp : (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.queue (.completePacked qIdx bufferId))).2 =
      .queueStep (.completedPacked bid usedLen usedIdx)) :
    let ds' := (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.queue (.completePacked qIdx bufferId))).1
    ∃ req : PackedInFlightReq,
      lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId = some req ∧
      C.Allowed cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩
        (.completed ds'.devState ds'.mem usedLen) ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hInv.1).2.1
  have hCInv := hInv.2.2.1
  simp only [stepMmioDevice, stepMmioDeviceQueue] at hComp ⊢
  have hC : (stepMmioDeviceCompletePacked (d.protocol cfg) mmioCfg pol ds qIdx bufferId).2 =
      .completedPacked bid usedLen usedIdx := MmioDeviceStepResult.queueStep.inj hComp
  unfold stepMmioDeviceCompletePacked at hC ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hQ] at hC; split at hC <;> cases hC
  | some q =>
    simp only [hQ] at hC ⊢
    split at hC
    · split at hC <;> cases hC
    · rename_i hCan; simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hC
      | some aq =>
        simp only [hAq] at hC ⊢
        cases aq with
        | split _ => simp at hC
        | packed st =>
          dsimp only at hC ⊢
          split at hC
          · cases hC
          · rename_i hNr; simp only [hNr]
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hC
              cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ => simp only [hOp] at hC; cases pk <;> cases hC
              | _ => simp only [hOp] at hC; cases hC
            | some req =>
              simp only [hReq] at hC ⊢
              split at hC
              · cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ => simp only [hOp] at hC; cases pk <;> cases hC
                | _ => simp only [hOp] at hC; cases hC
              · rename_i hOrd; simp only [hOrd]
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => simp [hEx] at hC
                | faulted _ _ _ => simp [hEx] at hC
                | completed devState' mem' uLen =>
                  simp only [hEx] at hC ⊢
                  cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId uLen))).2 with
                  | packedStep pk _ _ _ =>
                    cases pk with
                    | completed b' w' u' =>
                      simp only [hOp] at hC ⊢
                      cases hC
                      have hW : usedLen = uLen := by
                        have hCanU : canStepBridgedQueue ds.bridged.transport.status q
                            (.packed (.completeUsed bufferId uLen)) ds.bridged.transport.suspendTransition = true := by
                          have hCanT : canStepBridgedQueue ds.bridged.transport.status q
                              (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition = true := by
                            cases hC0 : canStepBridgedQueue ds.bridged.transport.status q
                                (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition <;> simp_all
                          simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCanT
                        unfold stepMmioBridgedQueueOp at hOp
                        simp only [hQ, hCanU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAq] at hOp
                        unfold stepPackedQueue at hOp
                        simp only [hNr] at hOp
                        cases hF : st.inFlight.find? (fun r => r.bufferId == bufferId) with
                        | none => simp [hF] at hOp
                        | some r =>
                          simp only [hF] at hOp
                          split at hOp
                          · cases hOp
                          · split at hOp
                            · cases hOp
                            · split at hOp
                              · cases hOp
                              · cases hOp; rfl
                      subst hW
                      refine ⟨req, rfl, ?_, ?_⟩
                      · have hA := hCert.refines cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩ hCfg hCInv
                        simpa [ChainRequest.run, hEx] using hA
                      · exact (execDeviceProtocolChain_writes_confined (d.protocol cfg)
                          ds.devState devState' ds.mem mem' qIdx req.readable req.writable usedLen hEx).1
                    | _ => simp [hOp] at hC
                  | _ => simp [hOp] at hC

/-- **Universal PCI Full Reset Soundness (§2.4, §2.5, §4.1.4.3.1)**:
    writing `0` to PCI `device_status` wipes all active queues, restores `initConfigBytes` of
    exact length `pciCfg.configSpaceSize`, invokes `.reset`, preserves `C.Inv`, and preserves `mem`. -/
@[oasis_helper] theorem T_device_pci_reset_sound {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat)
    (hInv : DevicePciInv C cfg pciCfg ds) :
    let res := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.transport (.driver (.writeCommonField .deviceStatus 0)))
    res.1.bridged.transport.status = 0 ∧
    res.1.bridged.activeQueues = [] ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    res.1.bridged.transport.configSpace.deviceConfig = (d.protocol cfg).initConfigBytes pciCfg.configSpaceSize ∧
    res.1.bridged.transport.configSpace.deviceConfig.length = pciCfg.configSpaceSize ∧
    res.1.devState = (d.protocol cfg).onEvent .reset ds.devState ∧
    C.Inv cfg res.1.devState ∧
    res.1.mem = ds.mem := by
  have hBase := T_pciDevice_reset_wipes_queues_and_resets_dev d.profile (d.protocol cfg) pciCfg pol ds qIdx
  rcases deviceSpec_pciConfigValid_parts hCert hInv.1 with ⟨hProf, hCfg, _⟩
  have hProfProp := (DeviceProfile.pciConfigValid_iff d.profile pciCfg).mp hProf
  have hBytes : (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.transport (.driver (.writeCommonField .deviceStatus 0)))).1.bridged.transport.configSpace.deviceConfig =
      (d.protocol cfg).initConfigBytes pciCfg.configSpaceSize := by
    have hT := (T_pci_reset_complete pciCfg ds.bridged.transport).1
    have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
    unfold stepPciDevice stepPciBridged
    simp only [pciCommonAccess, hT, hNe, beq_self_eq_true, Bool.and_self,
      Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    split
    · rename_i hEq; exact (beq_iff_eq.mp hEq).symm
    · rfl
  have hLen := hCert.initConfigBytes_length cfg pciCfg.configSpaceSize hCfg
    hProfProp.config_min_size hProfProp.no_extra_config
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBytes, by rw [hBytes]; exact hLen, hBase.2.2.2.1,
    by rw [hBase.2.2.2.1]; exact (hCert.reset_sound cfg ds.devState hCfg hInv.2.2.1).1, hBase.2.2.2.2⟩

/-- **Universal MMIO Full Reset Soundness (§2.4, §2.5, §4.2.2.1)**:
    writing `0` to MMIO `Status` wipes all active queues, restores `initConfigBytes` of
    exact length `mmioCfg.configSpaceSize`, invokes `.reset`, preserves `C.Inv`, and preserves `mem`. -/
@[oasis_helper] theorem T_device_mmio_reset_sound {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat)
    (hInv : DeviceMmioInv C cfg mmioCfg ds) :
    let res := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 0)))
    res.1.bridged.transport.status = 0 ∧
    res.1.bridged.activeQueues = [] ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    res.1.bridged.transport.configSpace.deviceConfig = (d.protocol cfg).initConfigBytes mmioCfg.configSpaceSize ∧
    res.1.bridged.transport.configSpace.deviceConfig.length = mmioCfg.configSpaceSize ∧
    res.1.devState = (d.protocol cfg).onEvent .reset ds.devState ∧
    C.Inv cfg res.1.devState ∧
    res.1.mem = ds.mem := by
  rcases deviceSpec_mmioConfigValid_parts hCert hInv.1 with ⟨hProf, hCfg, _⟩
  have hProfProp := (DeviceProfile.mmioConfigValid_iff d.profile mmioCfg).mp hProf
  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
    intro hEq
    apply hProfProp.valid_device_id
    rw [← hProfProp.device_id_match, hEq]
    rfl
  have hBase := T_mmioDevice_reset_wipes_queues_and_resets_dev d.profile (d.protocol cfg) mmioCfg pol ds qIdx hDevNe
  have hBytes : (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.transport (.driver (.writeReg (mmioOffset .status) 4 0)))).1.bridged.transport.configSpace.deviceConfig =
      (d.protocol cfg).initConfigBytes mmioCfg.configSpaceSize := by
    have hT := (T_mmio_reset_complete mmioCfg ds.bridged.transport hDevNe).1
    have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
    have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
    unfold stepMmioDevice stepMmioBridged
    simp only [hNotCfg, hT, hNe, Nat.zero_mod, beq_self_eq_true,
      Bool.and_self, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    split
    · rename_i hEq; exact (beq_iff_eq.mp hEq).symm
    · rfl
  have hLen := hCert.initConfigBytes_length cfg mmioCfg.configSpaceSize hCfg
    hProfProp.config_min_size hProfProp.no_extra_config
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBytes, by rw [hBytes]; exact hLen, hBase.2.2.2.1,
    by rw [hBase.2.2.2.1]; exact (hCert.reset_sound cfg ds.devState hCfg hInv.2.2.1).1, hBase.2.2.2.2⟩

/-- **Universal PCI Per-Queue Reset Isolation (§2.6.1, §4.1.4.3.1)**. -/
@[oasis_helper] theorem T_device_pci_ring_reset_isolates_siblings {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (_hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let res := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.transport (.device (.completeQueueReset qIdx)))
    lookupActiveQueue res.1.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue res.1.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.devState = (d.protocol cfg).onEvent (.queueReset qIdx) ds.devState ∧
    res.1.mem = ds.mem :=
  T_pciDevice_ring_reset_wipes_inflight_and_isolates_siblings d.profile (d.protocol cfg) pciCfg pol ds qIdx hCanRst hq hRst

/-- **Universal MMIO Per-Queue Reset Isolation (§2.6.1, §4.2.2.1)**. -/
@[oasis_helper] theorem T_device_mmio_ring_reset_isolates_siblings {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (_hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let res := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.transport (.device (.completeQueueReset qIdx)))
    lookupActiveQueue res.1.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue res.1.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.devState = (d.protocol cfg).onEvent (.queueReset qIdx) ds.devState ∧
    res.1.mem = ds.mem :=
  T_mmioDevice_ring_reset_wipes_inflight_and_isolates_siblings d.profile (d.protocol cfg) mmioCfg pol ds qIdx hCanRst hq hRst

/-- **Universal PCI Pre-`DRIVER_OK` / Non-Live Queue Gating (§2.1, §3.1.1, §4.1)**. -/
@[oasis_helper] theorem T_device_pci_pre_driver_ok_blocked {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (_hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNotDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let res := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.queue qAct)
    res.1.bridged = ds.bridged ∧ res.1.mem = ds.mem ∧ res.1.devState = ds.devState ∧
    res.2 = .queueStep .blockedNotOperational :=
  T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged d.profile (d.protocol cfg) pciCfg pol ds qAct hNotLive hNotDrain

/-- **Universal MMIO Pre-`DRIVER_OK` / Non-Live Queue Gating (§2.1, §3.1.1, §4.2)**. -/
@[oasis_helper] theorem T_device_mmio_pre_driver_ok_blocked {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (_hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNotDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let res := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.queue qAct)
    res.1.bridged = ds.bridged ∧ res.1.mem = ds.mem ∧ res.1.devState = ds.devState ∧
    res.2 = .queueStep .blockedNotOperational :=
  T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged d.profile (d.protocol cfg) mmioCfg pol ds qAct hNotLive hNotDrain

/-- **Universal PCI Suspended Config-Write Rejection (§3.4.1, §4.1)**:
    while `VIRTIO_STATUS_SUSPEND` is set, EVERY driver write to PCI device-specific configuration
    space is rejected and leaves `ds` (`bridged`, `mem`, and `devState`) completely unchanged,
    regardless of how `.configWrite` is implemented. -/
@[oasis_helper] theorem T_device_pci_config_write_suspended_rejected {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (offset width val : Nat)
    (hSusp : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true) :
    let res := stepPciDevice profile proto pciCfg pol ds (.transport (.driver (.writeDeviceConfig offset width val)))
    res.1 = ds ∧
    ∃ err, res.2 = .transportStep (.rejected err ds.bridged.transport) none := by
  have hCant : canWriteConfigSpace ds.bridged.transport.status = false := by
    unfold canWriteConfigSpace; simp [hSusp]
  dsimp only
  unfold stepPciDevice
  cases hCW : proto.onEvent (.configWrite pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
      ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
  | delegateTransport =>
    simp [hCW, stepPciBridged, stepPci, hCant]
  | handled _ newBytes? =>
    simp only [hCW]
    cases (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases newBytes? <;> simp [hSusp]
    · simp
  | rejectReadOnly =>
    simp only [hCW]
    cases (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
      simp
  | rejectNotAllowed =>
    simp only [hCW]
    cases (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
      simp

/-- **Universal MMIO Suspended Config-Write Rejection (§3.4.1, §4.2)**:
    while `VIRTIO_STATUS_SUSPEND` is set, EVERY driver write to MMIO device-specific configuration
    space (`offset ≥ mmioRegisterLayout.size`) is rejected and leaves `ds` completely unchanged. -/
@[oasis_helper] theorem T_device_mmio_config_write_suspended_rejected {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (offset width val : Nat)
    (hCfgOff : mmioRegisterLayout.size ≤ offset)
    (hSusp : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true) :
    let res := stepMmioDevice profile proto mmioCfg pol ds (.transport (.driver (.writeReg offset width val)))
    res.1 = ds ∧
    ∃ err, res.2 = .transportStep (.rejected err ds.bridged.transport) none := by
  have hCant : canWriteConfigSpace ds.bridged.transport.status = false := by
    unfold canWriteConfigSpace; simp [hSusp]
  dsimp only
  unfold stepMmioDevice
  simp only [hCfgOff, ↓reduceIte]
  cases hCW : proto.onEvent (.configWrite mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
      ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
      (offset - mmioRegisterLayout.size) width val) ds.devState with
  | delegateTransport =>
    have hNotStatus : (offset == mmioOffset .status) = false := by
      apply beq_false_of_ne; simp only [mmioRegisterABI] at *; omega
    cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
      simp [hNotStatus, stepMmioBridged, stepMmio, stepMmioWrite, hCfgOff, hCant, hPh]
  | handled _ newBytes? =>
    cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases (!profile.hasConfigSpace ||
          !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · cases newBytes? <;> simp [hSusp]
      · simp
    · simp
  | rejectReadOnly =>
    cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases (!profile.hasConfigSpace ||
          !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
        simp
    · simp
  | rejectNotAllowed =>
    cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases (!profile.hasConfigSpace ||
          !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
        simp
    · simp

/-- **Universal PCI Zero-Config-Space Invariant (§2.5, §4.1)**:
    when `d.profile.hasConfigSpace = false`, the runtime rejects device configuration updates
    without mutating state. -/
@[oasis_helper] theorem T_device_pci_zero_config_space_invariant {Cfg St : Type}
    (d : DeviceSpec Cfg St)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St)
    (hNoCfg : d.profile.hasConfigSpace = false)
    (offset : Nat) (newBytes : List UInt8) :
    let res := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.transport (.device (.updateConfig offset newBytes)))
    res.1 = ds ∧
    res.2 = .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none := by
  unfold stepPciDevice
  simp [hNoCfg]

/-- **Universal MMIO Zero-Config-Space Invariant (§2.5, §4.2)**. -/
@[oasis_helper] theorem T_device_mmio_zero_config_space_invariant {Cfg St : Type}
    (d : DeviceSpec Cfg St)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St)
    (hNoCfg : d.profile.hasConfigSpace = false)
    (offset : Nat) (newBytes : List UInt8) :
    let res := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.transport (.device (.updateConfig offset newBytes)))
    res.1 = ds ∧
    res.2 = .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none := by
  unfold stepMmioDevice
  simp [hNoCfg]

/-- **Universal PCI `FEATURES_OK` Lock & Least-Privilege Queue Narrowing (§2.2, §3.1.1, §4.1, §5)**:
    upon successful `FEATURES_OK` from unlocked `STATUS_INIT_DRIVER`, features lock,
    `C.FeaturesLockedInv` is established on `.featuresLocked`, and every queue slot `i` has
    `maxSize = 0` when `queueAllowedAfterFeatures driverFeatures i = false` while allowed slots
    retain their exact pre-lock configuration. -/
@[oasis_helper] theorem T_device_pci_features_ok_locks_and_narrows {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St)
    (hInv : DevicePciInv C cfg pciCfg ds)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hUnl : ds.bridged.transport.featuresLocked = false)
    (hPO : d.profile.offeredFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap = true)
    (hPA : d.profile.acceptedFeaturesValid .pci pciCfg.offeredFeatures ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true)
    (hTO : deviceOfferedFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap = true)
    (hTA : driverAcceptedFeaturesValid .pci pciCfg.offeredFeatures ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true) :
    let res := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))
    res.1.bridged.transport.featuresLocked = true ∧
    res.1.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
    res.1.devState = (d.protocol cfg).onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState ∧
    C.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures res.1.devState ∧
    res.1.bridged.transport.queues =
      applyQueueFeatureMask ((d.protocol cfg).queueAllowedAfterFeatures ds.bridged.transport.driverFeatures)
        ds.bridged.transport.queues ∧
    res.1.mem = ds.mem := by
  have hBase := (T_pciDevice_features_ok_onFeaturesLocked d.profile (d.protocol cfg) pciCfg pol ds hSt).1
    hPO hPA hTO hTA
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hInv.1).2.1
  have hLockValid := DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid hPA
  have hFL := (hCert.lock_sound cfg .pci ds.bridged.transport.driverFeatures ds.devState hCfg hInv.2.2.1 hLockValid).2
  have hPres := stepPciBridged_featuresOk_preserves_queues pciCfg pol ds.bridged none hSt
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hBrOk : ∃ t', (stepPciBridged pciCfg pol ds.bridged
      (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) none).2.1 = .ok t' ∧
      (stepPciBridged pciCfg pol ds.bridged
        (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) none).1.transport.driverFeatures =
        ds.bridged.transport.driverFeatures := by
    unfold stepPciBridged stepPci stepPciWriteCommon
    simp only [pciCommonRegisterABI, hSt, hTO, hTA, Bool.and_self, hAdv, hNe0,
      Bool.false_eq_true, Bool.and_false, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  have hQueues : (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))).1.bridged.transport.queues =
      applyQueueFeatureMask ((d.protocol cfg).queueAllowedAfterFeatures ds.bridged.transport.driverFeatures)
        ds.bridged.transport.queues := by
    rcases hBrOk with ⟨t', hOk, hDF⟩
    unfold stepPciDevice
    simp only [pciCommonAccess, hSt, hUnl, hPO, hPA, hNe0, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_false, ↓reduceIte, hOk, hDF, hPres.1]
    split
    · rename_i hEq; dsimp only; rw [hPres.1]; exact (beq_iff_eq.mp hEq).symm
    · rfl
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, by rw [hBase.2.2.1]; exact hFL, hQueues, hBase.2.2.2⟩

/-- **Universal MMIO `FEATURES_OK` Lock & Least-Privilege Queue Narrowing (§2.2, §3.1.1, §4.2, §5)**. -/
@[oasis_helper] theorem T_device_mmio_features_ok_locks_and_narrows {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St)
    (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hUnl : ds.bridged.transport.featuresLocked = false)
    (hPO : d.profile.offeredFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps false = true)
    (hPA : d.profile.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures mmioCfg.featureDeps false = true)
    (hTO : deviceOfferedFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps = true)
    (hTA : driverAcceptedFeaturesValid .mmio mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures mmioCfg.featureDeps = true) :
    let res := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))
    res.1.bridged.transport.featuresLocked = true ∧
    res.1.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
    res.1.devState = (d.protocol cfg).onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState ∧
    C.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures res.1.devState ∧
    res.1.bridged.transport.queues =
      applyQueueFeatureMask ((d.protocol cfg).queueAllowedAfterFeatures ds.bridged.transport.driverFeatures)
        ds.bridged.transport.queues ∧
    res.1.mem = ds.mem := by
  rcases deviceSpec_mmioConfigValid_parts hCert hInv.1 with ⟨hProf, hCfg, _⟩
  have hProfProp := (DeviceProfile.mmioConfigValid_iff d.profile mmioCfg).mp hProf
  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
    intro hEq
    apply hProfProp.valid_device_id
    rw [← hProfProp.device_id_match, hEq]
    rfl
  have hBase := (T_mmioDevice_features_ok_onFeaturesLocked d.profile (d.protocol cfg) mmioCfg pol ds hDevNe hSt).1
    hPO hPA hTO hTA
  have hLockValid := DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid hPA
  have hFL := (hCert.lock_sound cfg .mmio ds.bridged.transport.driverFeatures ds.devState hCfg hInv.2.2.1 hLockValid).2
  have hMod : STATUS_INIT_FEATURES_OK.toNat % U32_MOD = STATUS_INIT_FEATURES_OK.toNat := by decide
  have hBv : (BitVec.ofNat 32 STATUS_INIT_FEATURES_OK.toNat).toNat = STATUS_INIT_FEATURES_OK.toNat := by decide
  have hPres := stepMmioBridged_featuresOk_preserves_queues mmioCfg pol ds.bridged none hSt hMod
  have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDevNe
  have hPhNe : (mmioCfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDevNe
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
  have hNotCfg112 : ¬ (mmioRegisterLayout.size ≤ 112) := by decide
  have hNotQ : isMmioQueueConfigOffset (mmioOffset .status) = false := by decide
  have hNotReady : (mmioOffset .status == mmioOffset .queueReady) = false := by decide
  have hNotNotif : (mmioOffset .status == mmioOffset .queueNotify) = false := by decide
  have hFokBit : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
  have hStep : stepMmio mmioCfg ds.bridged.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) =
      .ok { ds.bridged.transport with
        status := STATUS_INIT_FEATURES_OK
        featuresLocked := true
        activated := ds.bridged.transport.activated || statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK
        suspendTransition := .none } := by
    unfold stepMmio stepMmioWrite
    simp only [hPhF, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI, hBv, hSt, hTO, hTA, Bool.and_self]
    rw [hAdv]
    simp [hFokBit]
  have hBrOk : ∃ t', (stepMmioBridged mmioCfg pol ds.bridged
      (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) none).2.1 = .ok t' ∧
      (stepMmioBridged mmioCfg pol ds.bridged
        (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) none).1.transport.driverFeatures =
        ds.bridged.transport.driverFeatures := by
    unfold stepMmioBridged
    rw [hStep]
    simp [hMod, hNe0, hNotReady, hNotNotif, hNotQ]
  have hQueues : (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))).1.bridged.transport.queues =
      applyQueueFeatureMask ((d.protocol cfg).queueAllowedAfterFeatures ds.bridged.transport.driverFeatures)
        ds.bridged.transport.queues := by
    rcases hBrOk with ⟨t', hOk, hDF⟩
    unfold stepMmioDevice
    simp only [hNotCfg, hPhNe, hSt, hUnl, hMod, hPO, hPA, hNe0, beq_self_eq_true,
      Bool.and_self, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.and_false, ↓reduceIte, hOk, hDF, hPres.1]
    split
    · rename_i hEq; dsimp only; rw [hPres.1]; exact (beq_iff_eq.mp hEq).symm
    · rfl
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, by rw [hBase.2.2.1]; exact hFL, hQueues, hBase.2.2.2⟩

/-! ## PCI Admin Queue Admission & `canStart = false` Non-Consumption (§2.7, §2.8, §4.1.4.3) -/

private theorem stepPciDevicePopSplit_not_ready_no_consume {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (aIdx aHead : BitVec 16) (dD iD : List (Nat × SplitDesc))
    (hNotReady : isPciQueueReadyForPop ds qIdx false = false) :
    let res := stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dD iD
    (∀ j, lookupActiveQueue res.1.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.mem = ds.mem ∧ res.1.devState = ds.devState ∧
    (∀ req, res.2 ≠ .poppedSplit req) ∧
    (∀ elem usedLen irq, res.2 ≠ .servedSplit elem usedLen irq) := by
  unfold stepPciDevicePopSplit
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none =>
    dsimp only
    split <;> exact ⟨fun _ => rfl, rfl, rfl, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  | some q =>
    unfold isPciQueueReadyForPop at hNotReady
    simp only [hQs, Bool.false_eq_true, ↓reduceIte] at hNotReady
    unfold stepPciBridgedQueueOp
    simp only [lookupPciQueue?_of_queues cfg _ hQs]
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q
        (.split (.popAvail aIdx aHead dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases hS : (isDeviceLive ds.bridged.transport.status ||
          isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition &&
            (BridgedQueueOp.split (SplitQueueAction.popAvail aIdx aHead dD iD)).isSuspendDrainOp) <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, classifyPopBridgeOutcome] <;>
        exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q
          (.split (.popAvail 0 0 [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and] at hNotReady
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      | some aq =>
        cases aq with
        | packed _ => exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
        | split st =>
          simp only [hAq, Bool.not_false, Bool.true_and, Bool.not_eq_false'] at hNotReady
          have hHalt : stepSplitQueue pol cfg.ram st (.popAvail aIdx aHead dD iD) = (st, .haltedNeedsReset) := by
            unfold stepSplitQueue; simp [hNotReady]
          simp only [hHalt, classifyPopBridgeOutcome]
          refine ⟨fun j => ?_, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
          by_cases hj : j = qIdx
          · subst hj; rw [lookupActiveQueue_upsert_eq, hAq]
          · rw [lookupActiveQueue_upsert_ne _ _ _ _ hj]

private theorem stepPciDevicePopPacked_not_ready_no_consume {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (dD iD : List (Nat × PackedDesc))
    (hNotReady : isPciQueueReadyForPop ds qIdx true = false) :
    let res := stepPciDevicePopPacked cfg pol ds qIdx dD iD
    (∀ j, lookupActiveQueue res.1.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.mem = ds.mem ∧ res.1.devState = ds.devState ∧
    (∀ req, res.2 ≠ .poppedPacked req) ∧
    (∀ bid usedLen usedIdx irq, res.2 ≠ .servedPacked bid usedLen usedIdx irq) := by
  unfold stepPciDevicePopPacked
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none =>
    dsimp only
    split <;> exact ⟨fun _ => rfl, rfl, rfl, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | some q =>
    unfold isPciQueueReadyForPop at hNotReady
    simp only [hQs, ↓reduceIte] at hNotReady
    unfold stepPciBridgedQueueOp
    simp only [lookupPciQueue?_of_queues cfg _ hQs]
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q
        (.packed (.popAvail dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases hS : (isDeviceLive ds.bridged.transport.status ||
          isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition &&
            (BridgedQueueOp.packed (PackedQueueAction.popAvail dD iD)).isSuspendDrainOp) <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, classifyPopBridgeOutcome] <;>
        exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q
          (.packed (.popAvail [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and] at hNotReady
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
      | some aq =>
        cases aq with
        | split _ => exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
        | packed st =>
          simp only [hAq, Bool.not_eq_false'] at hNotReady
          have hHalt : stepPackedQueue pol cfg.ram st (.popAvail dD iD) = (st, .haltedNeedsReset) := by
            unfold stepPackedQueue; simp [hNotReady]
          simp only [hHalt, classifyPopBridgeOutcome]
          refine ⟨fun j => ?_, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
          by_cases hj : j = qIdx
          · subst hj; rw [lookupActiveQueue_upsert_eq, hAq]
          · rw [lookupActiveQueue_upsert_ne _ _ _ _ hj]

/-- **PCI Scheduling Gate Non-Consumption (§2.7, §2.8, §4.1)**:
    Whenever `proto.canStart ds.devState qIdx = false`, actual PCI `popSplit`, `serveSplit`,
    `popPacked`, and `servePacked` steps never consume a descriptor (preserving all active queue
    runtimes, guest memory, and device state) and never report a popped or served request —
    including on live, enabled PCI administration virtqueues. -/
@[oasis_helper] theorem T_device_pci_canStart_false_no_consume {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat)
    (hCan : proto.canStart ds.devState qIdx = false) :
    (∀ aIdx aHead dD iD,
      let res := stepPciDevice profile proto pciCfg pol ds (.queue (.popSplit qIdx aIdx aHead dD iD))
      (∀ j, lookupActiveQueue res.1.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
      res.1.mem = ds.mem ∧ res.1.devState = ds.devState ∧
      (∀ req, res.2 ≠ .queueStep (.poppedSplit req))) ∧
    (∀ aIdx aHead dD iD aF uE,
      let res := stepPciDevice profile proto pciCfg pol ds (.queue (.serveSplit qIdx aIdx aHead dD iD aF uE))
      (∀ j, lookupActiveQueue res.1.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
      res.1.mem = ds.mem ∧ res.1.devState = ds.devState ∧
      (∀ req, res.2 ≠ .queueStep (.poppedSplit req)) ∧
      (∀ elem usedLen irq, res.2 ≠ .queueStep (.servedSplit elem usedLen irq))) ∧
    (∀ dD iD,
      let res := stepPciDevice profile proto pciCfg pol ds (.queue (.popPacked qIdx dD iD))
      (∀ j, lookupActiveQueue res.1.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
      res.1.mem = ds.mem ∧ res.1.devState = ds.devState ∧
      (∀ req, res.2 ≠ .queueStep (.poppedPacked req))) ∧
    (∀ dD iD mode evOff,
      let res := stepPciDevice profile proto pciCfg pol ds (.queue (.servePacked qIdx dD iD mode evOff))
      (∀ j, lookupActiveQueue res.1.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
      res.1.mem = ds.mem ∧ res.1.devState = ds.devState ∧
      (∀ req, res.2 ≠ .queueStep (.poppedPacked req)) ∧
      (∀ bid usedLen usedIdx irq, res.2 ≠ .queueStep (.servedPacked bid usedLen usedIdx irq))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro aIdx aHead dD iD
    simp only [stepPciDevice, stepPciDeviceQueue, hCan, Bool.not_false, Bool.and_true]
    cases hR : isPciQueueReadyForPop ds qIdx false with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stepPciDevicePopSplit_not_ready_no_consume pciCfg pol ds qIdx aIdx aHead dD iD hR
      exact ⟨h.1, h.2.1, h.2.2.1, fun req hEq => h.2.2.2.1 req (PciDeviceStepResult.queueStep.inj hEq)⟩
  · intro aIdx aHead dD iD aF uE
    simp only [stepPciDevice, stepPciDeviceQueue, hCan, Bool.not_false, Bool.and_true]
    cases hR : isPciQueueReadyForPop ds qIdx false with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stepPciDevicePopSplit_not_ready_no_consume pciCfg pol ds qIdx aIdx aHead dD iD hR
      rcases hPop : stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD with ⟨ds1, popOut⟩
      simp only [hPop] at h ⊢
      cases popOut with
      | poppedSplit req => exact absurd rfl (h.2.2.2.1 req)
      | servedSplit elem usedLen irq => exact absurd rfl (h.2.2.2.2 elem usedLen irq)
      | _ =>
        dsimp only
        exact ⟨h.1, h.2.1, h.2.2.1, (fun _ hEq => nomatch hEq), (fun _ _ _ hEq => nomatch hEq)⟩
  · intro dD iD
    simp only [stepPciDevice, stepPciDeviceQueue, hCan, Bool.not_false, Bool.and_true]
    cases hR : isPciQueueReadyForPop ds qIdx true with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stepPciDevicePopPacked_not_ready_no_consume pciCfg pol ds qIdx dD iD hR
      exact ⟨h.1, h.2.1, h.2.2.1, fun req hEq => h.2.2.2.1 req (PciDeviceStepResult.queueStep.inj hEq)⟩
  · intro dD iD mode evOff
    simp only [stepPciDevice, stepPciDeviceQueue, hCan, Bool.not_false, Bool.and_true]
    cases hR : isPciQueueReadyForPop ds qIdx true with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stepPciDevicePopPacked_not_ready_no_consume pciCfg pol ds qIdx dD iD hR
      rcases hPop : stepPciDevicePopPacked pciCfg pol ds qIdx dD iD with ⟨ds1, popOut⟩
      simp only [hPop] at h ⊢
      cases popOut with
      | poppedPacked req => exact absurd rfl (h.2.2.2.1 req)
      | servedPacked bid usedLen usedIdx irq => exact absurd rfl (h.2.2.2.2 bid usedLen usedIdx irq)
      | _ =>
        dsimp only
        exact ⟨h.1, h.2.1, h.2.2.1, (fun _ hEq => nomatch hEq), (fun _ _ _ _ hEq => nomatch hEq)⟩

/-- Focused regression on live PCI administration virtqueues (Split and Packed):
    raw `stepPciBridgedQueueOp` pops admin queue `1`, while `stepPciDevice` rejects `pop`, `serve`,
    and `complete` with `.invalidQueueOrMode` and consumes no descriptor (whether `canStart` is
    `false` or `true`), and preserves `.blockedNotOperational` (non-live admin queue),
    `.blockedQueueDisabled` (live disabled regular queue `0`), and `.deferred` (live enabled
    regular queue `0` with `canStart = false`). -/
private theorem witness_pci_admin_queue_rejected_without_consume :
    let profile : DeviceProfile :=
      { deviceId := 3, minQueues := 1, hasConfigSpace := false, minConfigSpaceSize := 0 }
    let mkProto (allowQ : Nat → Bool) : DeviceProtocol Nat :=
      { initState := 0
        onEvent := fun ev s =>
          match ev with
          | .reset => 0
          | .queueReset _ | .featuresLocked _ => s
          | .configWrite .. => .delegateTransport
          | .chain .. => .complete s []
        canStart := fun _ q => allowQ q }
    let protoDeferAdmin := mkProto (fun q => q == 0)
    let protoAllowAll := mkProto (fun _ => true)
    let protoDeferAll := mkProto (fun _ => false)
    let baseFeats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_ADMIN_VQ
    let pciCfg : PciDeviceConfig :=
      { offeredFeatures := baseFeats ||| featureBit VIRTIO_F_RING_PACKED
        queueMaxSizes := [8]
        ram := { ranges := [{ addr := 0x1000, len := 0x1000 }] }
        adminQueueIndex := 1#16
        adminQueueNum := 1#16
        adminQueueMaxSize := 8 }
    let mkLiveAdmin := fun (feats : Nat) =>
      let s0 := initPciDeviceState protoDeferAdmin pciCfg
      let aq : QueueSlotConfig :=
        { maxSize := 8, size := 8, descLo := 0x1000#32, driverLo := 0x1100#32,
          deviceLo := 0x1200#32, enabled := true }
      let t := { s0.bridged.transport with
        status := STATUS_INIT_DRIVER_OK
        driverFeatures := feats
        featuresLocked := true
        adminQueues := [aq] }
      let b := { transport := t, activeQueues := [(1, initActiveQueueRuntime aq feats)] }
      { s0 with bridged := b }
    let sSplit := mkLiveAdmin baseFeats
    let sPacked := mkLiveAdmin (baseFeats ||| featureBit VIRTIO_F_RING_PACKED)
    let sNonLive := { sSplit with bridged := { sSplit.bridged with
      transport := { sSplit.bridged.transport with status := STATUS_INIT_FEATURES_OK } } }
    let sDisabledReg := { sSplit with bridged := { sSplit.bridged with
      transport := { sSplit.bridged.transport with
        queues := [{ maxSize := 8, size := 8, enabled := false }] } } }
    let sReadyReg := { sSplit with bridged := { sSplit.bridged with
      transport := { sSplit.bridged.transport with
        queues := [{ maxSize := 8, size := 8, enabled := true }] }
      activeQueues := [(0, initActiveQueueRuntime { maxSize := 8, size := 8, enabled := true } baseFeats)] } }
    let sDescs : List (Nat × SplitDesc) := [(0, { addr := 0x1800#64, len := 4#32, flags := 0#16, next := 0#16 })]
    let pDescs : List (Nat × PackedDesc) := [(0, { addr := 0x1800#64, len := 4#32, id := 0#16, flags := VIRTQ_DESC_F_AVAIL })]
    let popS := DeviceQueueAction.popSplit 1 1#16 0#16 sDescs []
    let srvS := DeviceQueueAction.serveSplit 1 1#16 0#16 sDescs [] 0#16 0#16
    let cmpS := DeviceQueueAction.completeSplit 1 0#16
    let popP := DeviceQueueAction.popPacked 1 pDescs []
    let srvP := DeviceQueueAction.servePacked 1 pDescs [] .Disable { index := 0, wrapCounter := false }
    let cmpP := DeviceQueueAction.completePacked 1 0
    let unchangedOut (s : PciDeviceState Nat) (res : PciDeviceState Nat × PciDeviceStepResult)
        (expected : DeviceQueueOutcome) : Bool :=
      (res.1.bridged == s.bridged) && (res.1.devState == s.devState) &&
      (res.2 == .queueStep expected)
    let rawPopS := (stepPciBridgedQueueOp pciCfg QueuePolicy.oasisStrict sSplit.bridged 1
      (.split (.popAvail 1#16 0#16 sDescs []))).2
    let rawPopP := (stepPciBridgedQueueOp pciCfg QueuePolicy.oasisStrict sPacked.bridged 1
      (.packed (.popAvail pDescs []))).2
    (match rawPopS with | .splitStep (.popped _) _ _ _ => true | _ => false) = true ∧
    (match rawPopP with | .packedStep (.popped _) _ _ _ => true | _ => false) = true ∧
    unchangedOut sSplit (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sSplit (.queue popS)) .invalidQueueOrMode = true ∧
    unchangedOut sSplit (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sSplit (.queue srvS)) .invalidQueueOrMode = true ∧
    unchangedOut sSplit (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sSplit (.queue cmpS)) .invalidQueueOrMode = true ∧
    unchangedOut sSplit (stepPciDevice profile protoAllowAll pciCfg QueuePolicy.oasisStrict sSplit (.queue popS)) .invalidQueueOrMode = true ∧
    unchangedOut sPacked (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sPacked (.queue popP)) .invalidQueueOrMode = true ∧
    unchangedOut sPacked (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sPacked (.queue srvP)) .invalidQueueOrMode = true ∧
    unchangedOut sPacked (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sPacked (.queue cmpP)) .invalidQueueOrMode = true ∧
    unchangedOut sPacked (stepPciDevice profile protoAllowAll pciCfg QueuePolicy.oasisStrict sPacked (.queue popP)) .invalidQueueOrMode = true ∧
    activeQueueInFlightCount (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sSplit (.queue popS)).1.bridged.activeQueues 1 = 0 ∧
    activeQueueInFlightCount (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sPacked (.queue popP)).1.bridged.activeQueues 1 = 0 ∧
    unchangedOut sNonLive (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sNonLive (.queue popS)) .blockedNotOperational = true ∧
    unchangedOut sDisabledReg (stepPciDevice profile protoDeferAll pciCfg QueuePolicy.oasisStrict sDisabledReg (.queue (.popSplit 0 1#16 0#16 sDescs []))) .blockedQueueDisabled = true ∧
    unchangedOut sReadyReg (stepPciDevice profile protoDeferAll pciCfg QueuePolicy.oasisStrict sReadyReg (.queue (.popSplit 0 1#16 0#16 sDescs []))) .deferred = true := by
  decide

end LeanVirtio.Device
