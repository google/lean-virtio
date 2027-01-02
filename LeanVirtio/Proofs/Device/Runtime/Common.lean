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
# Shared Descriptor-Chain RAM Coverage & Active-Queue Helpers for Device Runtimes
-/

module

public import LeanVirtio.Spec.Device.Runtime
meta import LeanVirtio.Spec.Device.Runtime
public import LeanVirtio.Proofs.Device.Contract
public import LeanVirtio.Proofs.Transport.Runtime.Common
import LeanVirtio.Proofs.Lifecycle
import LeanVirtio.Proofs.Virtqueue.Split.Indirect
import LeanVirtio.Proofs.Virtqueue.Packed.Indirect
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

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

@[oasis_helper] theorem validateStatusWrite_advanced_featuresOk_cases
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

@[oasis_helper] theorem not_mem_flatRanges_of_not_ram
    {ram : RamLayout} {ws : List GuestRange} {a : Nat}
    (hCov : ∀ w ∈ ws, ram.Covers w)
    (hOut : ¬ ram.ContainsAddr a) :
    a ∉ flatRanges ws := by
  intro hIn
  rw [mem_flatRanges_iff] at hIn
  rcases hIn with ⟨w, hwMem, haW⟩
  rw [GuestRange.mem_flat_iff] at haW
  exact hOut (hCov w hwMem a haW)

@[oasis_helper] theorem classifyPopBridgeOutcome_ne_deferred (out : BridgeStepOutcome) :
    classifyPopBridgeOutcome out ≠ .deferred := by
  cases out with
  | splitStep sp _ _ _ => cases sp <;> intro h <;> cases h
  | packedStep pk _ _ _ => cases pk <;> intro h <;> cases h
  | _ => intro h; cases h

@[oasis_helper] theorem classifyNotifyBridgeOutcome_ne_deferred (out : BridgeStepOutcome) :
    classifyNotifyBridgeOutcome out ≠ .deferred := by
  cases out with
  | splitStep sp _ _ _ => cases sp <;> intro h <;> cases h
  | packedStep pk _ _ _ => cases pk <;> intro h <;> cases h
  | _ => intro h; cases h

-- The device reports one rejection even when the bridge distinguishes the causes.
#guard ([.blockedNotOperational, .blockedQueueDisabled, .invalidQueueOrMode,
         .splitStep .haltedNeedsReset false true true,
         .packedStep .haltedNeedsReset false true true] : List BridgeStepOutcome).all fun out =>
  classifyPopBridgeOutcome out == .rejected && classifyNotifyBridgeOutcome out == .rejected
#guard classifyPopBridgeOutcome (.packedStep .noAvail false false false) == .idle
#guard classifyNotifyBridgeOutcome (.splitStep (.notified true) true false false) == .notified true true

end LeanVirtio.Device
