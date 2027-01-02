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
Completeness, Multi-Buffer Batch Reclamation, & End-to-End Byte-Memory Fidelity
Theorems for Split (§2.7) and Packed (§2.8) Virtqueues.

Re-exports the parallel Split and Packed proof modules (`CompletenessSplit`,
`CompletenessPacked`) and provides the Section 6 constructive closed-loop witnesses.
-/

module

public import LeanVirtio.Proofs.Virtqueue.StateMachine.CompletenessSplit
public import LeanVirtio.Proofs.Virtqueue.StateMachine.CompletenessPacked
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## 6. Constructive Closed-Loop `decide` Execution Witnesses -/

/-- **Constructive Split Closed-Loop Witness (`VIRTIO_F_IN_ORDER` Multi-Batch Completion,
    Skipped-Offset `EVENT_IDX` Wakeup, & Symmetric Device Dekker Drain-Recheck)**:
    Exercises a `size = 8` Split queue (`inOrder = true`, `eventIdx = true`) under
    `QueuePolicy.oasisStrict`:
    1. Driver publishes 2 initial 2-descriptor requests (`headIdx = 0, 2`), then concurrently
       publishes a 3rd 2-descriptor request (`headIdx = 4`) during the Device's Dekker race window;
       `splitDevDrainAvailWithRecheck` captures all 3 requests (`popped.length = 3`, updating
       `avail_event := 3`), and a subsequent 4th Driver publish triggers `kickNeeded = true`.
    2. Driver arms `usedEvent = 1` (a **skipped** interior offset!) while Device completes the first
       3 requests as a single `VIRTIO_F_IN_ORDER` batch (`batchSize = 3`, `lastBytesWritten = 96`),
       writing only `used.ring[0] = { id := 4, len := 96 }`, advancing `used.idx` from `0` to `3`,
       and firing `.notified true` across the skipped `usedEvent = 1` offset.
    3. `splitDrvDrainAllUsedInOrder` reclaims all 3 prefix requests (`activeReqs = []`,
       `freeSlots.length = 8`, `lastSeenUsed = 3`). -/
@[oasis_helper] theorem witness_split_inOrder_batch_and_dev_dekker :
    let cfg : VqConfig := {
      size := 8
      features := { inOrder := true, eventIdx := true }
      descAddr := 0x1000
      driverAreaAddr := 0x2000
      deviceAreaAddr := 0x3000
    }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let pol := QueuePolicy.oasisStrict
    let w0 := initSplitCoupledWorld cfg
    let (w2, _) := runSplitCoupledTrace pol ram w0 [
      .drvPublishDirect [⟨0x10000, 32⟩] [⟨0x20000, 64⟩],
      .drvPublishDirect [⟨0x30000, 32⟩] [⟨0x40000, 64⟩]
    ]
    let (wRace, _) := stepSplitCoupled pol ram w2
      (.drvPublishDirect [⟨0x50000, 32⟩] [⟨0x60000, 128⟩])
    let (ringAfterDrain, devAfterDrain, popped) :=
      splitDevDrainAvailWithRecheck pol ram w2.ring wRace.ring w2.dev
    let (drvSync, _) := splitDrvCheckAvailNotify ringAfterDrain wRace.drv
    let wPostDrain : SplitCoupledWorld := {
      wRace with ring := ringAfterDrain, drv := drvSync, dev := devAfterDrain, totalPopped := 3
    }
    let (wPostPub4, _) := stepSplitCoupled pol ram wPostDrain
      (.drvPublishDirect [⟨0x70000, 32⟩] [⟨0x80000, 64⟩])
    let (_, kickNeeded) := splitDrvCheckAvailNotify wPostPub4.ring wPostPub4.drv
    let ringArmed : SplitSharedRing := { ringAfterDrain with availFlags := 0, usedEvent := 1 }
    cfg.splitWF ram = true ∧
    popped.length = 3 ∧
    kickNeeded = true ∧
    (match stepSplitDeviceCompleteInOrderBatch ringArmed devAfterDrain 3 96 with
     | none => false
     | some (ringBatch, devBatch, elemBatch) =>
       let (_, _, outNotify) := stepSplitDevice pol ram ringBatch devBatch .checkUsedNotify
       let (drvDrained, batches) := splitDrvDrainAllUsedInOrder 8 ringBatch wRace.drv
       decide (elemBatch = { id := 4, len := 96 }) &&
       decide (outNotify = .notified true) &&
       decide (batches.length = 1) &&
       decide (batches.map (fun b => b.2.length) = [3]) &&
       decide (drvDrained.lastSeenUsed = 3) &&
       decide (drvDrained.activeReqs = []) &&
       decide (drvDrained.freeSlots.length = 8)) = true := by
  decide

/-- **Constructive Non-Power-of-Two (`size = 3`) Packed Closed-Loop Witness (`VIRTIO_F_IN_ORDER`
    Multi-Lap Skipped-Slot Wrap Safety & §2.8.9 + §2.8.12 Multi-Buffer Reordered Atomicity)**:
    1. **Part A (`VIRTIO_F_IN_ORDER` Multi-Lap Skipped-Slot Safety)**: On a `size = 3` Packed queue
       (`ringPacked = true`, `inOrder = true`, `eventIdx = true`), publishes 2 single-descriptor
       requests (`id = 10, 11` at slots `0, 1`), drains them on the Device, completes both in a
       single `batchSize = 2` `VIRTIO_F_IN_ORDER` write at slot `0` (leaving slot `1` untouched with
       lap-0 `availBit = true`), drains the batch via `packedDrvDrainAllUsedInOrder`, then publishes
       2 more requests (`id = 12, 13` at slot `2` lap 0 and slot `0` lap 1), leaving
       `availCursor = ⟨1, false⟩` pointing directly at the unwritten skipped slot `1` — and verifies
       `stepPackedDevice .popAvail` returns `.noAvail` (never misreading stale lap-0
       `availBit = true` as available on lap 1!).
    2. **Part B (Symmetric Packed Device Dekker Drain-Recheck & §2.8.9 + §2.8.12 Multi-Buffer
       Reordered Atomicity)**: On a `size = 3` Packed queue, publishes `id = 20` initially and
       `id = 21` during the Device's Dekker race window; `packedDevDrainAvailWithRecheck` drains
       both (`[20, 21]`), re-arms `deviceEventOff = ⟨2, true⟩`, and triggers `kickNeededB = true`
       on a 3rd publish (`id = 22`). Popping `22` as well and completing all 3 (`[20, 21, 22]`)
       via `packedMultiBufferWrites` (`[24, 32, 64]`) with **reversed** tail writes
       (`tailWrites.reverse`, exercising §2.8.12 reordering!) yields `packedDrvConsumeUsed = none`
       both after a partial single-tail write and after `ringAfterTail`, and atomically yields
       `[(20, 24), (21, 32), (22, 64)]` after `ringFinal`. -/
@[oasis_helper] theorem witness_packed_non_pow2_inOrder_multilap_and_multibuffer :
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let pol := QueuePolicy.oasisStrict
    -- Part A: `size = 3` non-power-of-two `VIRTIO_F_IN_ORDER` multi-lap wrap over skipped slot 1
    let cfgInOrd : VqConfig := {
      size := 3
      features := { ringPacked := true, inOrder := true, eventIdx := true }
      descAddr := 0x1000
      driverAreaAddr := 0x2000
      deviceAreaAddr := 0x3000
    }
    let (wA1, _) := runPackedCoupledTrace pol ram (initPackedCoupledWorld cfgInOrd) [
      .drvPublishDirect 10 [] [⟨0x20000, 64⟩],
      .drvPublishDirect 11 [] [⟨0x40000, 64⟩],
      .devPopAvail,
      .devPopAvail
    ]
    -- Part B: `size = 3` Device Dekker drain-recheck + §2.8.9 + §2.8.12 reordered multi-buffer atomicity
    let cfgMB : VqConfig := {
      size := 3
      features := { ringPacked := true, eventIdx := true }
      descAddr := 0x1000
      driverAreaAddr := 0x2000
      deviceAreaAddr := 0x3000
    }
    let (wB1, _) := stepPackedCoupled pol ram (initPackedCoupledWorld cfgMB)
      (.drvPublishDirect 20 [] [⟨0x20000, 64⟩])
    let (wBRace, _) := stepPackedCoupled pol ram wB1
      (.drvPublishDirect 21 [] [⟨0x40000, 128⟩])
    let (ringBDrain, devBDrain, poppedB) :=
      packedDevDrainAvailWithRecheck pol ram wB1.ring wBRace.ring wB1.dev
    let (drvBSync, _) := packedDrvCheckAvailNotify ringBDrain wBRace.drv
    let wBPostDrain : PackedCoupledWorld := {
      wBRace with ring := ringBDrain, drv := drvBSync, dev := devBDrain, poppedSlots := 2
    }
    let (wBPub3, _) := stepPackedCoupled pol ram wBPostDrain
      (.drvPublishDirect 22 [] [⟨0x60000, 64⟩])
    let (_, kickNeededB, _, _) := packedDrvCheckAvailNotify wBPub3.ring wBPub3.drv
    let (wBPop3, _) := stepPackedCoupled pol ram wBPub3 .devPopAvail
    cfgInOrd.packedWF ram = true ∧
    isPowerOfTwo cfgInOrd.size = false ∧
    (match stepPackedDeviceCompleteInOrderBatch wA1.ring wA1.dev 2 48 with
     | none => false
     | some (ringBatch, devBatch, bidBatch, usedAtBatch) =>
       let (drvAfterBatch, batchesA) := packedDrvDrainAllUsedInOrder 3 ringBatch wA1.drv
       let wA2 : PackedCoupledWorld := {
         ring := ringBatch, drv := drvAfterBatch, dev := devBatch,
         publishedSlots := 2, poppedSlots := 2, completedSlots := 2, consumedSlots := 2
       }
       let (wA3, _) := runPackedCoupledTrace pol ram wA2 [
         .drvPublishDirect 12 [] [⟨0x60000, 64⟩],
         .drvPublishDirect 13 [] [⟨0x80000, 64⟩],
         .devPopAvail,
         .devPopAvail
       ]
       let (_, _, outNextLapPoll) := stepPackedDevice pol ram wA3.ring wA3.dev .popAvail
       decide (bidBatch = 11) &&
       decide (usedAtBatch = { index := 0, wrapCounter := true }) &&
       decide (batchesA.map (fun b => (b.1, b.2.1, b.2.2.length)) = [(11, 48, 2)]) &&
       decide (wA3.dev.availCursor = { index := 1, wrapCounter := false }) &&
       decide ((wA3.ring.descRing[1]?.map PackedDesc.availBit) = some true) &&
       decide (outNextLapPoll = .noAvail)) = true ∧
    poppedB.map PackedInFlightReq.bufferId = [20, 21] ∧
    kickNeededB = true ∧
    (match packedMultiBufferWrites wBPop3.dev [24, 32, 64] with
     | none => false
     | some (headWrite, tailWrites, _) =>
       let ringPartial := { wBPop3.ring with descRing := writeIndexedEntries wBPop3.ring.descRing (tailWrites.drop 1) }
       let ringAfterTail := { wBPop3.ring with descRing := writeIndexedEntries wBPop3.ring.descRing tailWrites.reverse }
       let ringFinal := { ringAfterTail with descRing := writeIndexedEntries ringAfterTail.descRing [headWrite] }
       decide (tailWrites.length = 2) &&
       decide (packedDrvConsumeUsed ringPartial wBPop3.drv = none) &&
       decide (packedDrvConsumeUsed ringAfterTail wBPop3.drv = none) &&
       decide ((packedDrvDrainAllUsed 3 ringFinal wBPop3.drv).2 = [(20, 24), (21, 32), (22, 64)])) = true := by
  decide


end LeanVirtio.Strong
