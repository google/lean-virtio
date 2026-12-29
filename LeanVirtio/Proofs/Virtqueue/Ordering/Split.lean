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
# Split Virtqueue Weak-Memory Safety Proofs & Fence-Necessity Witnesses (§2.7)

1. Headline universal safety theorems over arbitrary `Graph`s under `ConsistentNoNTA`:
   - `split_reference_device_no_lost_kick`
   - `split_reference_device_no_lost_interrupt`
   - `split_reference_device_no_stale_avail_ring`
   - `split_reference_device_no_stale_used_ring`
   - `split_reference_device_safe`
2. Kernel-checked `decide` positive witnesses (`pos_split_*`) and minimal single-fence
   violation negative witnesses (`neg_split_*`), including the exact
   "`F_sc` placed before the suppression store" `SB` lost-kick shape.
-/

module

public import LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract

@[expose] public section

namespace LeanVirtio

open LeanVirtio.Memory.RC11

private theorem isAvailDataLoc_fence_false (L : SplitLocs) (m : Mode) :
    isWriteIn L.isAvailDataLoc (.fence m) = false := rfl

private theorem isDevSupprLoc_read_fence_false (L : SplitLocs) (m : Mode) :
    isReadIn L.isDevSupprLoc (.fence m) = false := rfl

private theorem isDevSupprLoc_write_fence_false (L : SplitLocs) (m : Mode) :
    isWriteIn L.isDevSupprLoc (.fence m) = false := rfl

private theorem isDrvSupprLoc_read_fence_false (L : SplitLocs) (m : Mode) :
    isReadIn L.isDrvSupprLoc (.fence m) = false := rfl

private theorem isDrvSupprLoc_write_fence_false (L : SplitLocs) (m : Mode) :
    isWriteIn L.isDrvSupprLoc (.fence m) = false := rfl

private theorem availIdx_isCtrl (L : SplitLocs) : L.isControlLoc L.availIdx = true := by
  simp [SplitLocs.isControlLoc]

private theorem usedIdx_isCtrl (L : SplitLocs) : L.isControlLoc L.usedIdx = true := by
  simp [SplitLocs.isControlLoc]

/-! ## 1. Accepted-Trace Normative Driver Ordering Theorems -/

/-- OASIS §2.7.13.3.1 (`MUST`, accepted-trace soundness): any driver trace accepted by
    `splitDriverOrderingCheck` separates every descriptor, available-ring, or readable-payload
    write before an `avail.idx` write with a suitable barrier (`Mode.isRel`).
    States a property of accepted traces only, not barrier generation by a concrete driver. -/
@[oasis "split.ordering.memory_barriers" obligation]
theorem split_avail_publish_ordered {L : SplitLocs} {tr : List Label}
    (h_ok : splitDriverOrderingCheck L tr = true) :
    SplitDriverPublishOrdered L tr :=
  ((splitDriverOrderingCheck_iff L tr).mp h_ok).2.1

/-- OASIS §2.7.13.4.1 (`MUST`, accepted-trace soundness): any driver trace accepted by
    `splitDriverOrderingCheck` separates every `avail.idx` write before a read of device-controlled
    suppression (`used.flags` or `avail_event`) with a suitable barrier (`Mode.isSc`).
    States a property of accepted traces only, not barrier generation by a concrete driver. -/
@[oasis "split.ordering.memory_barriers" obligation]
theorem split_kick_check_ordered {L : SplitLocs} {tr : List Label}
    (h_ok : splitDriverOrderingCheck L tr = true) :
    SplitDriverKickCheckOrdered L tr :=
  ((splitDriverOrderingCheck_iff L tr).mp h_ok).2.2.1

/-! ## 2. Universal Ordering Lemmas (`ConsistentNoNTA`, `AMB-13`/`AMB-14`, Private) -/

/-- Any conforming driver paired with the Split reference device never suffers a lost
    available-buffer kick under `ConsistentNoNTA` (§2.7.10.2, §2.7.13.4.1). -/
@[oasis_helper] theorem split_reference_device_no_lost_kick {G : Graph} {L : SplitLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : SplitDriverOrderingSpec L (G.thread drvTid))
    (hDev : SplitDeviceOrderingSpec L (G.thread devTid)) :
    ¬ SplitLostKick L drvTid devTid G :=
  staleSBOutcome_false_of_fences hc
    (isWriteAt_fence_false L.availIdx) (isReadAt_fence_false L.availIdx)
    (isDevSupprLoc_write_fence_false L) (isDevSupprLoc_read_fence_false L)
    hDrv.2.2.1 hDev.2.2.2.2

/-- Any conforming driver paired with the Split reference device never suffers a lost
    used-buffer interrupt under `ConsistentNoNTA` (§2.7.7.2, §2.7.14). -/
@[oasis_helper] theorem split_reference_device_no_lost_interrupt {G : Graph} {L : SplitLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : SplitDriverOrderingSpec L (G.thread drvTid))
    (hDev : SplitDeviceOrderingSpec L (G.thread devTid)) :
    ¬ SplitLostInterrupt L drvTid devTid G :=
  staleSBOutcome_false_of_fences hc
    (isWriteAt_fence_false L.usedIdx) (isReadAt_fence_false L.usedIdx)
    (isDrvSupprLoc_write_fence_false L) (isDrvSupprLoc_read_fence_false L)
    hDev.2.2.2.1 hDrv.2.2.2.2

/-- Any conforming driver paired with the Split reference device never observes a stale
    available ring, descriptor, or readable buffer under `ConsistentNoNTA` (§2.7.5.1, §2.7.13.3.1). -/
@[oasis_helper] theorem split_reference_device_no_stale_avail_ring {G : Graph} {L : SplitLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : SplitDriverOrderingSpec L (G.thread drvTid))
    (hDev : SplitDeviceOrderingSpec L (G.thread devTid)) :
    ¬ SplitStaleAvailRing L drvTid devTid G :=
  staleMPOutcome_false_of_fences hc
    (isAvailDataLoc_fence_false L) (isWriteAt_fence_false L.availIdx)
    (isReadAt_fence_false L.availIdx) (isReadIn_fence_false L.isAvailDataLoc)
    hDrv.1 hDev.1
    (fun _ h => ⟨L.availIdx, availIdx_isCtrl L, h⟩)
    (fun _ h => ⟨L.availIdx, availIdx_isCtrl L, h⟩)
    hDrv.2.1 hDev.2.1

/-- Any conforming driver paired with the Split reference device never observes a stale
    used ring entry or writable buffer under `ConsistentNoNTA` (§2.7.8.2, §2.7.8.3, §2.7.14). -/
@[oasis_helper] theorem split_reference_device_no_stale_used_ring {G : Graph} {L : SplitLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : SplitDriverOrderingSpec L (G.thread drvTid))
    (hDev : SplitDeviceOrderingSpec L (G.thread devTid)) :
    ¬ SplitStaleUsedRing L drvTid devTid G :=
  staleMPOutcome_false_of_fences hc
    (isWriteAt_fence_false L.usedPayload) (isWriteAt_fence_false L.usedIdx)
    (isReadAt_fence_false L.usedIdx) (isReadAt_fence_false L.usedPayload)
    hDev.1 hDrv.1
    (fun _ h => ⟨L.usedIdx, usedIdx_isCtrl L, h⟩)
    (fun _ h => ⟨L.usedIdx, usedIdx_isCtrl L, h⟩)
    hDev.2.2.1 hDrv.2.2.2.1

/-- Combined Split Virtqueue ordering safety theorem: no lost kick, no lost interrupt, and
    no stale ring observation occurs when driver and reference device follow their ordering
    disciplines under `ConsistentNoNTA`. -/
@[oasis_helper] theorem split_reference_device_safe {G : Graph} {L : SplitLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : SplitDriverOrderingSpec L (G.thread drvTid))
    (hDev : SplitDeviceOrderingSpec L (G.thread devTid)) :
    ¬ SplitBadOutcome L drvTid devTid G := by
  rintro (hKick | hIrq | hAvail | hUsed)
  · exact split_reference_device_no_lost_kick hc hDrv hDev hKick
  · exact split_reference_device_no_lost_interrupt hc hDrv hDev hIrq
  · exact split_reference_device_no_stale_avail_ring hc hDrv hDev hAvail
  · exact split_reference_device_no_stale_used_ring hc hDrv hDev hUsed

/-! ## 2. Positive Conforming Witnesses (`by decide`) -/

def sampleSplitLocs : SplitLocs :=
  { descPayload := 0
    availRing   := 1
    availIdx    := 2
    usedFlags   := 3
    availEvent  := 4
    usedPayload := 5
    usedIdx     := 6
    availFlags  := 7
    usedEvent   := 8 }

abbrev iDescPay   : Event := ⟨initTid, 0, .write 0 0 .na⟩
abbrev iAvailIdx  : Event := ⟨initTid, 1, .write 2 0 .na⟩
abbrev iAvailEv   : Event := ⟨initTid, 2, .write 4 1 .na⟩
abbrev iUsedPay   : Event := ⟨initTid, 3, .write 5 0 .na⟩
abbrev iUsedIdx   : Event := ⟨initTid, 4, .write 6 0 .na⟩
abbrev iUsedEv    : Event := ⟨initTid, 5, .write 8 1 .na⟩

/-- Conforming Split available-side witness covering P1 (publish MP) and P4 (kick SB). -/
abbrev posSplitAvailGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 0 42 .na⟩
  let drv1 : Event := ⟨1, 1, .fence .rel⟩
  let drv2 : Event := ⟨1, 2, .write 2 1 .rlx⟩
  let drv3 : Event := ⟨1, 3, .fence .sc⟩
  let drv4 : Event := ⟨1, 4, .read 4 0 .rlx⟩
  let dev0 : Event := ⟨2, 0, .write 4 0 .rlx⟩
  let dev1 : Event := ⟨2, 1, .fence .sc⟩
  let dev2 : Event := ⟨2, 2, .read 2 1 .rlx⟩
  let dev3 : Event := ⟨2, 3, .fence .acq⟩
  let dev4 : Event := ⟨2, 4, .read 0 42 .na⟩
  Graph.ofLists
    [iDescPay, iAvailIdx, iAvailEv, drv0, drv1, drv2, drv3, drv4, dev0, dev1, dev2, dev3, dev4]
    [(dev0, drv4), (drv2, dev2), (drv0, dev4)]
    [(iDescPay, drv0), (iAvailIdx, drv2), (iAvailEv, dev0)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem pos_split_avail_ordering_conforming :
    ConsistentNoNTA posSplitAvailGraph ∧
    SplitDriverOrderingSpec sampleSplitLocs (posSplitAvailGraph.thread 1) ∧
    SplitDeviceOrderingSpec sampleSplitLocs (posSplitAvailGraph.thread 2) := by
  decide

/-- Conforming Split used-side witness covering P2 (completion MP) and P3 (IRQ SB). -/
abbrev posSplitUsedGraph : Graph :=
  let dev0 : Event := ⟨2, 0, .write 5 99 .na⟩
  let dev1 : Event := ⟨2, 1, .fence .rel⟩
  let dev2 : Event := ⟨2, 2, .write 6 1 .rlx⟩
  let dev3 : Event := ⟨2, 3, .fence .sc⟩
  let dev4 : Event := ⟨2, 4, .read 8 0 .rlx⟩
  let drv0 : Event := ⟨1, 0, .write 8 0 .rlx⟩
  let drv1 : Event := ⟨1, 1, .fence .sc⟩
  let drv2 : Event := ⟨1, 2, .read 6 1 .rlx⟩
  let drv3 : Event := ⟨1, 3, .fence .acq⟩
  let drv4 : Event := ⟨1, 4, .read 5 99 .na⟩
  Graph.ofLists
    [iUsedPay, iUsedIdx, iUsedEv, dev0, dev1, dev2, dev3, dev4, drv0, drv1, drv2, drv3, drv4]
    [(drv0, dev4), (dev2, drv2), (dev0, drv4)]
    [(iUsedPay, dev0), (iUsedIdx, dev2), (iUsedEv, drv0)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem pos_split_used_ordering_conforming :
    ConsistentNoNTA posSplitUsedGraph ∧
    SplitDriverOrderingSpec sampleSplitLocs (posSplitUsedGraph.thread 1) ∧
    SplitDeviceOrderingSpec sampleSplitLocs (posSplitUsedGraph.thread 2) := by
  decide

/-! ## 3. Fence-Necessity Negative Witnesses (`by decide`) -/

/-- Negative witness (Split P1, §2.7.13.3.1): dropping driver `F_rel` permits device stale
    descriptor/payload observation while device discipline holds. -/
abbrev negSplitDrvMissingRelGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 0 1 .na⟩
  let drv1 : Event := ⟨1, 1, .write 2 1 .rlx⟩
  let dev0 : Event := ⟨2, 0, .read 2 1 .rlx⟩
  let dev1 : Event := ⟨2, 1, .fence .acq⟩
  let dev2 : Event := ⟨2, 2, .read 0 0 .na⟩
  Graph.ofLists
    [iDescPay, iAvailIdx, drv0, drv1, dev0, dev1, dev2]
    [(drv1, dev0), (iDescPay, dev2)]
    [(iDescPay, drv0), (iAvailIdx, drv1)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem neg_split_drv_missing_rel_stale_avail_ring :
    ConsistentNoNTA negSplitDrvMissingRelGraph ∧
    SplitDeviceOrderingSpec sampleSplitLocs (negSplitDrvMissingRelGraph.thread 2) ∧
    SplitStaleAvailRing sampleSplitLocs 1 2 negSplitDrvMissingRelGraph ∧
    ¬ SplitDriverPublishOrdered sampleSplitLocs (negSplitDrvMissingRelGraph.thread 1) ∧
    ¬ SplitDriverOrderingSpec sampleSplitLocs (negSplitDrvMissingRelGraph.thread 1) := by
  decide

/-- Negative witness (Split P4, §2.7.13.4.1): dropping driver `F_sc` permits lost kick while
    device discipline holds. -/
abbrev negSplitDrvMissingScGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 2 1 .rlx⟩
  let drv1 : Event := ⟨1, 1, .read 4 1 .rlx⟩
  let dev0 : Event := ⟨2, 0, .write 4 0 .rlx⟩
  let dev1 : Event := ⟨2, 1, .fence .sc⟩
  let dev2 : Event := ⟨2, 2, .read 2 0 .rlx⟩
  Graph.ofLists
    [iAvailIdx, iAvailEv, drv0, drv1, dev0, dev1, dev2]
    [(iAvailEv, drv1), (iAvailIdx, dev2)]
    [(iAvailIdx, drv0), (iAvailEv, dev0)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem neg_split_drv_missing_sc_lost_kick :
    ConsistentNoNTA negSplitDrvMissingScGraph ∧
    SplitDeviceOrderingSpec sampleSplitLocs (negSplitDrvMissingScGraph.thread 2) ∧
    SplitLostKick sampleSplitLocs 1 2 negSplitDrvMissingScGraph ∧
    ¬ SplitDriverKickCheckOrdered sampleSplitLocs (negSplitDrvMissingScGraph.thread 1) ∧
    ¬ SplitDriverOrderingSpec sampleSplitLocs (negSplitDrvMissingScGraph.thread 1) := by
  decide

/-- Negative witness (Split P2, §2.7.8.3 / §2.7.14 / AMB-14): dropping driver `F_acq` permits
    stale used ring / writable buffer observation while device discipline holds. -/
abbrev negSplitDrvMissingAcqGraph : Graph :=
  let dev0 : Event := ⟨2, 0, .write 5 1 .na⟩
  let dev1 : Event := ⟨2, 1, .fence .rel⟩
  let dev2 : Event := ⟨2, 2, .write 6 1 .rlx⟩
  let drv0 : Event := ⟨1, 0, .read 6 1 .rlx⟩
  let drv1 : Event := ⟨1, 1, .read 5 0 .na⟩
  Graph.ofLists
    [iUsedPay, iUsedIdx, dev0, dev1, dev2, drv0, drv1]
    [(dev2, drv0), (iUsedPay, drv1)]
    [(iUsedPay, dev0), (iUsedIdx, dev2)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem neg_split_drv_missing_acq_stale_used_ring :
    ConsistentNoNTA negSplitDrvMissingAcqGraph ∧
    SplitDeviceOrderingSpec sampleSplitLocs (negSplitDrvMissingAcqGraph.thread 2) ∧
    SplitStaleUsedRing sampleSplitLocs 1 2 negSplitDrvMissingAcqGraph ∧
    ¬ SplitDriverUsedReadOrdered sampleSplitLocs (negSplitDrvMissingAcqGraph.thread 1) ∧
    ¬ SplitDriverOrderingSpec sampleSplitLocs (negSplitDrvMissingAcqGraph.thread 1) := by
  decide

/-- Negative witness (Split P3, §2.7.14): dropping driver `F_sc` between enabling interrupts
    and re-reading `used.idx` permits a lost interrupt while device discipline holds. -/
abbrev negSplitDrvMissingScIrqGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 8 0 .rlx⟩
  let drv1 : Event := ⟨1, 1, .read 6 0 .rlx⟩
  let dev0 : Event := ⟨2, 0, .write 6 1 .rlx⟩
  let dev1 : Event := ⟨2, 1, .fence .sc⟩
  let dev2 : Event := ⟨2, 2, .read 8 1 .rlx⟩
  Graph.ofLists
    [iUsedIdx, iUsedEv, drv0, drv1, dev0, dev1, dev2]
    [(iUsedIdx, drv1), (iUsedEv, dev2)]
    [(iUsedIdx, dev0), (iUsedEv, drv0)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem neg_split_drv_missing_sc_lost_irq :
    ConsistentNoNTA negSplitDrvMissingScIrqGraph ∧
    SplitDeviceOrderingSpec sampleSplitLocs (negSplitDrvMissingScIrqGraph.thread 2) ∧
    SplitLostInterrupt sampleSplitLocs 1 2 negSplitDrvMissingScIrqGraph ∧
    ¬ SplitDriverIrqEnableOrdered sampleSplitLocs (negSplitDrvMissingScIrqGraph.thread 1) ∧
    ¬ SplitDriverOrderingSpec sampleSplitLocs (negSplitDrvMissingScIrqGraph.thread 1) := by
  decide

/-- Negative witness (Split P1, §2.7.5.1 / AMB-13): dropping device `F_acq` permits stale
    descriptor/payload observation even when driver is conforming. -/
abbrev negSplitDevMissingAcqGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 0 1 .na⟩
  let drv1 : Event := ⟨1, 1, .fence .rel⟩
  let drv2 : Event := ⟨1, 2, .write 2 1 .rlx⟩
  let dev0 : Event := ⟨2, 0, .read 2 1 .rlx⟩
  let dev1 : Event := ⟨2, 1, .read 0 0 .na⟩
  Graph.ofLists
    [iDescPay, iAvailIdx, drv0, drv1, drv2, dev0, dev1]
    [(drv2, dev0), (iDescPay, dev1)]
    [(iDescPay, drv0), (iAvailIdx, drv2)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem neg_split_dev_missing_acq_stale_avail_ring :
    ConsistentNoNTA negSplitDevMissingAcqGraph ∧
    SplitDriverOrderingSpec sampleSplitLocs (negSplitDevMissingAcqGraph.thread 1) ∧
    SplitStaleAvailRing sampleSplitLocs 1 2 negSplitDevMissingAcqGraph ∧
    ¬ SplitDeviceAvailReadOrdered sampleSplitLocs (negSplitDevMissingAcqGraph.thread 2) ∧
    ¬ SplitDeviceOrderingSpec sampleSplitLocs (negSplitDevMissingAcqGraph.thread 2) := by
  decide

/-- Negative witness (Split P2, §2.7.8.2 / AMB-13): dropping device `F_rel` permits stale
    used ring / writable payload observation even when driver is conforming. -/
abbrev negSplitDevMissingRelGraph : Graph :=
  let dev0 : Event := ⟨2, 0, .write 5 1 .na⟩
  let dev1 : Event := ⟨2, 1, .write 6 1 .rlx⟩
  let drv0 : Event := ⟨1, 0, .read 6 1 .rlx⟩
  let drv1 : Event := ⟨1, 1, .fence .acq⟩
  let drv2 : Event := ⟨1, 2, .read 5 0 .na⟩
  Graph.ofLists
    [iUsedPay, iUsedIdx, dev0, dev1, drv0, drv1, drv2]
    [(dev1, drv0), (iUsedPay, drv2)]
    [(iUsedPay, dev0), (iUsedIdx, dev1)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem neg_split_dev_missing_rel_stale_used_ring :
    ConsistentNoNTA negSplitDevMissingRelGraph ∧
    SplitDriverOrderingSpec sampleSplitLocs (negSplitDevMissingRelGraph.thread 1) ∧
    SplitStaleUsedRing sampleSplitLocs 1 2 negSplitDevMissingRelGraph ∧
    ¬ SplitDeviceUsedPublishOrdered sampleSplitLocs (negSplitDevMissingRelGraph.thread 2) ∧
    ¬ SplitDeviceOrderingSpec sampleSplitLocs (negSplitDevMissingRelGraph.thread 2) := by
  decide

/-- Negative witness (Split P3, §2.7.7.2 / AMB-13): dropping device `F_sc` between `used.idx`
    and `used_event` permits a lost interrupt even when driver is conforming. -/
abbrev negSplitDevMissingScIrqGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 8 0 .rlx⟩
  let drv1 : Event := ⟨1, 1, .fence .sc⟩
  let drv2 : Event := ⟨1, 2, .read 6 0 .rlx⟩
  let dev0 : Event := ⟨2, 0, .write 6 1 .rlx⟩
  let dev1 : Event := ⟨2, 1, .read 8 1 .rlx⟩
  Graph.ofLists
    [iUsedIdx, iUsedEv, drv0, drv1, drv2, dev0, dev1]
    [(iUsedIdx, drv2), (iUsedEv, dev1)]
    [(iUsedIdx, dev0), (iUsedEv, drv0)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem neg_split_dev_missing_sc_lost_irq :
    ConsistentNoNTA negSplitDevMissingScIrqGraph ∧
    SplitDriverOrderingSpec sampleSplitLocs (negSplitDevMissingScIrqGraph.thread 1) ∧
    SplitLostInterrupt sampleSplitLocs 1 2 negSplitDevMissingScIrqGraph ∧
    ¬ SplitDeviceIrqCheckOrdered sampleSplitLocs (negSplitDevMissingScIrqGraph.thread 2) ∧
    ¬ SplitDeviceOrderingSpec sampleSplitLocs (negSplitDevMissingScIrqGraph.thread 2) := by
  decide

/-- Negative witness (Split P4, §2.7.10.2 / AMB-13): placing device `F_sc` BEFORE the
    `avail_event` suppression store (leaving `W_rlx(avail_event)` and `R_rlx(avail_idx)`
    unordered) permits a lost kick even when driver is conforming. -/
abbrev negSplitDevScBeforeSupprGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 2 1 .rlx⟩
  let drv1 : Event := ⟨1, 1, .fence .sc⟩
  let drv2 : Event := ⟨1, 2, .read 4 1 .rlx⟩
  let dev0 : Event := ⟨2, 0, .fence .sc⟩
  let dev1 : Event := ⟨2, 1, .write 4 0 .rlx⟩
  let dev2 : Event := ⟨2, 2, .read 2 0 .rlx⟩
  Graph.ofLists
    [iAvailIdx, iAvailEv, drv0, drv1, drv2, dev0, dev1, dev2]
    [(iAvailEv, drv2), (iAvailIdx, dev2)]
    [(iAvailIdx, drv0), (iAvailEv, dev1)]
    []

@[oasis "split.ordering.memory_barriers" witness, oasis_helper]
theorem neg_split_dev_sc_before_suppression_lost_kick :
    ConsistentNoNTA negSplitDevScBeforeSupprGraph ∧
    SplitDriverOrderingSpec sampleSplitLocs (negSplitDevScBeforeSupprGraph.thread 1) ∧
    SplitLostKick sampleSplitLocs 1 2 negSplitDevScBeforeSupprGraph ∧
    ¬ SplitDeviceKickCheckOrdered sampleSplitLocs (negSplitDevScBeforeSupprGraph.thread 2) ∧
    ¬ SplitDeviceOrderingSpec sampleSplitLocs (negSplitDevScBeforeSupprGraph.thread 2) := by
  decide

end LeanVirtio
