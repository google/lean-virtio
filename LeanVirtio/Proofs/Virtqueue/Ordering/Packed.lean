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
# Packed Virtqueue Weak-Memory Safety Proofs & Fence-Necessity Witnesses (§2.8)

1. Headline universal safety theorems over arbitrary `Graph`s under `ConsistentNoNTA`:
   - `packed_reference_device_no_lost_kick`
   - `packed_reference_device_no_lost_interrupt`
   - `packed_reference_device_no_stale_avail_ring`
   - `packed_reference_device_no_stale_used_ring`
   - `packed_reference_device_safe`
2. Kernel-checked `decide` positive witnesses (`pos_packed_*`) and minimal single-fence
   violation negative witnesses (`neg_packed_*`), including the exact
   "`F_sc` placed before the suppression store" `SB` lost-kick shape.
-/

module

public import LeanVirtio.Spec.Virtqueue.Ordering.Packed
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract

@[expose] public section

namespace LeanVirtio

open LeanVirtio.Memory.RC11

private theorem descFlags_isCtrl (L : PackedLocs) : L.isControlLoc L.descFlags = true := by
  simp [PackedLocs.isControlLoc]

/-! ## 1. Accepted-Trace Normative Driver Ordering Theorems -/

/-- OASIS §2.8.21.1.1 (`MUST`, accepted-trace soundness): any driver trace accepted by
    `packedDriverOrderingCheck` separates every descriptor or readable-payload write before a
    descriptor `flags` update with a suitable barrier (`Mode.isRel`).
    States a property of accepted traces only, not barrier generation by a concrete driver. -/
@[oasis "packed.ordering.memory_barriers" obligation]
theorem packed_avail_publish_ordered {L : PackedLocs} {tr : List Label}
    (h_ok : packedDriverOrderingCheck L tr = true) :
    PackedDriverPublishOrdered L tr :=
  ((packedDriverOrderingCheck_iff L tr).mp h_ok).2.1

/-- OASIS §2.8.21.3.1 (`MUST`, accepted-trace soundness): any driver trace accepted by
    `packedDriverOrderingCheck` separates every descriptor `flags` write before a read of the
    Device Event Suppression structure with a suitable barrier (`Mode.isSc`).
    States a property of accepted traces only, not barrier generation by a concrete driver. -/
@[oasis "packed.ordering.memory_barriers" obligation]
theorem packed_kick_check_ordered {L : PackedLocs} {tr : List Label}
    (h_ok : packedDriverOrderingCheck L tr = true) :
    PackedDriverKickCheckOrdered L tr :=
  ((packedDriverOrderingCheck_iff L tr).mp h_ok).2.2.1

/-! ## 2. Universal Ordering Lemmas (`ConsistentNoNTA`, `AMB-13`/§2.8.22, Private) -/

/-- Any conforming driver paired with the Packed reference device never suffers a lost
    available-buffer kick under `ConsistentNoNTA` (§2.8.14, §2.8.15, §2.8.21.3.1). -/
@[oasis_helper] theorem packed_reference_device_no_lost_kick {G : Graph} {L : PackedLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : PackedDriverOrderingSpec L (G.thread drvTid))
    (hDev : PackedDeviceOrderingSpec L (G.thread devTid)) :
    ¬ PackedLostKick L drvTid devTid G :=
  staleSBOutcome_false_of_fences hc
    (isWriteAt_fence_false L.descFlags) (isReadAt_fence_false L.descFlags)
    (isWriteAt_fence_false L.devSuppr) (isReadAt_fence_false L.devSuppr)
    hDrv.2.2.1 hDev.2.2.2.2

/-- Any conforming driver paired with the Packed reference device never suffers a lost
    used-buffer interrupt under `ConsistentNoNTA` (§2.8.15, §2.8.22). -/
@[oasis_helper] theorem packed_reference_device_no_lost_interrupt {G : Graph} {L : PackedLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : PackedDriverOrderingSpec L (G.thread drvTid))
    (hDev : PackedDeviceOrderingSpec L (G.thread devTid)) :
    ¬ PackedLostInterrupt L drvTid devTid G :=
  staleSBOutcome_false_of_fences hc
    (isWriteAt_fence_false L.descFlags) (isReadAt_fence_false L.descFlags)
    (isWriteAt_fence_false L.drvSuppr) (isReadAt_fence_false L.drvSuppr)
    hDev.2.2.2.1 hDrv.2.2.2.2

/-- Any conforming driver paired with the Packed reference device never observes a stale
    descriptor field or readable buffer under `ConsistentNoNTA` (§2.8.15, §2.8.21.1.1). -/
@[oasis_helper] theorem packed_reference_device_no_stale_avail_ring {G : Graph} {L : PackedLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : PackedDriverOrderingSpec L (G.thread drvTid))
    (hDev : PackedDeviceOrderingSpec L (G.thread devTid)) :
    ¬ PackedStaleAvailRing L drvTid devTid G :=
  staleMPOutcome_false_of_fences hc
    (isWriteAt_fence_false L.descPayload) (isWriteAt_fence_false L.descFlags)
    (isReadAt_fence_false L.descFlags) (isReadAt_fence_false L.descPayload)
    hDrv.1 hDev.1
    (fun _ h => ⟨L.descFlags, descFlags_isCtrl L, h⟩)
    (fun _ h => ⟨L.descFlags, descFlags_isCtrl L, h⟩)
    hDrv.2.1 hDev.2.1

/-- Any conforming driver paired with the Packed reference device never observes a stale
    completed descriptor or writable buffer under `ConsistentNoNTA` (§2.8.15, §2.8.22). -/
@[oasis_helper] theorem packed_reference_device_no_stale_used_ring {G : Graph} {L : PackedLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : PackedDriverOrderingSpec L (G.thread drvTid))
    (hDev : PackedDeviceOrderingSpec L (G.thread devTid)) :
    ¬ PackedStaleUsedRing L drvTid devTid G :=
  staleMPOutcome_false_of_fences hc
    (isWriteAt_fence_false L.usedPayload) (isWriteAt_fence_false L.descFlags)
    (isReadAt_fence_false L.descFlags) (isReadAt_fence_false L.usedPayload)
    hDev.1 hDrv.1
    (fun _ h => ⟨L.descFlags, descFlags_isCtrl L, h⟩)
    (fun _ h => ⟨L.descFlags, descFlags_isCtrl L, h⟩)
    hDev.2.2.1 hDrv.2.2.2.1

/-- Combined Packed Virtqueue ordering safety theorem: no lost kick, no lost interrupt, and
    no stale ring observation occurs when driver and reference device follow their ordering
    disciplines under `ConsistentNoNTA`. -/
@[oasis_helper] theorem packed_reference_device_safe {G : Graph} {L : PackedLocs} {drvTid devTid : Nat}
    (hc : ConsistentNoNTA G)
    (hDrv : PackedDriverOrderingSpec L (G.thread drvTid))
    (hDev : PackedDeviceOrderingSpec L (G.thread devTid)) :
    ¬ PackedBadOutcome L drvTid devTid G := by
  rintro (hKick | hIrq | hAvail | hUsed)
  · exact packed_reference_device_no_lost_kick hc hDrv hDev hKick
  · exact packed_reference_device_no_lost_interrupt hc hDrv hDev hIrq
  · exact packed_reference_device_no_stale_avail_ring hc hDrv hDev hAvail
  · exact packed_reference_device_no_stale_used_ring hc hDrv hDev hUsed

/-! ## 2. Positive Conforming Witnesses (`by decide`) -/

def samplePackedLocs : PackedLocs :=
  { descPayload := 10
    descFlags   := 11
    devSuppr    := 12
    usedPayload := 13
    drvSuppr    := 14 }

abbrev piDescPay   : Event := ⟨initTid, 0, .write 10 0 .na⟩
abbrev piDescFlags : Event := ⟨initTid, 1, .write 11 0 .na⟩
abbrev piDevSuppr  : Event := ⟨initTid, 2, .write 12 1 .na⟩
abbrev piUsedPay   : Event := ⟨initTid, 3, .write 13 0 .na⟩
abbrev piDrvSuppr  : Event := ⟨initTid, 4, .write 14 1 .na⟩

/-- Conforming Packed available-side witness covering P5 (publish MP) and P8 (kick SB). -/
abbrev posPackedAvailGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 10 42 .na⟩
  let drv1 : Event := ⟨1, 1, .fence .rel⟩
  let drv2 : Event := ⟨1, 2, .write 11 1 .rlx⟩
  let drv3 : Event := ⟨1, 3, .fence .sc⟩
  let drv4 : Event := ⟨1, 4, .read 12 0 .rlx⟩
  let dev0 : Event := ⟨2, 0, .write 12 0 .rlx⟩
  let dev1 : Event := ⟨2, 1, .fence .sc⟩
  let dev2 : Event := ⟨2, 2, .read 11 1 .rlx⟩
  let dev3 : Event := ⟨2, 3, .fence .acq⟩
  let dev4 : Event := ⟨2, 4, .read 10 42 .na⟩
  Graph.ofLists
    [piDescPay, piDescFlags, piDevSuppr, drv0, drv1, drv2, drv3, drv4, dev0, dev1, dev2, dev3, dev4]
    [(dev0, drv4), (drv2, dev2), (drv0, dev4)]
    [(piDescPay, drv0), (piDescFlags, drv2), (piDevSuppr, dev0)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem pos_packed_avail_ordering_conforming :
    ConsistentNoNTA posPackedAvailGraph ∧
    PackedDriverOrderingSpec samplePackedLocs (posPackedAvailGraph.thread 1) ∧
    PackedDeviceOrderingSpec samplePackedLocs (posPackedAvailGraph.thread 2) := by
  decide

/-- Conforming Packed used-side witness covering P6 (completion MP) and P7 (IRQ SB). -/
abbrev posPackedUsedGraph : Graph :=
  let dev0 : Event := ⟨2, 0, .write 13 99 .na⟩
  let dev1 : Event := ⟨2, 1, .fence .rel⟩
  let dev2 : Event := ⟨2, 2, .write 11 3 .rlx⟩
  let dev3 : Event := ⟨2, 3, .fence .sc⟩
  let dev4 : Event := ⟨2, 4, .read 14 0 .rlx⟩
  let drv0 : Event := ⟨1, 0, .write 14 0 .rlx⟩
  let drv1 : Event := ⟨1, 1, .fence .sc⟩
  let drv2 : Event := ⟨1, 2, .read 11 3 .rlx⟩
  let drv3 : Event := ⟨1, 3, .fence .acq⟩
  let drv4 : Event := ⟨1, 4, .read 13 99 .na⟩
  Graph.ofLists
    [piUsedPay, piDescFlags, piDrvSuppr, dev0, dev1, dev2, dev3, dev4, drv0, drv1, drv2, drv3, drv4]
    [(drv0, dev4), (dev2, drv2), (dev0, drv4)]
    [(piUsedPay, dev0), (piDescFlags, dev2), (piDrvSuppr, drv0)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem pos_packed_used_ordering_conforming :
    ConsistentNoNTA posPackedUsedGraph ∧
    PackedDriverOrderingSpec samplePackedLocs (posPackedUsedGraph.thread 1) ∧
    PackedDeviceOrderingSpec samplePackedLocs (posPackedUsedGraph.thread 2) := by
  decide

/-! ## 3. Fence-Necessity Negative Witnesses (`by decide`) -/

/-- Negative witness (Packed P5, §2.8.21.1.1): dropping driver `F_rel` permits device stale
    descriptor/payload observation while device discipline holds. -/
abbrev negPackedDrvMissingRelGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 10 1 .na⟩
  let drv1 : Event := ⟨1, 1, .write 11 1 .rlx⟩
  let dev0 : Event := ⟨2, 0, .read 11 1 .rlx⟩
  let dev1 : Event := ⟨2, 1, .fence .acq⟩
  let dev2 : Event := ⟨2, 2, .read 10 0 .na⟩
  Graph.ofLists
    [piDescPay, piDescFlags, drv0, drv1, dev0, dev1, dev2]
    [(drv1, dev0), (piDescPay, dev2)]
    [(piDescPay, drv0), (piDescFlags, drv1)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem neg_packed_drv_missing_rel_stale_avail_ring :
    ConsistentNoNTA negPackedDrvMissingRelGraph ∧
    PackedDeviceOrderingSpec samplePackedLocs (negPackedDrvMissingRelGraph.thread 2) ∧
    PackedStaleAvailRing samplePackedLocs 1 2 negPackedDrvMissingRelGraph ∧
    ¬ PackedDriverPublishOrdered samplePackedLocs (negPackedDrvMissingRelGraph.thread 1) ∧
    ¬ PackedDriverOrderingSpec samplePackedLocs (negPackedDrvMissingRelGraph.thread 1) := by
  decide

/-- Negative witness (Packed P8, §2.8.21.3.1): dropping driver `F_sc` permits lost kick while
    device discipline holds. -/
abbrev negPackedDrvMissingScGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 11 1 .rlx⟩
  let drv1 : Event := ⟨1, 1, .read 12 1 .rlx⟩
  let dev0 : Event := ⟨2, 0, .write 12 0 .rlx⟩
  let dev1 : Event := ⟨2, 1, .fence .sc⟩
  let dev2 : Event := ⟨2, 2, .read 11 0 .rlx⟩
  Graph.ofLists
    [piDescFlags, piDevSuppr, drv0, drv1, dev0, dev1, dev2]
    [(piDevSuppr, drv1), (piDescFlags, dev2)]
    [(piDescFlags, drv0), (piDevSuppr, dev0)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem neg_packed_drv_missing_sc_lost_kick :
    ConsistentNoNTA negPackedDrvMissingScGraph ∧
    PackedDeviceOrderingSpec samplePackedLocs (negPackedDrvMissingScGraph.thread 2) ∧
    PackedLostKick samplePackedLocs 1 2 negPackedDrvMissingScGraph ∧
    ¬ PackedDriverKickCheckOrdered samplePackedLocs (negPackedDrvMissingScGraph.thread 1) ∧
    ¬ PackedDriverOrderingSpec samplePackedLocs (negPackedDrvMissingScGraph.thread 1) := by
  decide

/-- Negative witness (Packed P6, §2.8.22): dropping driver `F_acq` permits stale completion
    descriptor/payload observation while device discipline holds. -/
abbrev negPackedDrvMissingAcqGraph : Graph :=
  let dev0 : Event := ⟨2, 0, .write 13 1 .na⟩
  let dev1 : Event := ⟨2, 1, .fence .rel⟩
  let dev2 : Event := ⟨2, 2, .write 11 3 .rlx⟩
  let drv0 : Event := ⟨1, 0, .read 11 3 .rlx⟩
  let drv1 : Event := ⟨1, 1, .read 13 0 .na⟩
  Graph.ofLists
    [piUsedPay, piDescFlags, dev0, dev1, dev2, drv0, drv1]
    [(dev2, drv0), (piUsedPay, drv1)]
    [(piUsedPay, dev0), (piDescFlags, dev2)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem neg_packed_drv_missing_acq_stale_used_ring :
    ConsistentNoNTA negPackedDrvMissingAcqGraph ∧
    PackedDeviceOrderingSpec samplePackedLocs (negPackedDrvMissingAcqGraph.thread 2) ∧
    PackedStaleUsedRing samplePackedLocs 1 2 negPackedDrvMissingAcqGraph ∧
    ¬ PackedDriverUsedReadOrdered samplePackedLocs (negPackedDrvMissingAcqGraph.thread 1) ∧
    ¬ PackedDriverOrderingSpec samplePackedLocs (negPackedDrvMissingAcqGraph.thread 1) := by
  decide

/-- Negative witness (Packed P7, §2.8.22): dropping driver `F_sc` between enabling Driver Event
    Suppression and re-reading `d.flags` permits a lost interrupt while device discipline holds. -/
abbrev negPackedDrvMissingScIrqGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 14 0 .rlx⟩
  let drv1 : Event := ⟨1, 1, .read 11 0 .rlx⟩
  let dev0 : Event := ⟨2, 0, .write 11 3 .rlx⟩
  let dev1 : Event := ⟨2, 1, .fence .sc⟩
  let dev2 : Event := ⟨2, 2, .read 14 1 .rlx⟩
  Graph.ofLists
    [piDescFlags, piDrvSuppr, drv0, drv1, dev0, dev1, dev2]
    [(piDescFlags, drv1), (piDrvSuppr, dev2)]
    [(piDescFlags, dev0), (piDrvSuppr, drv0)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem neg_packed_drv_missing_sc_lost_irq :
    ConsistentNoNTA negPackedDrvMissingScIrqGraph ∧
    PackedDeviceOrderingSpec samplePackedLocs (negPackedDrvMissingScIrqGraph.thread 2) ∧
    PackedLostInterrupt samplePackedLocs 1 2 negPackedDrvMissingScIrqGraph ∧
    ¬ PackedDriverIrqEnableOrdered samplePackedLocs (negPackedDrvMissingScIrqGraph.thread 1) ∧
    ¬ PackedDriverOrderingSpec samplePackedLocs (negPackedDrvMissingScIrqGraph.thread 1) := by
  decide

/-- Negative witness (Packed P5, §2.8.15 / AMB-13): dropping device `F_acq` permits stale
    descriptor/payload observation even when driver is conforming. -/
abbrev negPackedDevMissingAcqGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 10 1 .na⟩
  let drv1 : Event := ⟨1, 1, .fence .rel⟩
  let drv2 : Event := ⟨1, 2, .write 11 1 .rlx⟩
  let dev0 : Event := ⟨2, 0, .read 11 1 .rlx⟩
  let dev1 : Event := ⟨2, 1, .read 10 0 .na⟩
  Graph.ofLists
    [piDescPay, piDescFlags, drv0, drv1, drv2, dev0, dev1]
    [(drv2, dev0), (piDescPay, dev1)]
    [(piDescPay, drv0), (piDescFlags, drv2)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem neg_packed_dev_missing_acq_stale_avail_ring :
    ConsistentNoNTA negPackedDevMissingAcqGraph ∧
    PackedDriverOrderingSpec samplePackedLocs (negPackedDevMissingAcqGraph.thread 1) ∧
    PackedStaleAvailRing samplePackedLocs 1 2 negPackedDevMissingAcqGraph ∧
    ¬ PackedDeviceAvailReadOrdered samplePackedLocs (negPackedDevMissingAcqGraph.thread 2) ∧
    ¬ PackedDeviceOrderingSpec samplePackedLocs (negPackedDevMissingAcqGraph.thread 2) := by
  decide

/-- Negative witness (Packed P6, §2.8.15 / AMB-13): dropping device `F_rel` permits stale
    completed descriptor/payload observation even when driver is conforming. -/
abbrev negPackedDevMissingRelGraph : Graph :=
  let dev0 : Event := ⟨2, 0, .write 13 1 .na⟩
  let dev1 : Event := ⟨2, 1, .write 11 3 .rlx⟩
  let drv0 : Event := ⟨1, 0, .read 11 3 .rlx⟩
  let drv1 : Event := ⟨1, 1, .fence .acq⟩
  let drv2 : Event := ⟨1, 2, .read 13 0 .na⟩
  Graph.ofLists
    [piUsedPay, piDescFlags, dev0, dev1, drv0, drv1, drv2]
    [(dev1, drv0), (piUsedPay, drv2)]
    [(piUsedPay, dev0), (piDescFlags, dev1)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem neg_packed_dev_missing_rel_stale_used_ring :
    ConsistentNoNTA negPackedDevMissingRelGraph ∧
    PackedDriverOrderingSpec samplePackedLocs (negPackedDevMissingRelGraph.thread 1) ∧
    PackedStaleUsedRing samplePackedLocs 1 2 negPackedDevMissingRelGraph ∧
    ¬ PackedDeviceUsedPublishOrdered samplePackedLocs (negPackedDevMissingRelGraph.thread 2) ∧
    ¬ PackedDeviceOrderingSpec samplePackedLocs (negPackedDevMissingRelGraph.thread 2) := by
  decide

/-- Negative witness (Packed P7, §2.8.15 / AMB-13): dropping device `F_sc` between flipping
    `USED` in `d.flags` and reading Driver Event Suppression permits a lost interrupt even when
    driver is conforming. -/
abbrev negPackedDevMissingScIrqGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 14 0 .rlx⟩
  let drv1 : Event := ⟨1, 1, .fence .sc⟩
  let drv2 : Event := ⟨1, 2, .read 11 0 .rlx⟩
  let dev0 : Event := ⟨2, 0, .write 11 3 .rlx⟩
  let dev1 : Event := ⟨2, 1, .read 14 1 .rlx⟩
  Graph.ofLists
    [piDescFlags, piDrvSuppr, drv0, drv1, drv2, dev0, dev1]
    [(piDescFlags, drv2), (piDrvSuppr, dev1)]
    [(piDescFlags, dev0), (piDrvSuppr, drv0)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem neg_packed_dev_missing_sc_lost_irq :
    ConsistentNoNTA negPackedDevMissingScIrqGraph ∧
    PackedDriverOrderingSpec samplePackedLocs (negPackedDevMissingScIrqGraph.thread 1) ∧
    PackedLostInterrupt samplePackedLocs 1 2 negPackedDevMissingScIrqGraph ∧
    ¬ PackedDeviceIrqCheckOrdered samplePackedLocs (negPackedDevMissingScIrqGraph.thread 2) ∧
    ¬ PackedDeviceOrderingSpec samplePackedLocs (negPackedDevMissingScIrqGraph.thread 2) := by
  decide

/-- Negative witness (Packed P8, §2.8.14 / §2.8.15 / AMB-13): placing device `F_sc` BEFORE
    the Device Event Suppression store (leaving `W_rlx(devSuppr)` and `R_rlx(descFlags)`
    unordered) permits a lost kick even when driver is conforming. -/
abbrev negPackedDevScBeforeSupprGraph : Graph :=
  let drv0 : Event := ⟨1, 0, .write 11 1 .rlx⟩
  let drv1 : Event := ⟨1, 1, .fence .sc⟩
  let drv2 : Event := ⟨1, 2, .read 12 1 .rlx⟩
  let dev0 : Event := ⟨2, 0, .fence .sc⟩
  let dev1 : Event := ⟨2, 1, .write 12 0 .rlx⟩
  let dev2 : Event := ⟨2, 2, .read 11 0 .rlx⟩
  Graph.ofLists
    [piDescFlags, piDevSuppr, drv0, drv1, drv2, dev0, dev1, dev2]
    [(piDevSuppr, drv2), (piDescFlags, dev2)]
    [(piDescFlags, drv0), (piDevSuppr, dev1)]
    []

@[oasis "packed.ordering.memory_barriers" witness, oasis_helper]
theorem neg_packed_dev_sc_before_suppression_lost_kick :
    ConsistentNoNTA negPackedDevScBeforeSupprGraph ∧
    PackedDriverOrderingSpec samplePackedLocs (negPackedDevScBeforeSupprGraph.thread 1) ∧
    PackedLostKick samplePackedLocs 1 2 negPackedDevScBeforeSupprGraph ∧
    ¬ PackedDeviceKickCheckOrdered samplePackedLocs (negPackedDevScBeforeSupprGraph.thread 2) ∧
    ¬ PackedDeviceOrderingSpec samplePackedLocs (negPackedDevScBeforeSupprGraph.thread 2) := by
  decide

end LeanVirtio
