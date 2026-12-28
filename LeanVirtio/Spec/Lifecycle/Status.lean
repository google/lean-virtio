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
# Device Status Field & Transition Rules (§2.1, §2.4, §3.1, §3.4)

Formalizes the OASIS VIRTIO 1.4 Device Status bits (`ACKNOWLEDGE`, `DRIVER`,
`FEATURES_OK`, `DRIVER_OK`, `SUSPEND`, `DEVICE_NEEDS_RESET`, `FAILED`),
lifecycle phase predicates, `validateStatusWrite`, and its independent
declarative relation `StatusWriteRel`.
-/

module

public import LeanVirtio.Spec.Basic
public import LeanVirtio.Spec.Features
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Transport

/-! ## 1. Device Status Bits & Predicates (§2.1) -/

/-- Device status bit 0: guest OS has found the device (§2.1). -/
def VIRTIO_STATUS_ACKNOWLEDGE : BitVec 8 := 1#8
/-- Device status bit 1: guest OS knows how to drive the device (§2.1). -/
def VIRTIO_STATUS_DRIVER : BitVec 8 := 2#8
/-- Device status bit 2: driver is set up and ready to drive the device (§2.1). -/
def VIRTIO_STATUS_DRIVER_OK : BitVec 8 := 4#8
/-- Device status bit 3: driver acknowledged all understood features (§2.1). -/
def VIRTIO_STATUS_FEATURES_OK : BitVec 8 := 8#8
/-- Device status bit 4: when `VIRTIO_F_SUSPEND` is negotiated, device suspended by driver (§2.1, §3.4). -/
def VIRTIO_STATUS_SUSPEND : BitVec 8 := 16#8
/-- Device status bit 6: device experienced an unrecoverable error (§2.1). -/
def VIRTIO_STATUS_DEVICE_NEEDS_RESET : BitVec 8 := 64#8
/-- Device status bit 7: something went wrong in the guest driver (§2.1). -/
def VIRTIO_STATUS_FAILED : BitVec 8 := 128#8

/-- Bitmask of all defined Device Status bits (§2.1). -/
def VIRTIO_STATUS_KNOWN_MASK : BitVec 8 :=
  VIRTIO_STATUS_ACKNOWLEDGE |||
  VIRTIO_STATUS_DRIVER |||
  VIRTIO_STATUS_DRIVER_OK |||
  VIRTIO_STATUS_FEATURES_OK |||
  VIRTIO_STATUS_SUSPEND |||
  VIRTIO_STATUS_DEVICE_NEEDS_RESET |||
  VIRTIO_STATUS_FAILED

/-- Canonical cumulative status values along normal initialization and suspend/resume (§3.1.1, §3.4). -/
def STATUS_INIT_ACK : BitVec 8 := VIRTIO_STATUS_ACKNOWLEDGE
def STATUS_INIT_DRIVER : BitVec 8 := VIRTIO_STATUS_ACKNOWLEDGE ||| VIRTIO_STATUS_DRIVER
def STATUS_INIT_FEATURES_OK : BitVec 8 :=
  VIRTIO_STATUS_ACKNOWLEDGE ||| VIRTIO_STATUS_DRIVER ||| VIRTIO_STATUS_FEATURES_OK
def STATUS_INIT_DRIVER_OK : BitVec 8 :=
  VIRTIO_STATUS_ACKNOWLEDGE ||| VIRTIO_STATUS_DRIVER |||
  VIRTIO_STATUS_FEATURES_OK ||| VIRTIO_STATUS_DRIVER_OK
/-- Intermediate status while a §3.4 suspend or resume handshake is pending (`DRIVER_OK | SUSPEND`). -/
def STATUS_SUSPENDING : BitVec 8 :=
  STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_SUSPEND
/-- Steady suspended status (`ACKNOWLEDGE | DRIVER | FEATURES_OK | SUSPEND`, `DRIVER_OK = 0`, §3.4). -/
def STATUS_SUSPENDED : BitVec 8 :=
  STATUS_INIT_FEATURES_OK ||| VIRTIO_STATUS_SUSPEND

/-- Test whether status bitmask `status` has `bit` set. -/
def statusHasBit (status bit : BitVec 8) : Bool :=
  (status &&& bit) != 0#8

/-- True iff `status` sets only defined VirtIO 1.4 status bits (§2.1). -/
def statusValidBits (status : BitVec 8) : Bool :=
  (status &&& VIRTIO_STATUS_KNOWN_MASK) == status

/-- High-level lifecycle phase derived from a device status bitmask (§2.1, §3.1, §3.4). -/
inductive LifecyclePhase where
  | reset
  | acknowledged
  | driverLoaded
  | featuresOk
  | driverOk
  | suspending
  | suspended
  | failed
  | needsReset
  deriving DecidableEq, Repr, Inhabited

/-- Pending asynchronous §3.4 suspend/resume transition while `status == STATUS_SUSPENDING`. -/
inductive SuspendTransition where
  | none
  | suspending
  | resuming
  deriving DecidableEq, Repr, Inhabited

/-- Classify a valid status register value into its high-level `LifecyclePhase`. -/
def classifyStatus (status : BitVec 8) : LifecyclePhase :=
  if status == 0#8 then .reset
  else if statusHasBit status VIRTIO_STATUS_FAILED then .failed
  else if statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET then .needsReset
  else if status == STATUS_SUSPENDING then .suspending
  else if status == STATUS_SUSPENDED then .suspended
  else if status == STATUS_INIT_DRIVER_OK then .driverOk
  else if status == STATUS_INIT_FEATURES_OK then .featuresOk
  else if status == STATUS_INIT_DRIVER then .driverLoaded
  else if status == STATUS_INIT_ACK then .acknowledged
  else .failed

/-- Reason a driver status write was rejected by §2.1 / §3.1.1 / §3.4 rules. -/
inductive StatusTransitionError where
  | undefinedBits (raw : Nat)
  | driverWroteDeviceNeedsReset (raw : BitVec 8)
  | clearedBit (curStatus newStatus : BitVec 8)
  | failedRequiresReset (curStatus newStatus : BitVec 8)
  | needsResetRequiresReset (curStatus newStatus : BitVec 8)
  | suspendNotNegotiated (curStatus newStatus : BitVec 8)
  | invalidSequence (curStatus newStatus : BitVec 8)
  deriving DecidableEq, Repr

/-- Outcome of validating a driver write to the `device_status` / `Status` register. -/
inductive StatusWriteResult where
  /-- Writing `0` triggers a full device reset (§2.4). -/
  | reset
  /-- Valid forward monotonic initialization step (§3.1.1). -/
  | advanced (nextStatus : BitVec 8)
  /-- Driver set `SUSPEND` (16) from live `DRIVER_OK` with `VIRTIO_F_SUSPEND` negotiated (§3.4). -/
  | suspendRequested (nextStatus : BitVec 8)
  /-- Driver set `DRIVER_OK` (4) from `STATUS_SUSPENDED` with `VIRTIO_F_SUSPEND` negotiated (§3.4). -/
  | resumeRequested (nextStatus : BitVec 8)
  /-- Driver latched `FAILED` (bit 7) to abort initialization/operation (§2.1.1, §3.1.1). -/
  | failedLatched (nextStatus : BitVec 8)
  /-- Device rejected negotiated features and left `FEATURES_OK` clear (§2.2.2, §3.1.1 step 6). -/
  | featuresOkRejected (nextStatus : BitVec 8)
  /-- Invalid driver status transition rejected without mutating status. -/
  | rejected (err : StatusTransitionError)
  deriving DecidableEq, Repr

/-- Validate a driver write `newStatus` against current status `curStatus`, device acceptance
    `featuresAcceptable` of the staged feature subset, and whether `VIRTIO_F_SUSPEND` (43) was
    negotiated (`suspendNegotiated`, §2.1, §2.2.2, §2.4, §3.1.1, §3.4). -/
def validateStatusWrite
    (curStatus : BitVec 8)
    (newStatus : Nat)
    (featuresAcceptable : Bool)
    (suspendNegotiated : Bool := false) : StatusWriteResult :=
  -- §2.4: Writing exact 0 always requests a device reset.
  if newStatus == 0 then
    .reset
  else if newStatus ≥ 256 then
    .rejected (.undefinedBits newStatus)
  else
    let newB : BitVec 8 := BitVec.ofNat 8 newStatus
    if !statusValidBits newB then
      .rejected (.undefinedBits newStatus)
    else if !statusHasBit curStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
        statusHasBit newB VIRTIO_STATUS_DEVICE_NEEDS_RESET then
      .rejected (.driverWroteDeviceNeedsReset newB)
    -- §2.1.1: The driver MUST NOT clear a device status bit.
    else if (newB &&& curStatus) != curStatus then
      .rejected (.clearedBit curStatus newB)
    -- §2.1.1: Once FAILED is set, the driver MUST reset before re-initializing.
    else if statusHasBit curStatus VIRTIO_STATUS_FAILED then
      .rejected (.failedRequiresReset curStatus newB)
    -- §2.1.1 / §3.1.1: Setting FAILED latches bit 7 without adding new forward bits.
    else if statusHasBit newB VIRTIO_STATUS_FAILED then
      if newB == (curStatus ||| VIRTIO_STATUS_FAILED) then
        .failedLatched newB
      else
        .rejected (.invalidSequence curStatus newB)
    -- §2.1.1: Once DEVICE_NEEDS_RESET is set, no forward transitions until reset.
    else if statusHasBit curStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET then
      .rejected (.needsResetRequiresReset curStatus newB)
    -- §3.1.1 Steps 2, 3, 5, 8: strict monotonic initialization progression.
    else if curStatus == 0#8 && newB == STATUS_INIT_ACK then
      .advanced STATUS_INIT_ACK
    else if curStatus == STATUS_INIT_ACK && newB == STATUS_INIT_DRIVER then
      .advanced STATUS_INIT_DRIVER
    else if curStatus == STATUS_INIT_DRIVER && newB == STATUS_INIT_FEATURES_OK then
      if featuresAcceptable then
        .advanced STATUS_INIT_FEATURES_OK
      else
        .featuresOkRejected curStatus
    else if curStatus == STATUS_INIT_FEATURES_OK && newB == STATUS_INIT_DRIVER_OK then
      .advanced STATUS_INIT_DRIVER_OK
    -- §3.4: Driver initiates Device Suspend from live DRIVER_OK by setting SUSPEND (16).
    else if curStatus == STATUS_INIT_DRIVER_OK && newB == STATUS_SUSPENDING then
      if suspendNegotiated then
        .suspendRequested STATUS_SUSPENDING
      else
        .rejected (.suspendNotNegotiated curStatus newB)
    -- §3.4: Driver initiates Device Resume from STATUS_SUSPENDED by setting DRIVER_OK (4).
    else if curStatus == STATUS_SUSPENDED && newB == STATUS_SUSPENDING then
      if suspendNegotiated then
        .resumeRequested STATUS_SUSPENDING
      else
        .rejected (.suspendNotNegotiated curStatus newB)
    else
      .rejected (.invalidSequence curStatus newB)

/-- True iff the device is live (`DRIVER_OK` set and none of `SUSPEND`, `FAILED`, or `DEVICE_NEEDS_RESET`). -/
def isDeviceLive (status : BitVec 8) : Bool :=
  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-- True iff the device is fully suspended (`SUSPEND` set, `DRIVER_OK` clear, neither `FAILED`
    nor `DEVICE_NEEDS_RESET`, §3.4). -/
def isDeviceSuspended (status : BitVec 8) : Bool :=
  statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_DRIVER_OK &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-- True iff the device is in the §3.4.2 suspending drain phase: `DRIVER_OK` and `SUSPEND`
    are both set, neither `FAILED` nor `DEVICE_NEEDS_RESET` is set, and
    `suspendTransition = .suspending` (draining already in-flight buffers and used-buffer
    notifications before clearing `DRIVER_OK` to present `STATUS_SUSPENDED`). -/
def isDeviceSuspendingDrain (status : BitVec 8) (trans : SuspendTransition) : Bool :=
  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&
  statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
  (trans == .suspending)

/-- True iff the device is in a §3.4 suspend/resume period where configuration-change
    notifications MUST NOT be delivered immediately and MUST instead be deferred until
    resume completes: fully suspended (`isDeviceSuspended`), actively suspending
    (`SUSPEND` set with `trans = .suspending`), or actively resuming (`SUSPEND` set with
    `trans = .resuming`), excluding `FAILED` and `DEVICE_NEEDS_RESET`. -/
def isDeviceConfigChangeDeferred (status : BitVec 8) (trans : SuspendTransition) : Bool :=
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
  (isDeviceSuspended status ||
    (statusHasBit status VIRTIO_STATUS_SUSPEND &&
      (trans == .suspending || trans == .resuming)))

/-- True iff per-queue reset (`queue_reset = 1` / `QueueReset = 1` / `.completeQueueReset`)
    is permitted by `status` (§2.1, §2.6.1, §3.4): forbidden while `SUSPEND`, `FAILED`,
    or `DEVICE_NEEDS_RESET` is set. -/
def canResetQueueStatus (status : BitVec 8) : Bool :=
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-- True iff driver feature bits may be written (§3.1.1 steps 4–5: after `DRIVER`, before `FEATURES_OK`). -/
def canWriteDriverFeatures (status : BitVec 8) : Bool :=
  statusHasBit status VIRTIO_STATUS_DRIVER &&
  !statusHasBit status VIRTIO_STATUS_FEATURES_OK &&
  !statusHasBit status VIRTIO_STATUS_DRIVER_OK &&
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-- True iff device-specific configuration space may be read (§2.5.2: allowed before `FEATURES_OK`). -/
def canReadConfigSpace (status : BitVec 8) : Bool :=
  !statusHasBit status VIRTIO_STATUS_FAILED

/-- True iff device-specific configuration space may be written (§3.1.1 step 4 vs step 7, §3.4.1, §3.4.2):
    forbidden once `SUSPEND` (16), `FAILED`, or `DEVICE_NEEDS_RESET` is set. -/
def canWriteConfigSpace (status : BitVec 8) : Bool :=
  statusHasBit status VIRTIO_STATUS_FEATURES_OK &&
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-! ## 4. Independent Declarative Status & Lifecycle Relations (§2.1–§2.4, §3.1, §3.4) -/

/-- Independent multi-constructor declarative relation for `validateStatusWrite`
    (§2.1, §2.2.2, §2.4, §3.1.1, §3.4). -/
inductive StatusWriteRel : BitVec 8 → Nat → Bool → Bool → StatusWriteResult → Prop where
  | reset (cur : BitVec 8) (acc suspNeg : Bool) :
      StatusWriteRel cur 0 acc suspNeg .reset
  | err_undefined_bits {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hUndef : ¬ (newS < 256 ∧ statusValidBits (BitVec.ofNat 8 newS) = true)) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.undefinedBits newS))
  | err_driver_wrote_needs_reset {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hLt : newS < 256)
      (hValid : statusValidBits (BitVec.ofNat 8 newS) = true)
      (hCurNoNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hNewNr : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.driverWroteDeviceNeedsReset (BitVec.ofNat 8 newS)))
  | err_cleared_bit {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hLt : newS < 256)
      (hValid : statusValidBits (BitVec.ofNat 8 newS) = true)
      (hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
               statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hCleared : (BitVec.ofNat 8 newS &&& cur) ≠ cur) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.clearedBit cur (BitVec.ofNat 8 newS)))
  | err_after_failed {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hLt : newS < 256)
      (hValid : statusValidBits (BitVec.ofNat 8 newS) = true)
      (hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
               statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hMono : (BitVec.ofNat 8 newS &&& cur) = cur)
      (hCurFailed : statusHasBit cur VIRTIO_STATUS_FAILED = true) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.failedRequiresReset cur (BitVec.ofNat 8 newS)))
  | latch_failed {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hLt : newS < 256)
      (hValid : statusValidBits (BitVec.ofNat 8 newS) = true)
      (hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
               statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hMono : (BitVec.ofNat 8 newS &&& cur) = cur)
      (hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false)
      (hNewFail : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_FAILED = true)
      (hExact : BitVec.ofNat 8 newS = (cur ||| VIRTIO_STATUS_FAILED)) :
      StatusWriteRel cur newS acc suspNeg (.failedLatched (BitVec.ofNat 8 newS))
  | err_failed_with_extra_bits {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hLt : newS < 256)
      (hValid : statusValidBits (BitVec.ofNat 8 newS) = true)
      (hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
               statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hMono : (BitVec.ofNat 8 newS &&& cur) = cur)
      (hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false)
      (hNewFail : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_FAILED = true)
      (hNotExact : BitVec.ofNat 8 newS ≠ (cur ||| VIRTIO_STATUS_FAILED)) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.invalidSequence cur (BitVec.ofNat 8 newS)))
  | err_after_needs_reset {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hLt : newS < 256)
      (hValid : statusValidBits (BitVec.ofNat 8 newS) = true)
      (hMono : (BitVec.ofNat 8 newS &&& cur) = cur)
      (hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false)
      (hNewNoFail : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_FAILED = false)
      (hCurNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.needsResetRequiresReset cur (BitVec.ofNat 8 newS)))
  | advance_ack (acc suspNeg : Bool) :
      StatusWriteRel 0#8 STATUS_INIT_ACK.toNat acc suspNeg (.advanced STATUS_INIT_ACK)
  | advance_driver (acc suspNeg : Bool) :
      StatusWriteRel STATUS_INIT_ACK STATUS_INIT_DRIVER.toNat acc suspNeg (.advanced STATUS_INIT_DRIVER)
  | advance_features_ok (suspNeg : Bool) :
      StatusWriteRel STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true suspNeg (.advanced STATUS_INIT_FEATURES_OK)
  | reject_features_ok (suspNeg : Bool) :
      StatusWriteRel STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false suspNeg (.featuresOkRejected STATUS_INIT_DRIVER)
  | advance_driver_ok (acc suspNeg : Bool) :
      StatusWriteRel STATUS_INIT_FEATURES_OK STATUS_INIT_DRIVER_OK.toNat acc suspNeg (.advanced STATUS_INIT_DRIVER_OK)
  | request_suspend (acc : Bool) :
      StatusWriteRel STATUS_INIT_DRIVER_OK STATUS_SUSPENDING.toNat acc true (.suspendRequested STATUS_SUSPENDING)
  | err_suspend_not_negotiated (acc : Bool) :
      StatusWriteRel STATUS_INIT_DRIVER_OK STATUS_SUSPENDING.toNat acc false
        (.rejected (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING))
  | request_resume (acc : Bool) :
      StatusWriteRel STATUS_SUSPENDED STATUS_SUSPENDING.toNat acc true (.resumeRequested STATUS_SUSPENDING)
  | err_resume_not_negotiated (acc : Bool) :
      StatusWriteRel STATUS_SUSPENDED STATUS_SUSPENDING.toNat acc false
        (.rejected (.suspendNotNegotiated STATUS_SUSPENDED STATUS_SUSPENDING))
  | err_invalid_sequence {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hLt : newS < 256)
      (hValid : statusValidBits (BitVec.ofNat 8 newS) = true)
      (hCurNoNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hNewNoNr : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hMono : (BitVec.ofNat 8 newS &&& cur) = cur)
      (hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false)
      (hNewNoFail : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_FAILED = false)
      (hNotAck : ¬ (cur = 0#8 ∧ BitVec.ofNat 8 newS = STATUS_INIT_ACK))
      (hNotDrv : ¬ (cur = STATUS_INIT_ACK ∧ BitVec.ofNat 8 newS = STATUS_INIT_DRIVER))
      (hNotFok : ¬ (cur = STATUS_INIT_DRIVER ∧ BitVec.ofNat 8 newS = STATUS_INIT_FEATURES_OK))
      (hNotDok : ¬ (cur = STATUS_INIT_FEATURES_OK ∧ BitVec.ofNat 8 newS = STATUS_INIT_DRIVER_OK))
      (hNotSusp : ¬ (cur = STATUS_INIT_DRIVER_OK ∧ BitVec.ofNat 8 newS = STATUS_SUSPENDING))
      (hNotRes : ¬ (cur = STATUS_SUSPENDED ∧ BitVec.ofNat 8 newS = STATUS_SUSPENDING)) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.invalidSequence cur (BitVec.ofNat 8 newS)))

/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.status.monotonic_init" definition] StatusWriteRel
attribute [oasis "lifecycle.status.monotonic_init" definition] statusValidBits
attribute [oasis "lifecycle.status.monotonic_init" decision] validateStatusWrite
attribute [oasis "lifecycle.status.monotonic_init" decision] classifyStatus
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" definition] StatusWriteRel
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" definition] VIRTIO_STATUS_FAILED
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" definition] VIRTIO_STATUS_DEVICE_NEEDS_RESET
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" decision] validateStatusWrite
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" decision] isDeviceLive
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" definition] VIRTIO_STATUS_DRIVER_OK
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" decision] isDeviceLive
attribute [oasis "lifecycle.notify.no_before_driver_ok" definition] isDeviceLive
attribute [oasis "lifecycle.features.device_offered_and_features_ok" definition] StatusWriteRel
attribute [oasis "lifecycle.features.device_offered_and_features_ok" decision] validateStatusWrite
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] canWriteDriverFeatures
attribute [oasis "lifecycle.features.immutable_after_features_ok" definition] canWriteDriverFeatures
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" definition] StatusWriteRel
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" decision] validateStatusWrite
attribute [oasis "config.access.pre_features_ok_read_only" definition] canReadConfigSpace
attribute [oasis "config.access.pre_features_ok_read_only" definition] canWriteConfigSpace
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] VIRTIO_STATUS_SUSPEND
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] STATUS_SUSPENDING
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] STATUS_SUSPENDED
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] isDeviceSuspended
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] StatusWriteRel
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] validateStatusWrite
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] classifyStatus
attribute [oasis "lifecycle.suspend.driver_quiescence" definition] isDeviceLive
attribute [oasis "lifecycle.suspend.driver_quiescence" definition] canWriteConfigSpace
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] isDeviceLive
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] canWriteConfigSpace
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" definition] StatusWriteRel
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" decision] validateStatusWrite
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] isDeviceSuspended
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] isDeviceConfigChangeDeferred
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] canWriteConfigSpace
attribute [oasis "lifecycle.suspend.device_ignore_config_writes_while_suspended" interpretation] canWriteConfigSpace
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] isDeviceConfigChangeDeferred
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" definition] SuspendTransition
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] isDeviceSuspendingDrain

end LeanVirtio.Transport
