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
# Transport-Agnostic Lifecycle State Machine & Driver Notifications (§2.1–§2.4, §2.9, §3.1–§3.4)

Formalizes §2.9 Driver Notification payload encoding/decoding (`VIRTIO_F_NOTIFICATION_DATA`)
and the standalone transport-agnostic device lifecycle FSM (`stepLifecycle`,
`LifecycleStepRel`, `runLifecycleTrace`) covering initialization (§3.1), device reset
(§2.4), and device suspend/resume (§3.4).
-/

module

public import LeanVirtio.Spec.Basic
public import LeanVirtio.Spec.Features
public import LeanVirtio.Spec.Lifecycle.Status
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Transport

/-! ## 3. Driver Notification Payload (§2.9) -/

/-- Decoded payload of a driver available-buffer notification (§2.9, §4.1.5.2, §4.2.3.3). -/
structure DriverNotifyPayload where
  /-- Virtqueue index (or `queue_notif_config_data` when `VIRTIO_F_NOTIF_CONFIG_DATA` is set). -/
  vqId     : Nat
  /-- 15-bit ring offset (low 15 bits of `avail.idx` for Split; slot offset for Packed). -/
  nextOff  : Nat
  /-- 1-bit wrap counter (bit 15 of `avail.idx` for Split; wrap counter for Packed). -/
  nextWrap : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Decode a 32-bit little-endian notification word (`VIRTIO_F_NOTIFICATION_DATA`, §2.9). -/
def decodeDriverNotify32 (raw : Nat) : DriverNotifyPayload :=
  { vqId     := raw % U16_MOD
    nextOff  := (raw >>> 16) % 32768
    nextWrap := ((raw >>> 31) % 2) == 1 }

/-- Encode a `DriverNotifyPayload` into its 32-bit little-endian notification word (§2.9). -/
def encodeDriverNotify32 (p : DriverNotifyPayload) : Nat :=
  (p.vqId % U16_MOD) |||
  ((p.nextOff % 32768) <<< 16) |||
  (if p.nextWrap then (1 <<< 31) else 0)

/-- Mode-tagged decoded payload of a driver available-buffer notification (§2.9, §4.1.5.2, §4.2.3.3):
    - `vqOnly`: `VIRTIO_F_NOTIFICATION_DATA` not negotiated (16-bit queue identifier / config data).
    - `splitWithData`: `VIRTIO_F_NOTIFICATION_DATA` without `VIRTIO_F_RING_PACKED`; bits `31:16`
      carry the full 16-bit `availIdx`.
    - `packedWithData`: `VIRTIO_F_NOTIFICATION_DATA` with `VIRTIO_F_RING_PACKED`; bits `30:16`
      carry 15-bit `nextOff` (`0..32767`) and bit `31` carries 1-bit `nextWrap`. -/
inductive DecodedNotifyData where
  | vqOnly (vqToken : Nat)
  | splitWithData (vqToken : Nat) (availIdx : Nat)
  | packedWithData (vqToken : Nat) (nextOff : Nat) (nextWrap : Bool)
  deriving DecidableEq, Repr

/-- Explicit decode/validation errors for a driver notification write (§2.9, §4.1.5.2.1, §4.2.2.2, §6). -/
inductive NotifyDecodeErr where
  | notifConfigDataUnsupportedOnMmio
  | invalidAccessWidth (widthBytes : Nat)
  | highBitsNonZeroWithoutNotifData (raw : Nat)
  | tokenMismatch (expected actual : Nat)
  deriving DecidableEq, Repr

/-- §2.9, §4.1.5.2.1: Expected 16-bit queue identifier in bits `15:0` of a driver notification:
    `queueNotifConfigData % U16_MOD` when `notifConfigData = true`, else `vqIndex % U16_MOD`. -/
def expectedNotifyToken (notifConfigData : Bool) (vqIndex queueNotifConfigData : Nat) : Nat :=
  (if notifConfigData then queueNotifConfigData else vqIndex) % U16_MOD

/-- §2.9, §4.1.5.2, §4.2.3.3: Encode a 32-bit Split Virtqueue driver notification with
    `VIRTIO_F_NOTIFICATION_DATA`: `vqToken` in bits `15:0` and 16-bit `availIdx` in bits `31:16`. -/
def encodeSplitNotify32 (vqToken availIdx : Nat) : Nat :=
  (vqToken % U16_MOD) ||| ((availIdx % U16_MOD) <<< 16)

/-- §2.9, §4.1.5.2, §4.2.3.3: Encode a 32-bit Packed Virtqueue driver notification with
    `VIRTIO_F_NOTIFICATION_DATA`: `vqToken` in bits `15:0`, 15-bit `nextOff` in bits `30:16`,
    and 1-bit `nextWrap` in bit `31`. Returns `none` if `nextOff ≥ MAX_QUEUE_SIZE`. -/
def encodePackedNotify32 (vqToken nextOff : Nat) (nextWrap : Bool) : Option Nat :=
  if nextOff ≥ MAX_QUEUE_SIZE then
    none
  else
    some ((vqToken % U16_MOD) ||| (nextOff <<< 16) ||| (if nextWrap then (1 <<< 31) else 0))

/-- §2.9, §4.1.5.2.1, §4.2.2.2, §4.2.3.3, §6: Validate and decode a driver notification write across
    all valid combinations of `(kind, notificationData, notifConfigData)` and Split vs. Packed modes:
    - `VIRTIO_F_NOTIF_CONFIG_DATA` is PCI-only and forbidden on MMIO (§6).
    - Access byte width: PCI requires `2` when `!notificationData` and `4` when `notificationData`
      (§4.1.5.2.1); MMIO control writes are always `4` bytes (§4.2.2.2).
    - Without `notificationData`: upper bits (`raw >>> 16`) MUST be `0`.
    - Bits `15:0` MUST equal `expectedNotifyToken notifConfigData vqIndex queueNotifConfigData`.
    - With `notificationData`: Split decodes 16-bit `availIdx` (`31:16`), while Packed decodes
      15-bit `nextOff` (`(raw >>> 16) &&& 0x7FFF`) and 1-bit `nextWrap` (`((raw >>> 31) &&& 1) == 1`). -/
def decodeDriverNotify
    (kind : TransportKind)
    (notificationData notifConfigData ringPacked : Bool)
    (vqIndex queueNotifConfigData widthBytes raw : Nat) : Except NotifyDecodeErr DecodedNotifyData :=
  let expectedWidth :=
    match kind with
    | .pci  => if notificationData then 4 else 2
    | .mmio => 4
  if kind == .mmio && notifConfigData then
    .error .notifConfigDataUnsupportedOnMmio
  else if widthBytes != expectedWidth then
    .error (.invalidAccessWidth widthBytes)
  else if !notificationData && (raw >>> 16) != 0 then
    .error (.highBitsNonZeroWithoutNotifData raw)
  else
    let expectedTok := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
    let actualTok := raw % U16_MOD
    if actualTok != expectedTok then
      .error (.tokenMismatch expectedTok actualTok)
    else if !notificationData then
      .ok (.vqOnly actualTok)
    else if !ringPacked then
      .ok (.splitWithData actualTok ((raw >>> 16) % U16_MOD))
    else
      let nextOff := (raw >>> 16) &&& 0x7FFF
      let nextWrap := ((raw >>> 31) &&& 1) == 1
      .ok (.packedWithData actualTok nextOff nextWrap)

/-- §2.9, §4.1.5.2.1, §4.2.2.2, §4.2.3.3, §6: Independent declarative specification of a valid
    driver notification write and its decoded payload `decoded`. -/
def DriverNotifyEncodedOk
    (kind : TransportKind)
    (notificationData notifConfigData ringPacked : Bool)
    (vqIndex queueNotifConfigData widthBytes raw : Nat)
    (decoded : DecodedNotifyData) : Prop :=
  (kind = .mmio → notifConfigData = false) ∧
  widthBytes = (match kind with | .pci => if notificationData then 4 else 2 | .mmio => 4) ∧
  (notificationData = false → (raw >>> 16) = 0) ∧
  raw % U16_MOD = expectedNotifyToken notifConfigData vqIndex queueNotifConfigData ∧
  decoded =
    (let tok := raw % U16_MOD
     if !notificationData then
       .vqOnly tok
     else if !ringPacked then
       .splitWithData tok ((raw >>> 16) % U16_MOD)
     else
       .packedWithData tok ((raw >>> 16) &&& 0x7FFF) (((raw >>> 31) &&& 1) == 1))

/-! ## 5. Standalone Transport-Agnostic Lifecycle State Machine (§2.1–§2.4, §3.1–§3.4, §6) -/

/-- Static device parameters for the transport-agnostic lifecycle FSM. -/
structure LifecycleConfig where
  kind            : TransportKind := .pci
  offeredFeatures : Nat
  featureDeps     : List FeatureDep := []
  /-- Whether the PCI device exposes an SR-IOV capability structure (required for `VIRTIO_F_SR_IOV`, §6). -/
  sriovCap        : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Dynamic state of the transport-agnostic device lifecycle FSM. -/
structure LifecycleState where
  status               : Nat := 0
  driverFeatures       : Nat := 0
  featuresLocked       : Bool := false
  configChangePending  : Bool := false
  suspendTransition    : SuspendTransition := .none
  deferredConfigChange : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Initial post-reset lifecycle state (§2.1, §2.4). -/
def initLifecycleState : LifecycleState := {}

/-- Actions on the transport-agnostic lifecycle FSM. -/
inductive LifecycleAction where
  | writeDriverFeatureWord (sel : Nat) (word : Nat)
  | writeStatus (val : Nat)
  | deviceSignalNeedsReset
  | ackConfigChange
  | deviceConfigChange
  | deviceCompleteSuspend (succeeded : Bool)
  | deviceCompleteResume (succeeded : Bool)
  deriving DecidableEq, Repr

/-- Rejection reasons for `stepLifecycle`. -/
inductive LifecycleError where
  | featureWriteNotAllowed (status : Nat)
  | statusError (err : StatusTransitionError)
  | suspendTransitionNotPending (status : Nat)
  deriving DecidableEq, Repr

/-- Outcome of a single `stepLifecycle` transition. -/
inductive LifecycleOutcome where
  | ok (st : LifecycleState)
  | featuresRejected (st : LifecycleState)
  | rejected (err : LifecycleError) (st : LifecycleState)
  deriving DecidableEq, Repr

/-- Extract the resulting state from any `LifecycleOutcome`. -/
def LifecycleOutcome.state : LifecycleOutcome → LifecycleState
  | .ok st               => st
  | .featuresRejected st => st
  | .rejected _ st       => st -- §2.1: rejected transition leaves state unchanged

/-- Single deterministic step of the transport-agnostic lifecycle FSM (§2.1–§2.4, §3.1, §3.4, §6). -/
def stepLifecycle (cfg : LifecycleConfig) (st : LifecycleState) : LifecycleAction → LifecycleOutcome
  | .writeDriverFeatureWord sel word =>
    if !canWriteDriverFeatures st.status || st.featuresLocked then
      .rejected (.featureWriteNotAllowed st.status) st
    else
      .ok { st with driverFeatures := writeFeatureWord st.driverFeatures sel word }
  | .writeStatus val =>
    let acceptable :=
      deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap
    let suspNeg := st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND
    match validateStatusWrite st.status val acceptable suspNeg with
    | .reset => .ok initLifecycleState
    | .advanced nextStatus =>
      let locked := st.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
      .ok { st with status := nextStatus, featuresLocked := locked, suspendTransition := .none }
    | .suspendRequested nextStatus =>
      .ok { st with status := nextStatus, suspendTransition := .suspending }
    | .resumeRequested nextStatus =>
      .ok { st with status := nextStatus, suspendTransition := .resuming }
    | .failedLatched nextStatus =>
      .ok { st with status := nextStatus, suspendTransition := .none, deferredConfigChange := false }
    | .featuresOkRejected nextStatus =>
      .featuresRejected { st with status := nextStatus }
    | .rejected err =>
      .rejected (.statusError err) st
  | .deviceSignalNeedsReset =>
    -- §2.1.2: Setting DEVICE_NEEDS_RESET under DRIVER_OK MUST trigger config change notification.
    let notifyCfg := st.configChangePending || statusHasBit st.status VIRTIO_STATUS_DRIVER_OK
    .ok { st with
      status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
      configChangePending := notifyCfg
      suspendTransition := .none
      deferredConfigChange := false }
  | .ackConfigChange =>
    .ok { st with configChangePending := false }
  | .deviceConfigChange =>
    -- §3.4.2: While live, raise immediately; while suspending/suspended/resuming, defer until resume.
    if isDeviceLive st.status then
      .ok { st with configChangePending := true }
    else if isDeviceConfigChangeDeferred st.status st.suspendTransition then
      .ok { st with deferredConfigChange := true }
    else
      .ok st
  | .deviceCompleteSuspend succeeded =>
    if st.suspendTransition == .suspending && st.status == STATUS_SUSPENDING then
      if succeeded then
        .ok { st with status := STATUS_SUSPENDED, suspendTransition := .none }
      else
        .ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          configChangePending := true }
    else
      .rejected (.suspendTransitionNotPending st.status) st
  | .deviceCompleteResume succeeded =>
    if st.suspendTransition == .resuming && st.status == STATUS_SUSPENDING then
      if succeeded then
        .ok { st with
          status := STATUS_INIT_DRIVER_OK
          suspendTransition := .none
          configChangePending := st.configChangePending || st.deferredConfigChange
          deferredConfigChange := false }
      else
        .ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          configChangePending := true }
    else
      .rejected (.suspendTransitionNotPending st.status) st

/-- Independent multi-constructor declarative relation for `stepLifecycle` (§2.1–§2.4, §3.1, §3.4, §6). -/
inductive LifecycleStepRel (cfg : LifecycleConfig) :
    LifecycleState → LifecycleAction → LifecycleOutcome → Prop where
  | feature_write_rejected {st : LifecycleState} {sel word : Nat}
      (hBlocked : canWriteDriverFeatures st.status = false ∨ st.featuresLocked = true) :
      LifecycleStepRel cfg st (.writeDriverFeatureWord sel word)
        (.rejected (.featureWriteNotAllowed st.status) st)
  | feature_write_ok {st : LifecycleState} {sel word : Nat}
      (hCan : canWriteDriverFeatures st.status = true)
      (hUnlocked : st.featuresLocked = false) :
      LifecycleStepRel cfg st (.writeDriverFeatureWord sel word)
        (.ok { st with driverFeatures := writeFeatureWord st.driverFeatures sel word })
  | status_reset {st : LifecycleState} {val : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) .reset) :
      LifecycleStepRel cfg st (.writeStatus val) (.ok initLifecycleState)
  | status_advanced {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.advanced nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val)
        (.ok { st with
          status := nextStatus
          featuresLocked := st.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
          suspendTransition := .none })
  | status_suspend_requested {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.suspendRequested nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val)
        (.ok { st with status := nextStatus, suspendTransition := .suspending })
  | status_resume_requested {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.resumeRequested nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val)
        (.ok { st with status := nextStatus, suspendTransition := .resuming })
  | status_failed_latched {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.failedLatched nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val)
        (.ok { st with status := nextStatus, suspendTransition := .none, deferredConfigChange := false })
  | status_features_rejected {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.featuresOkRejected nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val) (.featuresRejected { st with status := nextStatus })
  | status_rejected {st : LifecycleState} {val : Nat} {acc : Bool} {err : StatusTransitionError}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.rejected err)) :
      LifecycleStepRel cfg st (.writeStatus val) (.rejected (.statusError err) st)
  | signal_needs_reset (st : LifecycleState) :
      LifecycleStepRel cfg st .deviceSignalNeedsReset
        (.ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          configChangePending := st.configChangePending || statusHasBit st.status VIRTIO_STATUS_DRIVER_OK
          suspendTransition := .none
          deferredConfigChange := false })
  | ack_config_change (st : LifecycleState) :
      LifecycleStepRel cfg st .ackConfigChange
        (.ok { st with configChangePending := false })
  | config_change_live {st : LifecycleState}
      (hLive : isDeviceLive st.status = true) :
      LifecycleStepRel cfg st .deviceConfigChange
        (.ok { st with configChangePending := true })
  | config_change_deferred {st : LifecycleState}
      (hNotLive : isDeviceLive st.status = false)
      (hDef : isDeviceConfigChangeDeferred st.status st.suspendTransition = true) :
      LifecycleStepRel cfg st .deviceConfigChange
        (.ok { st with deferredConfigChange := true })
  | config_change_noop {st : LifecycleState}
      (hNotLive : isDeviceLive st.status = false)
      (hNotDef : isDeviceConfigChangeDeferred st.status st.suspendTransition = false) :
      LifecycleStepRel cfg st .deviceConfigChange (.ok st)
  | complete_suspend_ok {st : LifecycleState}
      (hPend : st.suspendTransition = .suspending ∧ st.status = STATUS_SUSPENDING) :
      LifecycleStepRel cfg st (.deviceCompleteSuspend true)
        (.ok { st with status := STATUS_SUSPENDED, suspendTransition := .none })
  | complete_suspend_fail {st : LifecycleState}
      (hPend : st.suspendTransition = .suspending ∧ st.status = STATUS_SUSPENDING) :
      LifecycleStepRel cfg st (.deviceCompleteSuspend false)
        (.ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          configChangePending := true })
  | complete_suspend_not_pending {st : LifecycleState} {succeeded : Bool}
      (hNotPend : ¬ (st.suspendTransition = .suspending ∧ st.status = STATUS_SUSPENDING)) :
      LifecycleStepRel cfg st (.deviceCompleteSuspend succeeded)
        (.rejected (.suspendTransitionNotPending st.status) st)
  | complete_resume_ok {st : LifecycleState}
      (hPend : st.suspendTransition = .resuming ∧ st.status = STATUS_SUSPENDING) :
      LifecycleStepRel cfg st (.deviceCompleteResume true)
        (.ok { st with
          status := STATUS_INIT_DRIVER_OK
          suspendTransition := .none
          configChangePending := st.configChangePending || st.deferredConfigChange
          deferredConfigChange := false })
  | complete_resume_fail {st : LifecycleState}
      (hPend : st.suspendTransition = .resuming ∧ st.status = STATUS_SUSPENDING) :
      LifecycleStepRel cfg st (.deviceCompleteResume false)
        (.ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          configChangePending := true })
  | complete_resume_not_pending {st : LifecycleState} {succeeded : Bool}
      (hNotPend : ¬ (st.suspendTransition = .resuming ∧ st.status = STATUS_SUSPENDING)) :
      LifecycleStepRel cfg st (.deviceCompleteResume succeeded)
        (.rejected (.suspendTransitionNotPending st.status) st)

/-- Execute a list of `LifecycleAction`s from `st`, returning the final state and per-step outcomes. -/
def runLifecycleTrace (cfg : LifecycleConfig) (st : LifecycleState) (acts : List LifecycleAction) :
    LifecycleState × List LifecycleOutcome :=
  acts.foldl (fun (cur, acc) act =>
    let out := stepLifecycle cfg cur act
    (out.state, acc ++ [out])) (st, [])

/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.status.monotonic_init" definition] LifecycleStepRel
attribute [oasis "lifecycle.status.monotonic_init" decision] stepLifecycle
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" definition] LifecycleStepRel
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" decision] stepLifecycle
attribute [oasis "lifecycle.features.immutable_after_features_ok" definition] LifecycleStepRel
attribute [oasis "lifecycle.features.immutable_after_features_ok" decision] stepLifecycle
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" interpretation] DriverNotifyEncodedOk
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" decision] decodeDriverNotify
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" definition] initLifecycleState
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" decision] stepLifecycle
attribute [oasis "pci.notify.width_and_payload_data" definition] DriverNotifyEncodedOk
attribute [oasis "pci.notify.width_and_payload_data" decision] decodeDriverNotify
attribute [oasis "pci.notify.width_and_payload_data" decision] decodeDriverNotify32
attribute [oasis "pci.notify.notif_config_data_token" definition] DriverNotifyEncodedOk
attribute [oasis "pci.notify.notif_config_data_token" definition] expectedNotifyToken
attribute [oasis "pci.notify.notif_config_data_token" decision] decodeDriverNotify
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] LifecycleStepRel
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] stepLifecycle
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" decision] stepLifecycle
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] LifecycleStepRel
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] stepLifecycle
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" definition] LifecycleStepRel
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" decision] stepLifecycle

end LeanVirtio.Transport
