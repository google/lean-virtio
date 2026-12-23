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
# Declarative VirtIO 1.4 Chapter 5 Device Contract Surface (§2.2, §2.5, §2.7, §2.8, §5)

Defines the trusted declarative specification layer paired with `DeviceSpec Cfg St`:
- `ChainRequest`: memory-backed descriptor chain request with `input`, `capacity`, `run`, and
  `observed` (reading back the actual committed prefix from post-execution guest RAM)
- `DeviceContract d`: single declarative contract capturing config validity, serviceability,
  invariants, host transitions, non-deterministic response relations (`ResponseValid`, `Next`,
  `FaultAllowed`), driver compatibility (`DriverAccept`), scheduling (`MayStart`, `Ready`), and
  per-operation witness specifications (`Op`, `IsOp`, `Effect`)
- `DeviceContract.Allowed`: relates actual `DeviceExecOutcome` (`.completed` / `.faulted` /
  `.deferred`) to allowed responses, `ConsumerUsedLenSound`, and guest RAM commit
- `ProtocolReachable`: profile-constrained protocol reachability (restricting `lock` to
  `d.profile.lockFeaturesValid` and tracking guarded `configWrite` side effects directly)
- `DeviceContract.HasWitness` / `DeviceContract.HasFaultWitness`: constructive positive
  (per-operation, guest-RAM-observed) and negative (fault) reachability predicates

All proof obligations (`DeviceCertified`) and universal derived theorems live strictly in
`LeanVirtio/Proofs/Device/Contract.lean` and `LeanVirtio/Proofs/Device/Runtime.lean`.
-/

module

public import LeanVirtio.Spec.Device.Framework
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

set_option autoImplicit false

@[expose] public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Chain Request & Memory Observation Helpers -/

/-- A memory-backed descriptor chain request presented to a `DeviceProtocol`.
    The protocol handler itself still sees only the byte stream, direction flags, and writable
    capacity through `execDeviceProtocolChain` (§2.7.4.1). -/
structure ChainRequest where
  mem      : ByteMem
  qIdx     : Nat
  readable : List GuestRange
  writable : List GuestRange

/-- Execute `p` on chain request `r` from device state `s`. -/
def ChainRequest.run {σ : Type} (r : ChainRequest) (p : DeviceProtocol σ) (s : σ) :
    DeviceExecOutcome σ :=
  execDeviceProtocolChain p s r.mem r.qIdx r.readable r.writable

/-- Logical readable byte stream seen by the device (§2.7.4.1). -/
def ChainRequest.input (r : ChainRequest) : List UInt8 :=
  readByteStream r.mem r.readable

/-- Total writable capacity in bytes advertised by the driver (§2.7.4). -/
def ChainRequest.capacity (r : ChainRequest) : Nat :=
  totalRangeBytes r.writable

/-- Read back the exact `n`-byte used prefix actually committed to guest memory `mem'`
    (§2.7.8.2, §2.8.4). -/
def ChainRequest.observed (r : ChainRequest) (mem' : ByteMem) (n : Nat) : List UInt8 :=
  (readByteStream mem' r.writable).take n

/-- Extract the resulting device state from any `DeviceExecOutcome`. -/
def outcomeState {σ : Type} : DeviceExecOutcome σ → σ
  | .completed s _ _ | .faulted s _ _ | .deferred s _ => s -- §2.7, §5: discard memory/usedLen/fault payload when projecting state

/-! ## 2. Declarative Chapter 5 Device Contract (`DeviceContract`) -/

/-- Single declarative specification contract for `d : DeviceSpec Cfg St` (Trusted Spec Surface).
    `ResponseValid` and `Next` are relations (`Prop`) independent of the executable handler,
    enabling specification of non-deterministic OASIS Chapter 5 behaviors (such as partial fills)
    and verifying driver acceptance (`DriverAccept`) across all permitted responses. -/
structure DeviceContract {Cfg St : Type} (d : DeviceSpec Cfg St) where
  /-- Independent declarative validity predicate for static device configuration `Cfg` (§5). -/
  ConfigValid           : Cfg → Prop := fun _ => True
  /-- Subset of valid configurations capable of actively servicing all `Op` classes
      (defaults to `ConfigValid`; e.g., Entropy restricts to non-empty entropy source). -/
  Serviceable           : Cfg → Prop := ConfigValid
  /-- Independent declarative compatibility predicate coupling `Cfg` with transport
      `(offeredFeatures, queueMaxSizes, configSpaceSize)` (§2.2, §2.5, §5). -/
  TransportConfigCompat : Cfg → Nat → List Nat → Nat → Prop := fun _ _ _ _ => True
  /-- Inductive device-internal state invariant preserved across all lifecycle, config-write,
      host, and queue steps (§5). -/
  Inv                   : Cfg → St → Prop
  /-- Post-`FEATURES_OK` invariant relating locked `driverFeatures` to dynamic state `St` (§3.1.1). -/
  FeaturesLockedInv     : Cfg → Nat → St → Prop := fun _ _ _ => True
  /-- Auxiliary host/backend-initiated state transitions (default `False` when none exist). -/
  HostStep              : Cfg → St → St → Prop := fun _ _ _ => False
  /-- Enumeration of distinct logical operation classes exposed by this device for `cfg`. -/
  Op                    : Cfg → Type
  /-- Classifies which `ChainRequest`s belong to operation class `op`. -/
  IsOp                  : (cfg : Cfg) → Op cfg → ChainRequest → Prop
  /-- Observable post-execution effect on `(prevState, nextState, usedLen, observedBytes)`
      required by positive reachability witnesses for `op`. -/
  Effect                : (cfg : Cfg) → Op cfg → St → St → Nat → List UInt8 → Prop
  /-- Driver-side validity precondition for submitting `r` in state `s` (§5). -/
  DriverValid           : Cfg → St → ChainRequest → Prop
  /-- Queue-level scheduling precondition evaluated prior to descriptor consumption
      (default `True`; `False` means defer without consuming descriptors or mutating state). -/
  MayStart              : Cfg → St → Nat → Prop := fun _ _ _ => True
  /-- Request-level readiness precondition under which a valid request MUST complete cleanly. -/
  Ready                 : Cfg → St → ChainRequest → Prop
  /-- Declarative relation of OASIS-permitted `(responseBytes, usedLen)` pairs for `(s, r)`. -/
  ResponseValid         : Cfg → St → ChainRequest → List UInt8 → Nat → Prop
  /-- Declarative relation of permitted post-completion device states `s'` for `(s, r, bs, n)`. -/
  Next                  : Cfg → St → ChainRequest → List UInt8 → Nat → St → Prop
  /-- Declarative relation of permitted fault `(reason, nextState)` pairs for `(s, r)`. -/
  FaultAllowed          : Cfg → St → ChainRequest → DeviceFaultReason → St → Prop
  /-- Driver-side acceptance predicate over ALL OASIS-permitted responses `(bs, n)` (not just
      the single choice returned by the reference handler). -/
  DriverAccept          : Cfg → ChainRequest → List UInt8 → Nat → Prop

/-! ## 3. Refinement Relation, Constrained Reachability, and Witnesses -/

/-- Relate an executable `DeviceExecOutcome` to `C`'s declarative contract:
    - `.completed`: `MayStart`, an allowed `(bs, n)` satisfying `ResponseValid` and `Next`,
      `ConsumerUsedLenSound`, and exact guest RAM commit `writeConsumerStream`.
    - `.faulted`: `MayStart`, `FaultAllowed`, and untouched guest RAM (`mem' = r.mem`).
    - `.deferred`: `¬ MayStart`, untouched device state (`s' = s`), and untouched guest RAM. -/
def DeviceContract.Allowed {Cfg St : Type} {d : DeviceSpec Cfg St}
    (C : DeviceContract d) (cfg : Cfg) (s : St) (r : ChainRequest) :
    DeviceExecOutcome St → Prop
  | .completed s' mem' n =>
      C.MayStart cfg s r.qIdx ∧
      ∃ bs, C.ResponseValid cfg s r bs n ∧ C.Next cfg s r bs n s' ∧
        ConsumerUsedLenSound r.writable bs n ∧
        mem' = writeConsumerStream r.mem r.writable bs
  | .faulted s' mem' reason =>
      C.MayStart cfg s r.qIdx ∧ C.FaultAllowed cfg s r reason s' ∧ mem' = r.mem
  | .deferred s' mem' =>
      ¬ C.MayStart cfg s r.qIdx ∧ s' = s ∧ mem' = r.mem

/-- Profile-constrained protocol reachability for `d` under `cfg`:
    - `lock` only admits feature bitmasks permitted by `d.profile.lockFeaturesValid` (§2.2, §3.1.1)
    - `configWrite` tracks state-mutating config-space writes directly through `d.onConfigWrite`
      under the same central guards enforced by the transport runtime (`hasConfigSpace`,
      `accessValid`, `!VIRTIO_STATUS_SUSPEND`)
    - `step` goes through `r.run`, which respects `canStart` internally via `.deferred`. -/
inductive ProtocolReachable {Cfg St : Type}
    (d : DeviceSpec Cfg St) (C : DeviceContract d) (cfg : Cfg) : St → Prop where
  | init :
      ProtocolReachable d C cfg (d.protocol cfg).initState
  | host {s t} (h : ProtocolReachable d C cfg s) (act : C.HostStep cfg s t) :
      ProtocolReachable d C cfg t
  | configWrite {s s' offered df status kind} {cs : ConfigSpaceState kind} {cfgOff width val newBytes?}
      (h : ProtocolReachable d C cfg s)
      (hHas : d.profile.hasConfigSpace = true)
      (hAcc : cs.accessValid cfgOff width = true)
      (hNotSusp : statusHasBit status VIRTIO_STATUS_SUSPEND = false)
      (hWrite : (d.protocol cfg).onConfigWrite offered df status cs.deviceConfig s cfgOff width val =
        .handled s' newBytes?) :
      ProtocolReachable d C cfg s'
  | step {s} (h : ProtocolReachable d C cfg s) (r : ChainRequest) :
      ProtocolReachable d C cfg (outcomeState (r.run (d.protocol cfg) s))
  | reset {s} (h : ProtocolReachable d C cfg s) :
      ProtocolReachable d C cfg ((d.protocol cfg).onReset s)
  | queueReset {s} (h : ProtocolReachable d C cfg s) (q : Nat) :
      ProtocolReachable d C cfg ((d.protocol cfg).onQueueReset q s)
  | lock {s} (h : ProtocolReachable d C cfg s) (kind : TransportKind) (bits : Nat)
      (hValid : d.profile.lockFeaturesValid kind bits = true) :
      ProtocolReachable d C cfg ((d.protocol cfg).onFeaturesLocked bits s)

/-- Constructive positive reachability witness for operation class `op`:
    a protocol-reachable state `s` and valid/ready non-aliasing request `r` of class `op`
    completing cleanly with the guest-RAM-observed bytes `r.observed mem' n` satisfying `Effect`. -/
def DeviceContract.HasWitness {Cfg St : Type} {d : DeviceSpec Cfg St}
    (C : DeviceContract d) (cfg : Cfg) (op : C.Op cfg) : Prop :=
  ∃ s r s' mem' n, ProtocolReachable d C cfg s ∧ C.IsOp cfg op r ∧
    C.DriverValid cfg s r ∧ C.Ready cfg s r ∧ (flatRanges r.writable).Nodup ∧
    r.run (d.protocol cfg) s = .completed s' mem' n ∧
    C.Effect cfg op s s' n (r.observed mem' n)

/-- Constructive negative reachability witness:
    a protocol-reachable state `s` and malformed/invalid request `r` that cleanly faults with
    untouched guest RAM and a contract-permitted `FaultAllowed` reason. -/
def DeviceContract.HasFaultWitness {Cfg St : Type} {d : DeviceSpec Cfg St}
    (C : DeviceContract d) (cfg : Cfg) : Prop :=
  ∃ s r s' reason, ProtocolReachable d C cfg s ∧
    r.run (d.protocol cfg) s = .faulted s' r.mem reason ∧
    C.FaultAllowed cfg s r reason s'

/-! ## OASIS Chapter 5 Device Contract Traceability Bindings -/

attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] DeviceContract
attribute [oasis "console.conformance.driver_and_device_clauses" definition] DeviceContract

end LeanVirtio.Device
