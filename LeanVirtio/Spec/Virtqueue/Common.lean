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
# Shared Virtqueue Primitives

Common descriptor flags, queue configuration, chain error/policy types, and
notification obligations shared between Split (§2.7) and Packed (§2.8) Virtqueues.
-/
module

public import LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Basic
public import LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Features
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio

/-- Flag bit `1` (`VIRTQ_DESC_F_NEXT`): buffer continues via `next` (§2.7.5). -/
def VIRTQ_DESC_F_NEXT     : BitVec 16 := 1
/-- Flag bit `2` (`VIRTQ_DESC_F_WRITE`): buffer is device-writable rather than device-readable (§2.7.5). -/
@[oasis "split.desc.no_write_readable" definition]
def VIRTQ_DESC_F_WRITE    : BitVec 16 := 2
/-- Flag bit `4` (`VIRTQ_DESC_F_INDIRECT`): descriptor points to an indirect descriptor table (§2.7.5.3). -/
def VIRTQ_DESC_F_INDIRECT : BitVec 16 := 4

/-- Configuration parameters describing an active Virtqueue instance in guest RAM. -/
structure VqConfig where
  size           : Nat
  descAddr       : Nat
  driverAreaAddr : Nat
  deviceAreaAddr : Nat
  features       : VqFeatures := {}
  deriving DecidableEq, Repr, Inhabited

/-- Chain validation error conditions during chain traversal. -/
inductive ChainErr where
  | IndexOutOfBounds (idx : Nat)
  | ReadFault (step : StepIdx) (idx : Nat)
  | UnnegotiatedFlag (flags : BitVec 16)
  | WriteFollowedByRead (idx : Nat)
  | RangeInvalid (addr len : Nat)
  | TotalLenOverflow (accum nextLen : Nat)
  | LoopOrTooLong (maxSteps : Nat)
  | MidChainUnavailable (idx : Nat)
  /-- Negotiated `VIRTQ_DESC_F_INDIRECT`: indirect tables are outside this model. -/
  | IndirectNotModelled (idx : Nat)
  deriving DecidableEq, Repr

/-- How a chain walker resolves OASIS ambiguities (`AMB-01`). -/
@[oasis "split.framing.writable_after_readable" decision]
structure ChainPolicy where
  /-- AMB-01 reading: a zero-length device-readable descriptor after a device-writable one
      violates §2.7.4.2 ("The driver MUST place any device-writable descriptor elements after
      any device-readable descriptor elements"). -/
  zeroLenReadAfterWriteIsViolation : Bool := true
  deriving DecidableEq, Repr, Inhabited

namespace ChainPolicy

/-- Normative OASIS driver chain policy (§2.7.4.2, §2.7.5.2). `strictAmb01` selects the AMB-01 reading. -/
@[oasis "split.framing.writable_after_readable" decision]
def oasis (strictAmb01 : Bool) : ChainPolicy :=
  { zeroLenReadAfterWriteIsViolation := strictAmb01 }

/-- `p` rejects at least every split chain that `q` rejects. -/
def Stricter (p q : ChainPolicy) : Prop :=
  q.zeroLenReadAfterWriteIsViolation = true → p.zeroLenReadAfterWriteIsViolation = true

end ChainPolicy

/-! ## Sub-`size` Chain Limits & `VIRTIO_F_IN_ORDER` Next-Offset Predicates (§2.7.4.1, §2.7.5.2, §2.8.17) -/

/-- Device-configured maximum descriptor count in a single chain (§2.7.4.1 `split.framing.device_chain_limit`,
    §2.8.17 `packed.sg.device_list_limit`). When `none`, only the architectural `cfg.size` bound applies. -/
def deviceChainLimitOk (maxChainDescriptors : Option Nat) (descriptorCount : Nat) : Bool :=
  match maxChainDescriptors with
  | none => true
  | some limit => decide (descriptorCount ≤ limit)

/-! ## Normative Notification Obligation Modality -/

/-- Normative RFC 2119 notification obligation on the sending endpoint:
    - `mustNotify`: OASIS `MUST` send a notification
    - `shouldNotNotify`: OASIS `SHOULD NOT` send a notification (spurious notifications must still
      be tolerated by the receiver, §2.7.7.1 / §2.7.10.2)
    - `mayNotify`: unconstrained / reserved case -/
@[oasis "split.notify.dev_used_no_event_idx" definition,
  oasis "split.notify.dev_used_event_idx" definition,
  oasis "split.notify.drv_avail_no_event_idx" definition,
  oasis "split.notify.drv_avail_event_idx" definition,
  oasis "packed.notify.event_suppression_protocol" definition]
inductive NotifyObligation where
  | mustNotify
  | shouldNotNotify
  | mayNotify
  deriving DecidableEq, Repr, Inhabited

/-- Conforming default sending policy: sends iff `mustNotify`. -/
def NotifyObligation.shouldSend : NotifyObligation → Bool
  | .mustNotify => true
  | .shouldNotNotify => false
  | .mayNotify => false

/-- Mandatory check for a notification obligation: fails only when `.mustNotify` is skipped. -/
@[oasis "split.notify.dev_used_no_event_idx" definition,
  oasis "split.notify.dev_used_event_idx" definition,
  oasis "split.notify.drv_avail_no_event_idx" definition,
  oasis "split.notify.drv_avail_event_idx" definition]
def NotifyObligation.mustHold (o : NotifyObligation) (sent : Bool) : Prop :=
  o = .mustNotify → sent = true

/-- Recommended check for a notification obligation: fails only when `.shouldNotNotify` is sent. -/
@[oasis "split.notify.dev_used_no_event_idx.should_not" definition,
  oasis "split.notify.dev_used_event_idx.should_not" definition,
  oasis "split.notify.drv_avail_no_event_idx.should_not" definition,
  oasis "split.notify.drv_avail_event_idx.should_not" definition]
def NotifyObligation.shouldHold (o : NotifyObligation) (sent : Bool) : Prop :=
  o = .shouldNotNotify → sent = false

/-- Executable check equivalent to `NotifyObligation.mustHold`. -/
def NotifyObligation.mustCheck (o : NotifyObligation) (sent : Bool) : Bool :=
  match o with
  | .mustNotify => sent
  | .shouldNotNotify => true
  | .mayNotify => true

/-- Executable check equivalent to `NotifyObligation.shouldHold`. -/
def NotifyObligation.shouldCheck (o : NotifyObligation) (sent : Bool) : Bool :=
  match o with
  | .mustNotify => true
  | .shouldNotNotify => !sent
  | .mayNotify => true

end LeanVirtio
