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
# Fast Interval Consumer Evaluators & Pre-Transition Notification Obligations

Executable definitions for:
1. `O(#intervals)` guest physical address interval containment (`FastConsumerMemOp`,
   `consumerMemOpCheckFast`, `consumerAccessTraceCheckFast`) avoiding byte-by-byte
   `flatRanges` expansion on multi-gigabyte (`u32`) descriptor segments.
2. Pre-transition 3-valued Split notification obligation (`SplitNotifyObligation3`,
   `splitStatefulNotifyObligation`) evaluated on `SplitDevState` prior to `.checkUsedNotify`
   resetting `completedSinceCheck := 0`.

Machine-checked equivalence and correspondence theorems connecting these definitions to
`LeanVirtio.consumerAccessTraceCheck`, `LeanVirtio.ConsumerAccessTraceValid`,
`LeanVirtio.splitStatefulShouldNotify`, `LeanVirtio.splitUsedNotifyObligation`, and
`LeanVirtio.stepSplitQueue` live in `Oracle.Virtqueue.FastContracts`.
-/

module

public import LeanVirtio.Spec.Virtqueue
import all LeanVirtio.Spec.Virtqueue
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed

@[expose] public section

open LeanVirtio

namespace LeanVirtio.Oracle

/-! ## 1. `O(#intervals)` Interval Containment Without `flatRanges` Expansion -/

/-- Decidable byte-in-range test `r.addr ≤ a < r.addr + r.len`. -/
def inRangeBool (r : GuestRange) (a : Nat) : Bool :=
  decide (r.addr ≤ a) && decide (a < r.addr + r.len)

/-- Maximum right endpoint `r.addr + r.len` across `rs`, seeded with `init`. -/
def foldMaxEnd (init : Nat) : List GuestRange → Nat
  | [] => init
  | r :: rs => foldMaxEnd (max init (r.addr + r.len)) rs

/-- Check whether `[cur, stop)` is completely covered by the union of intervals in `allowed`.
    At each step, filters out all intervals covering `cur` and jumps `cur` directly to their
    maximum right endpoint `next`, strictly shrinking `allowed` in at most `allowed.length`
    steps (`O(#intervals^2)` arithmetic operations, completely independent of byte length). -/
def intervalCoveredByFuel : Nat → List GuestRange → Nat → Nat → Bool
  | 0, _, cur, stop => decide (stop ≤ cur)
  | fuel + 1, allowed, cur, stop =>
    if stop ≤ cur then
      true
    else
      match allowed.filter (fun r => inRangeBool r cur) with
      | [] => false
      | c :: cs =>
        let next := foldMaxEnd (c.addr + c.len) cs
        let rem := allowed.filter (fun r => !inRangeBool r cur)
        intervalCoveredByFuel fuel rem next stop

/-- Fast `O(#intervals^2)` decision procedure checking whether every byte of `sub`
    belongs to the union of `allowed`, without materializing byte lists. -/
def rangeContainedInFast (allowed : List GuestRange) (sub : GuestRange) : Bool :=
  intervalCoveredByFuel allowed.length allowed sub.addr (sub.addr + sub.len)

/-! ## 2. `FastConsumerMemOp` & `consumerAccessTraceCheckFast` -/

/-- Interval-only representation of a device consumer memory access operation, storing
    `payloadLen : Nat` instead of a materialized `List UInt8` so multi-gigabyte (`u32`)
    operations run in microseconds and `O(1)` memory. -/
inductive FastConsumerMemOp where
  | readRange (range : GuestRange)
  | writeRange (range : GuestRange) (payloadLen : Nat)
  | discardRange (range : GuestRange)
  deriving DecidableEq, Repr, Inhabited

namespace FastConsumerMemOp

/-- Project a byte-level `ConsumerMemOp` into its interval-level `FastConsumerMemOp`. -/
def ofConsumerMemOp : ConsumerMemOp → FastConsumerMemOp
  | .readRange r => .readRange r
  | .writeRange r payload => .writeRange r payload.length
  | .discardRange r => .discardRange r

/-- Canonical byte-level `ConsumerMemOp` witness corresponding to a `FastConsumerMemOp`. -/
def toConsumerMemOp (fillByte : UInt8 := 0) : FastConsumerMemOp → ConsumerMemOp
  | .readRange r => .readRange r
  | .writeRange r payloadLen => .writeRange r (List.replicate payloadLen fillByte)
  | .discardRange r => .discardRange r

end FastConsumerMemOp

/-- Fast single-operation consumer memory permission and `[addr, addr + len)` bounds checker. -/
def consumerMemOpCheckFast (readable writable : List GuestRange) : FastConsumerMemOp → Bool
  | .readRange r =>
    rangeContainedInFast readable r
  | .writeRange r payloadLen =>
    decide (payloadLen = r.len) && rangeContainedInFast writable r
  | .discardRange r =>
    rangeContainedInFast writable r

/-- Fast trace-level consumer memory permission and `[addr, addr + len)` bounds checker. -/
def consumerAccessTraceCheckFast
    (readable writable : List GuestRange) (ops : List FastConsumerMemOp) : Bool :=
  ops.all (consumerMemOpCheckFast readable writable)

/-! ## 3. Pre-Transition 3-Valued Split Notification Obligation -/

/-- 3-valued used-buffer notification obligation (`0 = may`, `1 = must`, `2 = mustNot`)
    evaluated on the pre-state `SplitDevState` BEFORE `.checkUsedNotify` resets
    `completedSinceCheck := 0`. -/
inductive SplitNotifyObligation3 where
  | may
  | must
  | mustNot
  deriving DecidableEq, Repr, Inhabited

namespace SplitNotifyObligation3

/-- Wire encoding (`0 = may`, `1 = must`, `2 = mustNot`). -/
def toCode : SplitNotifyObligation3 → UInt8
  | .may     => 0
  | .must    => 1
  | .mustNot => 2

/-- Check whether an observed interrupt bit `irqFired` satisfies the 3-valued obligation. -/
def satisfiedBy (ob : SplitNotifyObligation3) (irqFired : Bool) : Bool :=
  match ob with
  | .may     => true
  | .must    => irqFired
  | .mustNot => !irqFired

end SplitNotifyObligation3

/-- Evaluate the 3-valued notification obligation on the pre-state `st : SplitDevState`
    prior to `.checkUsedNotify` resetting `completedSinceCheck := 0`:
    - `mustNot` (`2`): `st.completedSinceCheck == 0` (zero completions since the previous check).
    - `must` (`1`): `splitStatefulShouldNotify st availFlags usedEvent = true` (`completedSinceCheck > 0`
      and OASIS §2.7.7.2 requires a notification, including full `2^16` wraparound).
    - `may` (`0`): `st.completedSinceCheck > 0` and `splitStatefulShouldNotify st availFlags usedEvent = false`
      (OASIS §2.7.7.2 `SHOULD NOT` suppression window, where RFC 2119 permits conservative delivery). -/
def splitStatefulNotifyObligation
    (st : SplitDevState) (availFlags usedEvent : BitVec 16) : SplitNotifyObligation3 :=
  if st.completedSinceCheck == 0 then
    .mustNot
  else if splitStatefulShouldNotify st availFlags usedEvent then
    .must
  else
    .may

/-! ## 4. Pre-Transition 3-Valued Packed Notification Obligation (§2.8.10) -/

/-- Evaluate the OASIS §2.8.10 3-valued notification obligation (`NotifyObligation`) on the
    pre-state `st : PackedDevState` BEFORE `.checkUsedNotify` resets `completedSinceCheck := 0`:
    - `.shouldNotNotify`: when `st.completedSinceCheck == 0` (zero descriptors marked used since
      the previous check), when `mode = .Disable`, or when `mode = .Desc` with `eventIdx = true`
      outside the notification window.
    - `.mustNotify`: when `st.completedSinceCheck > 0` and either `mode = .Enable` or
      (`mode = .Desc` with `st.cfg.features.eventIdx = true` and either a full `2 * st.cfg.size`
       wraparound cycle elapsed or `packedShouldSendNotify` holds).
    - `.mayNotify`: when `st.completedSinceCheck > 0` and `mode = .Reserved` or unnegotiated
      `mode = .Desc`, matching `packedNotifyObligation` (§2.8.10). -/
def packedStatefulNotifyObligation
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) : NotifyObligation :=
  if st.completedSinceCheck == 0 then
    .shouldNotNotify
  else
    match mode with
    | .Desc =>
      if st.cfg.features.eventIdx then
        if decide (st.completedSinceCheck >= 2 * st.cfg.size) ||
            packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor then
          .mustNotify
        else
          .shouldNotNotify
      else
        packedNotifyObligation st.cfg.features .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor
    | _ =>
      packedNotifyObligation st.cfg.features mode st.cfg.size eventOff st.lastCheckedUsed st.usedCursor

/-- Wire-level 3-valued Packed session notification obligation (`0 = may`, `1 = must`, `2 = mustNot`)
    evaluated on pre-state `st : PackedDevState` prior to `.checkUsedNotify`:
    - `.mustNot` (`2`): `st.completedSinceCheck == 0` (spurious IRQ on zero completions is forbidden).
    - `.must` (`1`): `packedStatefulNotifyObligation st mode eventOff == .mustNotify` (IRQ required).
    - `.may` (`0`): `st.completedSinceCheck > 0` under RFC 2119 `SHOULD NOT` suppression or
      unconstrained `.mayNotify`. -/
def packedSessionNotifyObligation3
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) : SplitNotifyObligation3 :=
  if st.completedSinceCheck == 0 then
    .mustNot
  else
    match packedStatefulNotifyObligation st mode eventOff with
    | .mustNotify      => .must
    | .shouldNotNotify => .may
    | .mayNotify       => .may

end LeanVirtio.Oracle
