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
# OASIS VIRTIO 1.4 Clause Coverage Catalog (`0 .. < LV_CLAUSE_MAX`)

Maps stateful Split (§2.7) and Packed (§2.8) inspector outcomes, fault reasons,
consumer write-confinement / `used.len` checks, and notification suppression branches
to deterministic compact `u16` clause IDs `0 .. 63` (`0xFFFF` = empty slot) anchored
directly in `traceability/ledgers/virtqueue.toml`.
-/

module

public import LeanVirtio.Spec.Virtqueue
import all LeanVirtio.Spec.Virtqueue
public import LeanVirtio.Oracle.Virtqueue.FastEval
import all LeanVirtio.Oracle.Virtqueue.FastEval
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

/-- Capacity of external extra-counter arrays (`LV_CLAUSE_MAX` in `lean_virtio_ffi.h`). -/
def LV_CLAUSE_MAX : Nat := 4096

/-- Sentinel for an unused slot in `lv_step_verdict.clauses[4]`. -/
def LV_CLAUSE_EMPTY : UInt16 := 0xFFFF

/-- Metadata entry in the OASIS VIRTIO 1.4 clause coverage catalog. -/
structure ClauseEntry where
  id          : UInt16
  name        : String
  specSection : String
  deriving DecidableEq, Repr, Inhabited

/-- Ordered 64-entry catalog (`0 .. 63`):
    - `0 .. 29`: All 30 in-scope Split Virtqueue (§2.7) requirement IDs from `virtqueue.toml`.
    - `30 .. 49`: All 20 in-scope Packed Virtqueue (§2.8) requirement IDs from `virtqueue.toml`.
    - `50 .. 63`: Fine-grained Split, Packed, and Consumer decision/fault sub-branches. -/
def clauseCatalog : Array ClauseEntry := #[
  -- Split Virtqueue (§2.7) OASIS requirements (0..29)
  { id := 0,  name := "split.layout.queue_size_power_of_two",            specSection := "2.7.1" },
  { id := 1,  name := "split.layout.max_queue_size",                     specSection := "2.7.1" },
  { id := 2,  name := "split.layout.alignment_and_contiguity",           specSection := "2.7.1" },
  { id := 3,  name := "split.framing.representation_independence",       specSection := "2.7.4.1" },
  { id := 4,  name := "split.framing.device_chain_limit",                specSection := "2.7.4.1" },
  { id := 5,  name := "split.framing.writable_after_readable",           specSection := "2.7.4.2" },
  { id := 6,  name := "split.desc.no_write_readable",                    specSection := "2.7.5.1" },
  { id := 7,  name := "split.desc.no_write_desc_table",                  specSection := "2.7.5.1" },
  { id := 8,  name := "split.desc.total_len_and_no_loops",               specSection := "2.7.5.2" },
  { id := 9,  name := "split.desc.in_order_next_offsets",                specSection := "2.7.5.2" },
  { id := 10, name := "split.desc.indirect_negotiated",                  specSection := "2.7.5.3.1" },
  { id := 11, name := "split.indirect.driver_table_rules",               specSection := "2.7.5.3.1" },
  { id := 12, name := "split.desc.max_chain_len_queue_size",             specSection := "2.7.5.2" },
  { id := 13, name := "split.desc.index_bounds_and_ram",                 specSection := "2.7.5" },
  { id := 14, name := "split.indirect.device_table_handling",            specSection := "2.7.5.3.2" },
  { id := 15, name := "split.avail.monotonic_idx",                       specSection := "2.7.6.1" },
  { id := 16, name := "split.notify.drv_used_flags_no_event_idx",        specSection := "2.7.7.1" },
  { id := 17, name := "split.notify.drv_used_flags_event_idx",           specSection := "2.7.7.1" },
  { id := 18, name := "split.notify.drv_handle_spurious",                specSection := "2.7.7.1" },
  { id := 19, name := "split.notify.dev_used_no_event_idx",              specSection := "2.7.7.2" },
  { id := 20, name := "split.notify.dev_used_event_idx",                 specSection := "2.7.7.2" },
  { id := 21, name := "split.used.len_prior_to_idx",                     specSection := "2.7.8.2" },
  { id := 22, name := "split.used.len_and_write_bounds",                 specSection := "2.7.8.2" },
  { id := 23, name := "split.used.drv_ignore_beyond_len",                specSection := "2.7.8.3" },
  { id := 24, name := "split.notify.drv_used_ring_flags_init",           specSection := "2.7.10.1" },
  { id := 25, name := "split.notify.drv_avail_no_event_idx",             specSection := "2.7.10.1" },
  { id := 26, name := "split.notify.drv_avail_event_idx",                specSection := "2.7.10.1" },
  { id := 27, name := "split.notify.dev_avail_flags_no_event_idx",       specSection := "2.7.7.1" },
  { id := 28, name := "split.notify.dev_avail_flags_event_idx",          specSection := "2.7.7.1" },
  { id := 29, name := "split.notify.dev_handle_spurious",                specSection := "2.7.10.2" },
  -- Packed Virtqueue (§2.8) OASIS requirements (30..49)
  { id := 30, name := "packed.feature.ring_packed",                      specSection := "2.8" },
  { id := 31, name := "packed.wrap.counter_and_avail_used_bits",         specSection := "2.8.1" },
  { id := 32, name := "packed.init.wrap_counter_and_zero_ring",          specSection := "2.8.13" },
  { id := 33, name := "packed.chaining.flags_and_buffer_id",             specSection := "2.8.6" },
  { id := 34, name := "packed.chaining.used_next_ignored",               specSection := "2.8.6" },
  { id := 35, name := "packed.notify.event_suppression_protocol",         specSection := "2.8.10" },
  { id := 36, name := "packed.layout.alignment_and_size",                specSection := "2.8.11" },
  { id := 37, name := "packed.ring.processing_and_completion_order",     specSection := "2.8.12" },
  { id := 38, name := "packed.desc.no_write_readable",                   specSection := "2.8.15" },
  { id := 39, name := "packed.desc.use_only_available",                  specSection := "2.8.15" },
  { id := 40, name := "packed.desc.ownership_transitions",               specSection := "2.8.15" },
  { id := 41, name := "packed.notify.drv_notification_payload_and_repeats", specSection := "2.8.16" },
  { id := 42, name := "packed.sg.device_list_limit",                     specSection := "2.8.17" },
  { id := 43, name := "packed.sg.max_list_len_queue_size",               specSection := "2.8.17" },
  { id := 44, name := "packed.sg.writable_after_readable",               specSection := "2.8.17" },
  { id := 45, name := "packed.sg.ring_space_before_publish",             specSection := "2.8.17" },
  { id := 46, name := "packed.sg.mid_chain_unavailability",              specSection := "2.8.17" },
  { id := 47, name := "packed.sg.use_in_chained_order",                  specSection := "2.8.18" },
  { id := 48, name := "packed.indirect.negotiated",                      specSection := "2.8.19" },
  { id := 49, name := "packed.indirect.table_and_chaining_rules",        specSection := "2.8.19" },
  -- Fine-grained decision, wrap, batch, & consumer-contract sub-clauses (50..63)
  { id := 50, name := "split.notify.dev_used_event_idx.wrap_2pow16",     specSection := "2.7.7.2" },
  { id := 51, name := "split.notify.dev_used_suppressed",                specSection := "2.7.7.2" },
  { id := 52, name := "split.used.in_order_batch",                       specSection := "2.7.9" },
  { id := 53, name := "split.fault.needs_reset_latched",                 specSection := "2.1.2" },
  { id := 54, name := "split.aliasing.ring_or_self",                     specSection := "2.7.5.1" },
  { id := 55, name := "packed.notify.event_suppression.enable",          specSection := "2.8.10" },
  { id := 56, name := "packed.notify.event_suppression.disable",         specSection := "2.8.10" },
  { id := 57, name := "packed.notify.event_suppression.desc_wrap_2size", specSection := "2.8.10" },
  { id := 58, name := "packed.notify.event_suppression.reserved_or_unneg", specSection := "2.8.10.1" },
  { id := 59, name := "packed.ring.in_order_batch",                      specSection := "2.8.8" },
  { id := 60, name := "packed.fault.needs_reset_latched",                specSection := "2.1.2" },
  { id := 61, name := "packed.aliasing.ring_or_self",                    specSection := "2.8.15" },
  { id := 62, name := "consumer.contract.dirty_outside_writable",        specSection := "2.7.5.1" },
  { id := 63, name := "consumer.contract.used_len_or_irq_violation",     specSection := "2.7.8.2" }
]

/-- Total number of defined OASIS clause IDs (`64 < LV_CLAUSE_MAX`). -/
def clauseCount : UInt32 :=
  UInt32.ofNat clauseCatalog.size

/-- Look up the canonical OASIS clause name for `id` (`none` when `id >= clauseCount`, including `0xFFFF`). -/
def clauseName? (id : UInt16) : Option String :=
  (clauseCatalog[id.toNat]?).map ClauseEntry.name

/-- Look up the OASIS section string for `id`. -/
def clauseSection? (id : UInt16) : Option String :=
  (clauseCatalog[id.toNat]?).map ClauseEntry.specSection

/-- Format single-line `CLAUSE_CATALOG` CLI responses (preserving strict 1-line-in / 1-line-out IPC framing). -/
def evalClauseCatalogCommand (args : List String) : String :=
  let cleanArgs := args.map (fun s => s.trimAscii.toString) |>.filter (fun s => !s.isEmpty)
  match cleanArgs with
  | [] | ["ALL"] =>
    let items := clauseCatalog.toList.map (fun e => s!"{e.id.toNat}:{e.name}")
    s!"CLAUSES {String.intercalate "," items}"
  | [idStr] =>
    match idStr.toNat? with
    | none => "ERR invalid_clause_id"
    | some idx =>
      if h : idx < clauseCatalog.size then
        let e := clauseCatalog[idx]
        s!"CLAUSE {e.id.toNat} {e.name} {e.specSection}"
      else
        "ERR clause_id_out_of_range"
  | _ => "ERR clause_catalog_arity"

/-! ## Deterministic Step -> Clause ID Mappers -/

/-- Map a Split `QueueFaultReason` to its primary OASIS requirement ID in `0 .. 63`. -/
def splitFaultClauseId : QueueFaultReason → UInt16
  | .availJumpBeyondQueueSize ..     => 15
  | .availHeadOutOfBounds ..         => 13
  | .duplicateInFlightId ..          => 15
  | .inFlightCapacityExceeded ..     => 12
  | .slotAlreadyDeviceOwned ..       => 15
  | .invalidNotificationPayload ..   => 29
  | .invalidNotificationWrap ..      => 29
  | .splitChainError e =>
    match e with
    | .indexOutOfBounds ..          => 13
    | .oracleFault ..               => 13
    | .unnegotiatedIndirect ..      => 10
    | .indirectWithNext ..          => 11
    | .invalidIndirectTableLen ..   => 14
    | .invalidIndirectTableRange .. => 14
    | .nestedIndirectForbidden ..   => 11
    | .indirectIndexOutOfBounds ..  => 14
    | .directInOrderViolation ..    => 9
    | .indirectInOrderViolation ..  => 11
    | .invalidBufferRange ..        => 13
    | .writeOrderViolation ..       => 5
    | .totalLengthOverflow ..       => 8
    | .loopOrLimitExceeded ..       => 8
  | .packedChainError ..             => 53
  | .chainLimitExceeded ..           => 4
  | .bufferAliasesRing               => 54
  | .bufferSelfAliasing              => 54
  | .invalidCompletionId ..          => 22
  | .inOrderCompletionViolation ..   => 52
  | .writeExceedsWritableCapacity .. => 22
  | .writeLengthOverflow32 ..        => 22
  | .usedFlagsNonZeroWithEventIdx .. => 17
  | .invalidUsedFlags ..             => 16
  | .invalidAvailFlags ..            => 27

/-- Map a Packed `QueueFaultReason` to its primary OASIS requirement ID in `0 .. 63`. -/
def packedFaultClauseId : QueueFaultReason → UInt16
  | .availJumpBeyondQueueSize ..     => 41
  | .availHeadOutOfBounds ..         => 39
  | .duplicateInFlightId ..          => 40
  | .inFlightCapacityExceeded ..     => 43
  | .slotAlreadyDeviceOwned ..       => 40
  | .invalidNotificationPayload ..   => 41
  | .invalidNotificationWrap ..      => 41
  | .splitChainError ..              => 60
  | .packedChainError e =>
    match e with
    | .indexOutOfBounds ..          => 39
    | .oracleFault ..               => 39
    | .midChainNotAvailable ..      => 46
    | .unnegotiatedIndirect ..      => 48
    | .indirectInChainedList ..     => 49
    | .invalidIndirectTableLen ..   => 49
    | .invalidIndirectTableRange .. => 49
    | .indirectIndexOutOfBounds ..  => 49
    | .invalidIndirectEntryFlags .. => 49
    | .invalidBufferRange ..        => 39
    | .writeOrderViolation ..       => 44
    | .loopOrLimitExceeded ..       => 43
  | .chainLimitExceeded ..           => 42
  | .bufferAliasesRing               => 61
  | .bufferSelfAliasing              => 61
  | .invalidCompletionId ..          => 37
  | .inOrderCompletionViolation ..   => 59
  | .writeExceedsWritableCapacity .. => 37
  | .writeLengthOverflow32 ..        => 37
  | .usedFlagsNonZeroWithEventIdx .. => 58
  | .invalidUsedFlags ..             => 58
  | .invalidAvailFlags ..            => 58

/-- Map a Split pre-transition notification check to its OASIS requirement ID in `0 .. 63`. -/
def splitNotifyClauseId (cfg : VqConfig) (preSt : SplitDevState)
    (availFlags : BitVec 16) (ob : SplitNotifyObligation3) : UInt16 :=
  match ob with
  | .mustNot => 51
  | .must =>
    if cfg.features.eventIdx then
      if preSt.completedSinceCheck >= U16_MOD then 50 else 20
    else
      19
  | .may =>
    if cfg.features.eventIdx then 28
    else if (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) != 0 then 27
    else 51

/-- Map a Packed pre-transition notification check to its OASIS requirement ID in `0 .. 63`. -/
def packedNotifyClauseId (cfg : VqConfig) (preSt : PackedDevState)
    (mode : RingEventMode) (ob : SplitNotifyObligation3) : UInt16 :=
  match ob with
  | .mustNot => 56
  | .must =>
    match mode with
    | .Enable => 55
    | .Desc =>
      if preSt.completedSinceCheck >= 2 * cfg.size then 57 else 35
    | _ => 35
  | .may =>
    match mode with
    | .Disable => 56
    | .Desc =>
      if cfg.features.eventIdx then 35 else 58
    | .Reserved => 58
    | .Enable => 55

end LeanVirtio.Oracle
