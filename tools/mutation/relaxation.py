#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Out-of-tree Lean specification-relaxation mutation runner for LeanVirtio.

Directly mutates `LeanVirtio/{Core,Virtqueue}/**/*.lean` specification clauses in
isolated `/tmp` copies (never touching tracked files) across
three systematic families:
  1. `ported_ref`    (`M00`..`M54`): 52 reference-evaluator mutants ported directly
                     onto the Lean specification definitions.
  2. `conjunct_drop` (`S02`..`S48`): systematic single-conjunct and guard drops across
                     layout, chain-walking, LE decoding, queue state, and consumer contracts.
  3. `paired_clause` (`P01`..`P22`): simultaneous relaxations of paired executable
                     (`Bool`) and declarative (`Prop`) definitions to verify that
                     the proof suite (`LeanVirtioProofsVirtqueue`) catches omitted
                     clauses even when `exec <-> decl` equivalence theorems remain
                     trivially satisfied.

For every mutant, the runner verifies:
  (a) Proof-suite survival (`lake build LeanVirtioSpecVirtqueue` +
      `lake build LeanVirtioProofsVirtqueue`), requiring 0 unflagged survivals on
      non-equivalent specification relaxations; and
  (b) Compiled `lean_virtio_oracle` semantic divergence across all cross-validated
      scenarios in `tests/reference/test_spec_mutation.py` for executable mutants.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

TOOLS_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TOOLS_DIR.parents[1]
SPEC_DIR = LEAN_VIRTIO_DIR
TESTS_DIR = LEAN_VIRTIO_DIR / "tests" / "reference"


def _spec_src_root(lean_root: Path) -> Path:
    spec_dir = lean_root / "spec"
    return spec_dir if spec_dir.is_dir() else lean_root

if str(TESTS_DIR) not in sys.path:
    sys.path.insert(0, str(TESTS_DIR))

import test_spec_mutation as tsm  # noqa: E402


@dataclass(frozen=True)
class SpecEdit:
    rel_path: str
    old: str
    new: str
    count: int = 1  # 0 means replace all occurrences


@dataclass(frozen=True)
class SpecMutant:
    mutant_id: str
    category: str  # "ported_ref" | "conjunct_drop" | "paired_clause"
    req_id: str
    description: str
    edits: Tuple[SpecEdit, ...]
    executable_oracle: bool = True
    algebraically_redundant: bool = False


MUTANTS: Tuple[SpecMutant, ...] = (
    # --- 1. Ported Reference Mutants (M00..M54) directly on LeanVirtio/{Core,Virtqueue}/*.lean ---
    SpecMutant(
        "M00_NOTIFY_ON_ZERO_USED",
        "ported_ref",
        "split.notify.dev_used_event_idx",
        "splitStatefulShouldNotify notifies even when completedSinceCheck == 0",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "def splitStatefulShouldNotify\n    (st : SplitDevState) (availFlags usedEvent : BitVec 16) : Bool :=\n  if st.completedSinceCheck == 0 then\n    false",
                "def splitStatefulShouldNotify\n    (st : SplitDevState) (availFlags usedEvent : BitVec 16) : Bool :=\n  if st.completedSinceCheck == 0 then\n    true",
            ),
        ),
    ),
    SpecMutant(
        "M01_DROP_SPLIT_MULTILAP_GUARD",
        "ported_ref",
        "split.notify.dev_used_event_idx",
        "Drop >= U16_MOD multi-lap wraparound guard in splitStatefulShouldNotify",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "decide (st.completedSinceCheck >= U16_MOD) ||",
                "false ||",
            ),
        ),
    ),
    SpecMutant(
        "M02_SPLIT_MULTILAP_OFF_BY_ONE",
        "ported_ref",
        "split.notify.dev_used_event_idx",
        "Off-by-one (> U16_MOD instead of >= U16_MOD) in splitStatefulShouldNotify",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "decide (st.completedSinceCheck >= U16_MOD) ||",
                "decide (st.completedSinceCheck > U16_MOD) ||",
            ),
        ),
    ),
    SpecMutant(
        "M03_SPLIT_EVENT_LE_INSTEAD_OF_LT",
        "ported_ref",
        "split.notify.dev_used_event_idx",
        "Use <= instead of < in stateful Split event_idx window check",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "    decide (st.completedSinceCheck >= U16_MOD) ||\n    virtqNeedEvent usedEvent st.nextUsed st.lastCheckedUsed",
                "    decide (st.completedSinceCheck >= U16_MOD) ||\n    decide ((st.nextUsed - usedEvent - 1) ≤ (st.nextUsed - st.lastCheckedUsed))",
            ),
        ),
    ),
    SpecMutant(
        "M04_INVERT_NO_INTERRUPT_FLAG",
        "ported_ref",
        "split.notify.dev_used_no_event_idx",
        "Invert VIRTQ_AVAIL_F_NO_INTERRUPT check in splitStatefulShouldNotify & splitUsedNotifyObligation",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "  else\n    (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0",
                "  else\n    (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) != 0",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "if (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0 then .mustNotify else .shouldNotNotify",
                "if (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) != 0 then .mustNotify else .shouldNotNotify",
            ),
        ),
    ),
    SpecMutant(
        "M05_PACKED_DISABLE_NOTIFIES",
        "ported_ref",
        "packed.notify.event_suppression_protocol",
        "RING_EVENT_FLAGS_DISABLE (0x1) notifies instead of suppressing",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "| .Disable => false", "| .Disable => true"),
            SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "| .Disable  => false", "| .Disable  => true"),
        ),
    ),
    SpecMutant(
        "M06_PACKED_NO_EI_SUPPRESSES_DESC",
        "ported_ref",
        "packed.notify.event_suppression_protocol",
        "packedStatefulShouldNotify suppresses .Desc when VIRTIO_F_EVENT_IDX is unnegotiated",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "      if st.cfg.features.eventIdx then\n        decide (st.completedSinceCheck >= 2 * st.cfg.size) ||\n        packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor\n      else\n        true",
                "      if st.cfg.features.eventIdx then\n        decide (st.completedSinceCheck >= 2 * st.cfg.size) ||\n        packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor\n      else\n        false",
            ),
        ),
    ),
    SpecMutant(
        "M07_DROP_PACKED_MULTILAP_GUARD",
        "ported_ref",
        "packed.notify.event_suppression_protocol",
        "Drop >= 2 * size multi-lap guard in packedStatefulShouldNotify",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "decide (st.completedSinceCheck >= 2 * st.cfg.size) ||",
                "false ||",
            ),
        ),
    ),
    SpecMutant(
        "M08_PACKED_MULTILAP_SINGLE_SIZE",
        "ported_ref",
        "packed.notify.event_suppression_protocol",
        "Use >= size instead of >= 2 * size in packedStatefulShouldNotify",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "decide (st.completedSinceCheck >= 2 * st.cfg.size) ||",
                "decide (st.completedSinceCheck >= st.cfg.size) ||",
            ),
        ),
    ),
    SpecMutant(
        "M09_SPLIT_INDEX_LE_SIZE",
        "ported_ref",
        "split.desc.index_bounds_and_ram",
        "Off-by-one descriptor index bound (> cfg.size instead of >= cfg.size)",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "if idx ≥ cfg.size then", "if idx > cfg.size then"),
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "if currIdx >= cfg.size then", "if currIdx > cfg.size then"),
        ),
    ),
    SpecMutant(
        "M10_ALLOW_UNNEGOTIATED_INDIRECT",
        "ported_ref",
        "split.desc.indirect_negotiated",
        "Allow VIRTQ_DESC_F_INDIRECT when VIRTIO_F_INDIRECT_DESC is not negotiated",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "d.isIndirect && !cfg.features.indirectDesc", "false", count=0),
            SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "d.isIndirect && !cfg.features.indirectDesc", "false", count=0),
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "if !cfg.features.indirectDesc then", "if false then", count=0),
            SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "if !cfg.features.indirectDesc then", "if false then", count=0),
        ),
    ),
    SpecMutant(
        "M11_ALLOW_INDIRECT_WITH_NEXT",
        "ported_ref",
        "split.indirect.driver_table_rules",
        "Allow Split indirect pointer descriptor with VIRTQ_DESC_F_NEXT set",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "else if d.hasNext then\n            .error (.indirectWithNext step currIdx)",
                "else if false then\n            .error (.indirectWithNext step currIdx)",
            ),
        ),
    ),
    SpecMutant(
        "M12_ALLOW_UNALIGNED_INDIRECT_LEN",
        "ported_ref",
        "split.indirect.device_table_handling",
        "Allow indirect table length == 0 or not a multiple of 16 bytes",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "else if d.len.toNat == 0 || d.len.toNat % splitDescStride != 0 then",
                "else if false then",
                count=0,
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "else if d.len.toNat == 0 || d.len.toNat % packedDescStride != 0 then",
                "else if false then",
                count=0,
            ),
        ),
    ),
    SpecMutant(
        "M13_IGNORE_INDIRECT_TABLE_RAM_BOUNDS",
        "ported_ref",
        "split.indirect.device_table_handling",
        "Skip guest RAM coverage check on indirect descriptor table range",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "else if !ram.validRange d.toRange then\n            .error (.invalidIndirectTableRange step currIdx d.toRange)",
                "else if false then\n            .error (.invalidIndirectTableRange step currIdx d.toRange)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "else if !ram.validRange d.toRange then\n            .error (.invalidIndirectTableRange 0 avail.index d.toRange)",
                "else if false then\n            .error (.invalidIndirectTableRange 0 avail.index d.toRange)",
            ),
        ),
    ),
    SpecMutant(
        "M14_ALLOW_NESTED_INDIRECT",
        "ported_ref",
        "split.indirect.driver_table_rules",
        "Allow nested VIRTQ_DESC_F_INDIRECT inside a Split indirect descriptor table",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "if d.isIndirect then\n          .error (.nestedIndirectForbidden step indIdx)",
                "if false then\n          .error (.nestedIndirectForbidden step indIdx)",
            ),
        ),
    ),
    SpecMutant(
        "M15_IGNORE_INDIRECT_IN_ORDER",
        "ported_ref",
        "split.indirect.driver_table_rules",
        "Drop VIRTIO_F_IN_ORDER sequential next == indIdx + 1 check in walkSplitIndirectTable",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "else if inOrder && d.hasNext && decide (d.next.toNat != indIdx + 1) then",
                "else if false then",
            ),
        ),
    ),
    SpecMutant(
        "M16_ALLOW_READ_AFTER_WRITE",
        "ported_ref",
        "split.framing.writable_after_readable",
        "Allow readable descriptors after writable descriptors in Split & Packed chain walkers",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "if seenWritable && !isW && (pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0) then",
                "if false then",
                count=0,
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "if seenWritable && !isW && (pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0) then",
                "if false then",
                count=0,
            ),
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "if isReadAfterWrite then", "if false then", count=0),
            SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "if isReadAfterWrite then", "if false then", count=0),
        ),
    ),
    SpecMutant(
        "M17_ALLOW_2_32_BYTE_OVERFLOW",
        "ported_ref",
        "split.desc.total_len_and_no_loops",
        "Drop U32_MOD (2^32) totalBytes overflow check in Split direct & indirect chain walkers",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "if totalBytes + d.len.toNat > U32_MOD then", "if false then"),
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "if newTotal > U32_MOD then", "if false then", count=0),
        ),
    ),
    SpecMutant(
        "M18_ALLOW_PACKED_INDIRECT_WITH_NEXT",
        "ported_ref",
        "packed.indirect.table_and_chaining_rules",
        "Allow Packed indirect pointer descriptor with VIRTQ_DESC_F_NEXT set",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "else if d.hasNext then\n          .error (.indirectInChainedList 0 avail.index)",
                "else if false then\n          .error (.indirectInChainedList 0 avail.index)",
            ),
        ),
    ),
    SpecMutant(
        "M19_ALLOW_PACKED_INDIRECT_EXTRA_FLAGS",
        "ported_ref",
        "packed.indirect.table_and_chaining_rules",
        "Allow disallowed flags on Packed indirect table entries",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "def packedIndirectEntryFlagsOk (d : PackedDesc) : Bool :=\n  d.flags == 0#16 || d.flags == VIRTQ_DESC_F_WRITE",
                "def packedIndirectEntryFlagsOk (_d : PackedDesc) : Bool :=\n  true",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "def packedIndirectEntryDeviceFlagsOk (d : PackedDesc) : Bool :=\n  !d.hasNext && !d.isIndirect",
                "def packedIndirectEntryDeviceFlagsOk (_d : PackedDesc) : Bool :=\n  true",
            ),
        ),
    ),
    SpecMutant(
        "M20_PACKED_MIDCHAIN_UNAVAIL_AS_NONE",
        "ported_ref",
        "packed.sg.mid_chain_unavailability",
        "Treat mid-chain unavailable Packed descriptor as empty queue (.ok none) instead of protocol error",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "if !d.isAvailable cur.wrapCounter then\n          if step == 0 then\n            .ok none\n          else\n            .error (.MidChainUnavailable cur.index)",
                "if !d.isAvailable cur.wrapCounter then\n          .ok none",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "if !d.isAvailable curr.wrapCounter then\n          if step == 0 then\n            .ok none\n          else\n            .error (.midChainNotAvailable step curr.index)",
                "if !d.isAvailable curr.wrapCounter then\n          .ok none",
            ),
        ),
    ),
    SpecMutant(
        "M21_BYPASS_NEEDS_RESET_HALT",
        "ported_ref",
        "split.notify.dev_handle_spurious",
        "Bypass DEVICE_NEEDS_RESET absorbing halt guard in stepSplitQueue & stepPackedQueue",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "if act != .resetQueue && st.needsReset then",
                "if false then",
                count=0,
            ),
        ),
    ),
    SpecMutant(
        "M22_IGNORE_AVAIL_IDX_JUMP",
        "ported_ref",
        "split.avail.monotonic_idx",
        "Ignore avail.idx jump exceeding queue size in stepSplitQueue",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "if pol.checkAvailIdxBounds && pending > st.cfg.size then",
                "if false then",
                count=0,
            ),
        ),
    ),
    SpecMutant(
        "M23_AVAIL_JUMP_GE_INSTEAD_OF_GT",
        "ported_ref",
        "split.avail.monotonic_idx",
        "Reject full-queue advance pending == cfg.size (>= instead of >) in stepSplitQueue",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "if pol.checkAvailIdxBounds && pending > st.cfg.size then",
                "if pol.checkAvailIdxBounds && pending >= st.cfg.size then",
                count=0,
            ),
        ),
    ),
    SpecMutant(
        "M24_ALLOW_OOB_AVAIL_HEAD",
        "ported_ref",
        "split.desc.index_bounds_and_ram",
        "Mask out-of-bounds availHead modulo cfg.size instead of rejecting",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "else if availHead.toNat >= st.cfg.size then\n        let reason := QueueFaultReason.availHeadOutOfBounds availHead.toNat st.cfg.size\n        (applySplitFault st reason, .faultTriggered reason)",
                "else if false then\n        (st, .spuriousKick)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "match chainSpecWithIndirect pol.chainPolicy st.cfg ram directRd indRd availHead.toNat with",
                "match chainSpecWithIndirect pol.chainPolicy st.cfg ram directRd indRd (if st.cfg.size == 0 then 0 else availHead.toNat % st.cfg.size) with",
            ),
        ),
    ),
    SpecMutant(
        "M25_BYPASS_AMB07_RING_DISJOINT",
        "ported_ref",
        "split.desc.no_write_desc_table",
        "Bypass buffer-to-ring disjointness check in stepSplitQueue & stepPackedQueue",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "if pol.forbidBufferRingAliasing &&", "if false &&", count=0),),
    ),
    SpecMutant(
        "M26_IGNORE_WRITTEN_OVERFLOW",
        "ported_ref",
        "split.desc.no_write_readable",
        "Allow completeUsed bytesWritten exceeding writable buffer capacity",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "else if bytesWritten > req.writableCap then", "else if false then", count=0),),
    ),
    SpecMutant(
        "M27_ALLOW_NONZERO_USED_FLAGS_UNDER_EI",
        "ported_ref",
        "split.notify.dev_avail_flags_event_idx",
        "Allow nonzero used.flags when VIRTIO_F_EVENT_IDX is negotiated in updateAvailEvent",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "if !splitDeviceUsedFlagsCheck st.cfg.features newUsedFlags then",
                "if !st.cfg.features.eventIdx && !splitDeviceUsedFlagsCheck st.cfg.features newUsedFlags then",
            ),
        ),
    ),
    SpecMutant(
        "M28_ALLOW_UNKNOWN_COMPLETION_ID",
        "ported_ref",
        "split.used.len_and_write_bounds",
        "Allow completing an unknown/non-in-flight request ID in stepSplitQueue & stepPackedQueue",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "      | none =>\n        let reason := QueueFaultReason.invalidCompletionId headIdx.toNat\n        (applySplitFault st reason, .faultTriggered reason)",
                "      | none =>\n        let elem : UsedElem := { id := headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten }\n        ({ st with nextUsed := st.nextUsed + 1, completedSinceCheck := st.completedSinceCheck + 1 }, .completed elem true)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "      | none =>\n        let reason := QueueFaultReason.invalidCompletionId bufferId\n        (applyPackedFault st reason, .faultTriggered reason)",
                "      | none =>\n        let usedAt := st.usedCursor\n        let nextUsed := st.usedCursor.advance st.cfg.size 1\n        ({ st with usedCursor := nextUsed, completedSinceCheck := st.completedSinceCheck + 1 }, .completed bufferId bytesWritten usedAt)",
            ),
        ),
    ),
    SpecMutant(
        "M30_PACKED_NO_WRAP_FLIP",
        "ported_ref",
        "packed.wrap.counter_and_avail_used_bits",
        "Do not flip availCursor.wrapCounter upon ring wrap in stepPackedQueue",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "availCursor      := vc.nextAvail",
                "availCursor      := { index := vc.nextAvail.index, wrapCounter := st.availCursor.wrapCounter }",
            ),
        ),
    ),
    SpecMutant(
        "M31_IGNORE_AMB01_ZERO_LEN_RAW",
        "ported_ref",
        "split.framing.writable_after_readable",
        "Ignore pol.zeroLenReadAfterWriteIsViolation so strict policy accepts zero-len read after write",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "(pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0)",
                "(d.len.toNat > 0)",
                count=0,
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "(pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0)",
                "(d.len.toNat > 0)",
                count=0,
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "(pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))",
                "decide (d.len.toNat > 0)",
                count=0,
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "(pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))",
                "decide (d.len.toNat > 0)",
                count=0,
            ),
        ),
    ),
    SpecMutant(
        "M32_BYPASS_BUFFER_SELF_ALIAS",
        "ported_ref",
        "split.desc.no_write_readable",
        "Bypass intra-chain writable/readable & writable/writable self-aliasing check",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "else if pol.forbidBufferSelfAliasing &&", "else if false &&", count=0),),
    ),
    SpecMutant(
        "M33_BYPASS_INDIRECT_RING_DISJOINT",
        "ported_ref",
        "split.desc.no_write_desc_table",
        "Bypass indirect table vs virtqueue ring disjointness check",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "!splitIndirectTableRingDisjoint st.cfg indRegOpt", "false"),
            SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "!packedIndirectTableRingDisjoint st.cfg indRegOpt", "false"),
        ),
    ),
    SpecMutant(
        "M34_IGNORE_QUEUE_IN_ORDER",
        "ported_ref",
        "split.desc.in_order_next_offsets",
        "Drop VIRTIO_F_IN_ORDER direct next-offset and FIFO completion checks",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "else if cfg.features.inOrder && !splitRingInOrderNextOk cfg.size currIdx d then", "else if false then"),
            SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "if st.cfg.features.inOrder &&", "if false &&", count=0),
        ),
    ),
    SpecMutant(
        "M35_IGNORE_MAX_CHAIN_DESCS",
        "ported_ref",
        "split.framing.device_chain_limit",
        "Bypass device sub-size maxChainDescriptors bound in deviceChainLimitOk",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Common.lean", "| some limit => decide (descriptorCount ≤ limit)", "| some _ => true"),),
    ),
    SpecMutant(
        "M36_PACKED_CURSOR_ADVANCE_DROP_WRAP",
        "ported_ref",
        "packed.wrap.counter_and_avail_used_bits",
        "Drop wrapCounter flip in PackedIndex.stepOne and PackedIndex.advanceClosed",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "⟨0, !idx.wrapCounter⟩", "⟨0, idx.wrapCounter⟩"),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "⟨total % size, if (total / size) % 2 == 1 then !idx.wrapCounter else idx.wrapCounter⟩",
                "⟨total % size, idx.wrapCounter⟩",
            ),
        ),
    ),
    SpecMutant(
        "M37_VIRTQ_NEED_EVENT_LE",
        "ported_ref",
        "split.notify.dev_used_event_idx",
        "Use <= instead of < in virtqNeedEvent",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "(newIdx - eventIdx - 1) < (newIdx - oldIdx)",
                "(newIdx - eventIdx - 1) ≤ (newIdx - oldIdx)",
            ),
        ),
    ),
    SpecMutant(
        "M39_SPLIT_LAYOUT_ALLOW_OVERLAP",
        "ported_ref",
        "split.layout.alignment_and_contiguity",
        "Drop pairwise ring disjointness (cfg.splitAreasDisjoint) from VqConfig.splitWF",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "  ram.validRange cfg.splitUsedArea &&\n  cfg.splitAreasDisjoint",
                "  ram.validRange cfg.splitUsedArea",
            ),
        ),
    ),
    SpecMutant(
        "M40_PACKED_LAYOUT_ALLOW_OVERLAP",
        "ported_ref",
        "packed.layout.alignment_and_size",
        "Drop pairwise ring disjointness (cfg.packedAreasDisjoint) from VqConfig.packedWF",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "  ram.validRange cfg.packedDeviceArea &&\n  cfg.packedAreasDisjoint",
                "  ram.validRange cfg.packedDeviceArea",
            ),
        ),
    ),
    SpecMutant(
        "M42_PACKED_KICK_ALLOW_UNREACHABLE_WRAP",
        "ported_ref",
        "packed.notify.drv_notification_payload_and_repeats",
        "Drop packedKickPayloadReachable wrap reachability check in stepPackedQueue .kick",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "      else if pol.checkPackedNotifyPayload &&\n          !packedKickPayloadReachable st.cfg.size st.usedCursor notifOff notifWrap then",
                "      else if false then",
            ),
        ),
    ),
    SpecMutant(
        "M43_SPLIT_ALLOW_BAD_AVAIL_FLAGS",
        "ported_ref",
        "split.notify.drv_used_flags_no_event_idx",
        "Drop splitDevCheckAvailFlagsOk enforcement in stepSplitQueue .checkUsedNotify",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "if pol.checkDriverEventParams && !splitDevCheckAvailFlagsOk availFlags then",
                "if false then",
            ),
        ),
    ),
    SpecMutant(
        "M44_SPLIT_ALLOW_BAD_USED_FLAGS_NO_EI",
        "ported_ref",
        "split.notify.dev_avail_flags_no_event_idx",
        "Allow invalid used.flags (> 1) when VIRTIO_F_EVENT_IDX is not negotiated in updateAvailEvent",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "      if !splitDeviceUsedFlagsCheck st.cfg.features newUsedFlags then\n        let reason :=\n          if st.cfg.features.eventIdx then\n            QueueFaultReason.usedFlagsNonZeroWithEventIdx newUsedFlags\n          else\n            QueueFaultReason.invalidUsedFlags newUsedFlags",
                "      if st.cfg.features.eventIdx && !splitDeviceUsedFlagsCheck st.cfg.features newUsedFlags then\n        let reason :=\n          if st.cfg.features.eventIdx then\n            QueueFaultReason.usedFlagsNonZeroWithEventIdx newUsedFlags\n          else\n            QueueFaultReason.invalidUsedFlags newUsedFlags",
            ),
        ),
    ),
    SpecMutant(
        "M45_CONSUMER_ALLOW_READ_OOB",
        "ported_ref",
        "split.desc.no_write_readable",
        "Allow consumerMemOpCheck .readRange outside declared readable ranges",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .readRange r =>\n    let rFlat := flatRanges readable\n    r.flat.all (fun a => rFlat.contains a)",
                "  | .readRange r =>\n    let _ := (readable, r)\n    true",
            ),
        ),
    ),
    SpecMutant(
        "M46_CONSUMER_ALLOW_WRITE_RO",
        "ported_ref",
        "split.desc.no_write_readable",
        "Allow consumerMemOpCheck .writeRange into read-only descriptors",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .writeRange r payload =>\n    let wFlat := flatRanges writable\n    decide (payload.length = r.len) && r.flat.all (fun a => wFlat.contains a)",
                "  | .writeRange r payload =>\n    let wFlat := flatRanges readable ++ flatRanges writable\n    decide (payload.length = r.len) && r.flat.all (fun a => wFlat.contains a)",
            ),
        ),
    ),
    SpecMutant(
        "M47_CONSUMER_ALLOW_DISCARD_RO",
        "ported_ref",
        "split.desc.no_write_readable",
        "Allow consumerMemOpCheck .discardRange on read-only descriptors",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .discardRange r =>\n    let wFlat := flatRanges writable\n    r.flat.all (fun a => wFlat.contains a)",
                "  | .discardRange r =>\n    let wFlat := flatRanges readable ++ flatRanges writable\n    r.flat.all (fun a => wFlat.contains a)",
            ),
        ),
    ),
    SpecMutant(
        "M48_CONSUMER_USED_LEN_ALLOW_MISMATCH",
        "ported_ref",
        "split.used.len_and_write_bounds",
        "Relax consumerUsedLenCheck exact reportedUsedLen == payloadLen to <=",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  decide (reportedUsedLen = payloadLen) &&",
                "  decide (reportedUsedLen ≤ payloadLen) &&",
            ),
        ),
    ),
    SpecMutant(
        "M49_CONSUMER_USED_LEN_DROP_CAP",
        "ported_ref",
        "split.used.len_and_write_bounds",
        "Drop payloadLen <= totalRangeBytes writable in consumerUsedLenCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "def consumerUsedLenCheck (writable : List GuestRange)\n    (payloadLen : Nat) (reportedUsedLen : Nat) : Bool :=\n  decide (reportedUsedLen = payloadLen) &&\n  decide (payloadLen ≤ totalRangeBytes writable) &&\n  decide (payloadLen < U32_MOD)",
                "def consumerUsedLenCheck (_writable : List GuestRange)\n    (payloadLen : Nat) (reportedUsedLen : Nat) : Bool :=\n  decide (reportedUsedLen = payloadLen) &&\n  decide (payloadLen < U32_MOD)",
            ),
        ),
    ),
    SpecMutant(
        "M50_CONSUMER_USED_LEN_DROP_U32",
        "ported_ref",
        "split.used.len_and_write_bounds",
        "Drop payloadLen < U32_MOD in consumerUsedLenCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  decide (payloadLen ≤ totalRangeBytes writable) &&\n  decide (payloadLen < U32_MOD)",
                "  decide (payloadLen ≤ totalRangeBytes writable)",
            ),
        ),
    ),
    SpecMutant(
        "M51_EXEC_CONSUMER_DROP_WRITE_MEM",
        "ported_ref",
        "split.framing.representation_independence",
        "Skip writeConsumerStream guest-RAM writeback in execDeviceConsumer",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "      let mem' := writeConsumerStream mem writable out.respBytes",
                "      let _ := writable\n      let mem' := mem",
            ),
        ),
    ),
    SpecMutant(
        "M52_EXEC_CONSUMER_PREREAD_NONZERO_ALLOC",
        "ported_ref",
        "split.framing.representation_independence",
        "Charge maxAllocBudget instead of 0 on pre-read over-budget rejection in execDeviceConsumer",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  if readCap > c.maxAllocBudget then\n    .rejectedOverBudget st mem 0 0",
                "  if readCap > c.maxAllocBudget then\n    .rejectedOverBudget st mem 0 c.maxAllocBudget",
            ),
        ),
    ),
    SpecMutant(
        "M53_EXEC_CONSUMER_DROP_ALLOC_CAP",
        "ported_ref",
        "split.framing.representation_independence",
        "Drop post-handle totalAlloc > maxAllocBudget enforcement in execDeviceConsumer",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "    if totalAlloc > c.maxAllocBudget || out.respBytes.length > writeCap ||",
                "    if out.respBytes.length > writeCap ||",
            ),
        ),
    ),
    SpecMutant(
        "M54_SPLIT_PENDING_NONWRAPPING_LT",
        "ported_ref",
        "split.avail.monotonic_idx",
        "Replace wrapping != with non-wrapping < in splitHasPendingAvail",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "def splitHasPendingAvail (availIdx nextAvail : BitVec 16) : Bool :=\n  availIdx != nextAvail",
                "def splitHasPendingAvail (availIdx nextAvail : BitVec 16) : Bool :=\n  nextAvail < availIdx",
            ),
        ),
    ),
    # --- 2. Systematic Conjunct / Guard Drops across LeanVirtio/{Core,Virtqueue}/*.lean (S02..S48) ---
    SpecMutant(
        "S02_SPLIT_WF_DROP_MAX_SIZE",
        "conjunct_drop",
        "split.layout.max_queue_size",
        "Drop (cfg.size <= MAX_QUEUE_SIZE) from VqConfig.splitWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  (cfg.size ≤ MAX_QUEUE_SIZE) &&\n", ""),),
    ),
    SpecMutant(
        "S03_SPLIT_WF_DROP_POW2",
        "conjunct_drop",
        "split.layout.queue_size_power_of_two",
        "Drop isPowerOfTwo cfg.size from VqConfig.splitWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  isPowerOfTwo cfg.size &&\n", ""),),
    ),
    SpecMutant(
        "S04_SPLIT_WF_DROP_DESC_ALIGN",
        "conjunct_drop",
        "split.layout.alignment_and_contiguity",
        "Drop 16B alignment check on descAddr from VqConfig.splitWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  (cfg.descAddr % 16 == 0) &&\n", ""),),
    ),
    SpecMutant(
        "S05_SPLIT_WF_DROP_AVAIL_ALIGN",
        "conjunct_drop",
        "split.layout.alignment_and_contiguity",
        "Drop 2B alignment check on driverAreaAddr from VqConfig.splitWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  (cfg.driverAreaAddr % 2 == 0) &&\n", ""),),
    ),
    SpecMutant(
        "S06_SPLIT_WF_DROP_USED_ALIGN",
        "conjunct_drop",
        "split.layout.alignment_and_contiguity",
        "Drop 4B alignment check on deviceAreaAddr from VqConfig.splitWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  (cfg.deviceAreaAddr % 4 == 0) &&\n", ""),),
    ),
    SpecMutant(
        "S07_SPLIT_WF_DROP_DESC_RAM",
        "conjunct_drop",
        "split.layout.alignment_and_contiguity",
        "Drop guest RAM coverage of Split descriptor table from VqConfig.splitWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  ram.validRange cfg.splitDescArea &&\n", ""),),
    ),
    SpecMutant(
        "S08_SPLIT_WF_DROP_AVAIL_RAM",
        "conjunct_drop",
        "split.layout.alignment_and_contiguity",
        "Drop guest RAM coverage of Split available ring from VqConfig.splitWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  ram.validRange cfg.splitAvailArea &&\n", ""),),
    ),
    SpecMutant(
        "S09_SPLIT_WF_DROP_USED_RAM",
        "conjunct_drop",
        "split.layout.alignment_and_contiguity",
        "Drop guest RAM coverage of Split used ring from VqConfig.splitWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  ram.validRange cfg.splitUsedArea &&\n", ""),),
    ),
    SpecMutant(
        "S10_PACKED_WF_DROP_SIZE_POS",
        "conjunct_drop",
        "packed.layout.alignment_and_size",
        "Drop (cfg.size > 0) from VqConfig.packedWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  (cfg.size > 0) &&\n", ""),),
    ),
    SpecMutant(
        "S11_PACKED_WF_DROP_MAX_SIZE",
        "conjunct_drop",
        "packed.layout.alignment_and_size",
        "Drop (cfg.size <= MAX_QUEUE_SIZE) from VqConfig.packedWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  (cfg.size ≤ MAX_QUEUE_SIZE) &&\n", ""),),
    ),
    SpecMutant(
        "S12_PACKED_WF_DROP_DESC_ALIGN",
        "conjunct_drop",
        "packed.layout.alignment_and_size",
        "Drop 16B alignment check on descAddr from VqConfig.packedWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  (cfg.descAddr % 16 == 0) &&\n", ""),),
    ),
    SpecMutant(
        "S13_PACKED_WF_DROP_DRV_EVENT_ALIGN",
        "conjunct_drop",
        "packed.layout.alignment_and_size",
        "Drop 4B alignment check on Packed driver event structure from VqConfig.packedWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  (cfg.driverAreaAddr % 4 == 0) &&\n", ""),),
    ),
    SpecMutant(
        "S14_PACKED_WF_DROP_DEV_EVENT_ALIGN",
        "conjunct_drop",
        "packed.layout.alignment_and_size",
        "Drop 4B alignment check on Packed device event structure from VqConfig.packedWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  (cfg.deviceAreaAddr % 4 == 0) &&\n", ""),),
    ),
    SpecMutant(
        "S15_PACKED_WF_DROP_DESC_RAM",
        "conjunct_drop",
        "packed.layout.alignment_and_size",
        "Drop guest RAM coverage of Packed descriptor ring from VqConfig.packedWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  ram.validRange cfg.packedDescArea &&\n", ""),),
    ),
    SpecMutant(
        "S16_PACKED_WF_DROP_DRV_EVENT_RAM",
        "conjunct_drop",
        "packed.layout.alignment_and_size",
        "Drop guest RAM coverage of Packed driver event structure from VqConfig.packedWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  ram.validRange cfg.packedDriverArea &&\n", ""),),
    ),
    SpecMutant(
        "S17_PACKED_WF_DROP_DEV_EVENT_RAM",
        "conjunct_drop",
        "packed.layout.alignment_and_size",
        "Drop guest RAM coverage of Packed device event structure from VqConfig.packedWF",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  ram.validRange cfg.packedDeviceArea &&\n", ""),),
    ),
    SpecMutant(
        "S19_SPLIT_WALK_DROP_BUF_RAM",
        "conjunct_drop",
        "split.desc.index_bounds_and_ram",
        "Drop buffer guest RAM coverage check in Split direct & indirect chain walkers",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "if d.len.toNat > 0 && !ram.validRange seg then", "if false then"),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true",
                "let segOk := true",
                count=2,
            ),
        ),
    ),
    SpecMutant(
        "S20_PACKED_WALK_DROP_BUF_RAM",
        "conjunct_drop",
        "packed.chaining.flags_and_buffer_id",
        "Drop buffer guest RAM coverage check in Packed direct & indirect chain walkers",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "            let seg := d.toRange\n            if d.len.toNat > 0 && !ram.validRange seg then",
                "            let seg := d.toRange\n            if false then",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "          let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true\n          if !segOk then\n            .error (.invalidBufferRange step indIdx d.toRange)",
                "          let segOk := true\n          if !segOk then\n            .error (.invalidBufferRange step indIdx d.toRange)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "          let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true\n          if !segOk then\n            .error (.invalidBufferRange step curr.index d.toRange)",
                "          let segOk := true\n          if !segOk then\n            .error (.invalidBufferRange step curr.index d.toRange)",
            ),
        ),
    ),
    SpecMutant(
        "S21_PACKED_AVAIL_DROP_USED_BIT_CHECK",
        "conjunct_drop",
        "packed.wrap.counter_and_avail_used_bits",
        "Drop d.usedBit != wrapCounter from PackedDesc.isAvailable",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "d.availBit == wrapCounter && d.usedBit != wrapCounter",
                "d.availBit == wrapCounter",
            ),
        ),
    ),
    SpecMutant(
        "S22_PACKED_IND_DROP_SIZE_CAP",
        "conjunct_drop",
        "packed.sg.max_list_len_queue_size",
        "Drop tableEntries <= cfg.size bound on Packed indirect descriptor table",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "if tableEntries > cfg.size then", "if false then"),),
    ),
    SpecMutant(
        "S23_SPLIT_IND_PTR_HONOR_WRITE_FLAG",
        "conjunct_drop",
        "split.indirect.device_table_handling",
        "Propagate indirect pointer's F_WRITE flag into indirect table instead of ignoring it",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "match walkSplitIndirectTable pol ram cfg.features.inOrder tableEntries indRd\n                    indFuel (step + 1) 0 seenWrite readAcc writeAcc totalBytes with",
                "match walkSplitIndirectTable pol ram cfg.features.inOrder tableEntries indRd\n                    indFuel (step + 1) 0 (seenWrite || d.isWrite) readAcc writeAcc totalBytes with",
            ),
        ),
    ),
    SpecMutant(
        "S24_PACKED_SHOULD_SEND_NOTIFY_DROP_ADVANCE_POS",
        "conjunct_drop",
        "packed.notify.event_suppression_protocol",
        "Drop totalAdvance > 0 guard (and allow <=) in packedShouldSendNotify",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "totalAdvance > 0 && fromStartToEvent < totalAdvance",
                "decide (fromStartToEvent ≤ totalAdvance)",
            ),
        ),
    ),
    SpecMutant(
        "S25_PACKED_NOTIFY_OBLIGATION_RESERVED_SUPPRESS",
        "conjunct_drop",
        "packed.notify.event_suppression_protocol",
        "Alter packedNotifyObligation .Reserved from .mayNotify to .mustNotify",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "| .Reserved => .mayNotify", "| .Reserved => .mustNotify"),),
        executable_oracle=False,
    ),
    SpecMutant(
        "S26_DECODE_SPLIT_DESC_DROP_HIGH_FLAG_BYTE",
        "conjunct_drop",
        "split.desc.index_bounds_and_ram",
        "Drop upper byte in decodeLE16 (corrupting flags/next/id LE decoding)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Basic.lean",
                "def decodeLE16 (b0 b1 : UInt8) : BitVec 16 :=\n  b1.toBitVec ++ b0.toBitVec",
                "def decodeLE16 (b0 _b1 : UInt8) : BitVec 16 :=\n  b0.toBitVec.zeroExtend 16",
            ),
        ),
    ),
    SpecMutant(
        "S27_SPLIT_DROP_INFLIGHT_DUP_CHECK",
        "conjunct_drop",
        "split.used.len_and_write_bounds",
        "Drop duplicate in-flight headIdx collision check in stepSplitQueue",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "else if pol.forbidInFlightCollision && st.inFlight.any (fun r => r.headIdx == availHead) then",
                "else if false then",
            ),
        ),
    ),
    SpecMutant(
        "S28_PACKED_DROP_SLOT_OWNERSHIP_COLLISION",
        "conjunct_drop",
        "packed.desc.ownership_transitions",
        "Drop deviceOwnedSlots collision check in stepPackedQueue",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "match if pol.forbidInFlightCollision then\n                  newSlots.find? (fun s => st.deviceOwnedSlots.contains s)\n                else none with",
                "match (none : Option Nat) with",
            ),
        ),
    ),
    SpecMutant(
        "S29_PACKED_KICK_DROP_OOB_CHECK",
        "conjunct_drop",
        "packed.notify.drv_notification_payload_and_repeats",
        "Drop notifOff >= cfg.size check in stepPackedQueue .kick",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "if pol.checkAvailIdxBounds && notifOff >= st.cfg.size then",
                "if false then",
            ),
        ),
    ),
    SpecMutant(
        "S30_COMPLETE_DROP_U32_LEN_OVERFLOW",
        "conjunct_drop",
        "split.used.len_and_write_bounds",
        "Drop bytesWritten >= U32_MOD check in stepSplitQueue & stepPackedQueue",
        (SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "else if bytesWritten >= U32_MOD then", "else if false then", count=0),),
    ),
    SpecMutant(
        "S32B_SPLIT_DRV_USED_SLICE_DROP_PREFIX",
        "conjunct_drop",
        "split.used.drv_ignore_beyond_len",
        "Relax SplitDrvUsedSliceValid.eq_prefix_up_to_len AND splitDrvConsumeUsedBytes",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "eq_prefix_up_to_len : consumedBytes = writableBytes.take elem.len.toNat",
                "eq_prefix_up_to_len : True",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "def splitDrvConsumeUsedBytes (elem : UsedElem) (writableBytes : List UInt8) : List UInt8 :=\n  writableBytes.take elem.len.toNat",
                "def splitDrvConsumeUsedBytes (_elem : UsedElem) (writableBytes : List UInt8) : List UInt8 :=\n  writableBytes",
            ),
        ),
        executable_oracle=False,
    ),
    SpecMutant(
        "S33_PACKED_DRV_NOTIFY_PAYLOAD_DROP_WRAP",
        "conjunct_drop",
        "packed.notify.drv_notification_payload_and_repeats",
        "Drop notifWrap == drvNextAvail.wrapCounter in packedDrvNotificationPayloadOk",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "def packedDrvNotificationPayloadOk (drvNextAvail : PackedIndex) (notifOff : Nat) (notifWrap : Bool) : Bool :=\n  decide (notifOff == drvNextAvail.index) && decide (notifWrap == drvNextAvail.wrapCounter)",
                "def packedDrvNotificationPayloadOk (drvNextAvail : PackedIndex) (notifOff : Nat) (_notifWrap : Bool) : Bool :=\n  decide (notifOff == drvNextAvail.index)",
            ),
        ),
        executable_oracle=False,
    ),
    SpecMutant(
        "S34_PACKED_NOTIFY_ON_ZERO_USED",
        "conjunct_drop",
        "packed.notify.event_suppression_protocol",
        "packedStatefulShouldNotify notifies even when completedSinceCheck == 0",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "def packedStatefulShouldNotify\n    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) : Bool :=\n  if st.completedSinceCheck == 0 then\n    false",
                "def packedStatefulShouldNotify\n    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) : Bool :=\n  if st.completedSinceCheck == 0 then\n    true",
            ),
        ),
    ),
    SpecMutant(
        "S35_PACKED_STATEFUL_DESC_ALWAYS_TRUE",
        "conjunct_drop",
        "packed.notify.event_suppression_protocol",
        "packedStatefulShouldNotify always notifies in .Desc mode (over-notification)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "decide (st.completedSinceCheck >= 2 * st.cfg.size) ||\n        packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor",
                "decide (st.completedSinceCheck >= 2 * st.cfg.size) ||\n        true",
            ),
        ),
    ),
    SpecMutant(
        "S36_CONSUMER_WRITE_BYTES_DROP_MUTATION",
        "conjunct_drop",
        "split.desc.no_write_readable",
        "Drop writeByte store inside writeConsumerBytes",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "def writeConsumerBytes (m : ByteMem) : List Nat → List UInt8 → ByteMem\n  | a :: as, v :: vs => writeConsumerBytes (writeByte m a v) as vs",
                "def writeConsumerBytes (m : ByteMem) : List Nat → List UInt8 → ByteMem\n  | a :: as, v :: vs => let _ := (a, v); writeConsumerBytes m as vs",
            ),
        ),
    ),
    SpecMutant(
        "S37_CONSUMER_DISCARD_NOOP",
        "conjunct_drop",
        "packed.desc.no_write_readable",
        "Make discardConsumerRange a no-op instead of zero-filling r.flat",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "def discardConsumerRange (m : ByteMem) (r : GuestRange) : ByteMem :=\n  writeConsumerBytes m r.flat (List.replicate r.len 0)",
                "def discardConsumerRange (m : ByteMem) (_r : GuestRange) : ByteMem :=\n  m",
            ),
        ),
    ),
    SpecMutant(
        "S38_CONSUMER_TRACE_READ_EMPTY_TRANSCRIPT",
        "conjunct_drop",
        "split.desc.no_write_readable",
        "Drop byte observation in readConsumerBytes (returning empty slice)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "def readConsumerBytes (m : ByteMem) (r : GuestRange) : List UInt8 :=\n  r.flat.map m",
                "def readConsumerBytes (_m : ByteMem) (_r : GuestRange) : List UInt8 :=\n  []",
            ),
        ),
    ),
    SpecMutant(
        "S39_EXEC_CONSUMER_DROP_U32_LEN_BOUND",
        "conjunct_drop",
        "split.framing.representation_independence",
        "Drop out.respBytes.length >= U32_MOD bound in execDeviceConsumer",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "    if totalAlloc > c.maxAllocBudget || out.respBytes.length > writeCap ||\n        out.respBytes.length ≥ U32_MOD then",
                "    if totalAlloc > c.maxAllocBudget || out.respBytes.length > writeCap then",
            ),
        ),
        executable_oracle=False,
    ),
    SpecMutant(
        "S40_SPLIT_WORKER_DROP_NEEDS_RESET_GUARD",
        "conjunct_drop",
        "split.used.len_and_write_bounds",
        "Drop pre-dispatch w.dev.needsReset guard in stepSplitConsumerWorker",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  if w.dev.needsReset then\n    ({ w with lastAlloc := 0 }, .haltedNeedsReset)",
                "  if false then\n    ({ w with lastAlloc := 0 }, .haltedNeedsReset)",
            ),
        ),
    ),
    SpecMutant(
        "S41_SPLIT_WORKER_TRACE_DROP_AVAIL_JUMP_GUARD",
        "conjunct_drop",
        "split.avail.monotonic_idx",
        "Drop delta > sz jump check in stepSplitWorkerTrace .pending",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/WorkerTrace.lean",
                "  | .pending =>\n    let delta := (st.availIdx - st.nextAvail).toNat\n    if st.broken || delta > sz then",
                "  | .pending =>\n    if st.broken then",
            ),
        ),
    ),
    SpecMutant(
        "S42_SPLIT_WORKER_TRACE_DROP_DUP_BID_CHECK",
        "conjunct_drop",
        "split.used.len_and_write_bounds",
        "Drop duplicate in-flight bufferId collision check in stepSplitWorkerTrace .pop",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/WorkerTrace.lean",
                "    let dupBid :=\n      st.inFlight.any (fun (_, b, _) => b == bid) ||\n      st.readyInOrder.any (fun (_, b, _) => b == bid)",
                "    let dupBid := false",
            ),
        ),
    ),
    SpecMutant(
        "S43_SPLIT_WORKER_TRACE_DROP_INORDER_BUFFERING",
        "conjunct_drop",
        "split.used.len_and_write_bounds",
        "Bypass VIRTIO_F_IN_ORDER completion buffering in stepSplitWorkerTrace .complete",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/WorkerTrace.lean",
                "        if !inOrd then",
                "        if true || !inOrd then",
            ),
        ),
    ),
    SpecMutant(
        "S44_PACKED_WORKER_TRACE_DROP_CAPACITY_CHECK",
        "conjunct_drop",
        "packed.ring.processing_and_completion_order",
        "Drop active-slot ring capacity check in stepPackedWorkerTrace .pop",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/WorkerTrace.lean",
                "    else if sl == 0 || sl > sz || packedWorkerActiveSlots st + sl > sz || dupBid then",
                "    else if sl == 0 || sl > sz || dupBid then",
            ),
        ),
    ),
    SpecMutant(
        "S45_PACKED_WORKER_TRACE_DROP_UNPOP_INORDER_GUARD",
        "conjunct_drop",
        "packed.ring.processing_and_completion_order",
        "Allow UNPOP while readyInOrder holds buffered IN_ORDER completions in stepPackedWorkerTrace",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/WorkerTrace.lean",
                "    else if !st.readyInOrder.isEmpty then",
                "    else if false then",
            ),
        ),
    ),
    SpecMutant(
        "S46_PACKED_WORKER_TRACE_DROP_NOTIFY_WRAP_CHECK",
        "conjunct_drop",
        "packed.ring.processing_and_completion_order",
        "Drop packedKickPayloadReachable wrap check in stepPackedWorkerTrace .notifyData",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/WorkerTrace.lean",
                "    else if !packedKickPayloadReachable sz st.usedCur off w then",
                "    else if false then",
            ),
        ),
    ),
    SpecMutant(
        "S47_PACKED_ORDER_PREPEND_INFLIGHT",
        "conjunct_drop",
        "packed.ring.processing_and_completion_order",
        "Prepend popped request instead of appending to st.inFlight in stepPackedQueue .popAvail",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "                inFlight         := st.inFlight ++ [req]",
                "                inFlight         := req :: st.inFlight",
            ),
        ),
    ),
    SpecMutant(
        "S48_PACKED_DROP_SLOT_RELEASE",
        "conjunct_drop",
        "packed.desc.ownership_transitions",
        "Drop releasing completed slots from deviceOwnedSlots on .completeUsed in stepPackedQueue",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "          let releasedSlots := packedChainSlots st.cfg.size st.usedCursor.index req.slotCount\n          let st' : PackedDevState := {\n            st with\n            usedCursor          := nextUsed\n            completedSinceCheck := st.completedSinceCheck + req.slotCount\n            inFlight            := st.inFlight.erase req\n            deviceOwnedSlots    := st.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)\n          }",
                "          let st' : PackedDevState := {\n            st with\n            usedCursor          := nextUsed\n            completedSinceCheck := st.completedSinceCheck + req.slotCount\n            inFlight            := st.inFlight.erase req\n            deviceOwnedSlots    := st.deviceOwnedSlots\n          }",
            ),
        ),
    ),
    # --- 3. Paired Exec + Decl Clause Relaxations (P01..P22) ---
    SpecMutant(
        "P01_PAIR_SPLIT_LAYOUT_DROP_AVAIL_ALIGN",
        "paired_clause",
        "split.layout.alignment_and_contiguity",
        "Drop driverAreaAddr % 2 == 0 in BOTH VqConfig.splitWF and SplitQueueLayoutOk",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  (cfg.driverAreaAddr % 2 == 0) &&\n", "  true &&\n"),
            SpecEdit("LeanVirtio/Spec/Virtqueue/Split.lean", "  avail_aligned : cfg.driverAreaAddr % 2 = 0", "  avail_aligned : True"),
        ),
    ),
    SpecMutant(
        "P02_PAIR_PACKED_LAYOUT_DROP_DRV_EVENT_ALIGN",
        "paired_clause",
        "packed.layout.alignment_and_size",
        "Drop driverAreaAddr % 4 == 0 in BOTH VqConfig.packedWF and PackedQueueLayoutOk",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/Packed.lean", "  (cfg.driverAreaAddr % 4 == 0) &&\n", "  true &&\n"),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "  driver_event_aligned : cfg.driverEventAddr % 4 = 0",
                "  driver_event_aligned : True",
            ),
        ),
    ),
    SpecMutant(
        "P03_PAIR_SPLIT_DRV_AVAIL_FLAGS_ALLOW_ANY_NO_EI",
        "paired_clause",
        "split.notify.drv_used_flags_no_event_idx",
        "Allow arbitrary avail.flags when !eventIdx in SplitDriverAvailFlagsOk, splitDriverAvailFlagsCheck, and splitDevCheckAvailFlagsOk",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "  else\n    availFlags = 0 ∨ availFlags = VIRTQ_AVAIL_F_NO_INTERRUPT",
                "  else\n    True",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "  else\n    availFlags == 0 || availFlags == VIRTQ_AVAIL_F_NO_INTERRUPT",
                "  else\n    true",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "def splitDevCheckAvailFlagsOk (availFlags : BitVec 16) : Bool :=\n  availFlags == 0 || availFlags == VIRTQ_AVAIL_F_NO_INTERRUPT",
                "def splitDevCheckAvailFlagsOk (_availFlags : BitVec 16) : Bool :=\n  true",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P04_PAIR_SPLIT_DEV_USED_FLAGS_ALLOW_ANY_NO_EI",
        "paired_clause",
        "split.notify.dev_avail_flags_no_event_idx",
        "Allow arbitrary used.flags when !eventIdx in BOTH SplitDeviceUsedFlagsOk and splitDeviceUsedFlagsCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "  else\n    usedFlags = 0 ∨ usedFlags = VIRTQ_USED_F_NO_NOTIFY",
                "  else\n    True",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "  else\n    usedFlags == 0 || usedFlags == VIRTQ_USED_F_NO_NOTIFY",
                "  else\n    true",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P05_PAIR_PACKED_INIT_DROP_DEV_WRAP",
        "paired_clause",
        "packed.init.wrap_counter_and_zero_ring",
        "Drop devWrap == true in BOTH PackedQueueInitOk and packedQueueInitCheck",
        (
            SpecEdit("LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean", "  dev_wrap_init_one : devWrap = true", "  dev_wrap_init_one : True"),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "  drvWrap && devWrap && decide (ring.length = cfg.size)",
                "  drvWrap && true && decide (ring.length = cfg.size)",
            ),
        ),
        executable_oracle=False,
    ),
    SpecMutant(
        "P06_PAIR_PACKED_DRV_NOTIFY_DROP_WRAP",
        "paired_clause",
        "packed.notify.drv_notification_payload_and_repeats",
        "Drop notifWrap == wrapCounter in packedDrvNotificationPayloadOk AND flip emitted notifWrap in packedDrvCheckAvailNotify",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "def packedDrvNotificationPayloadOk (drvNextAvail : PackedIndex) (notifOff : Nat) (notifWrap : Bool) : Bool :=\n  decide (notifOff == drvNextAvail.index) && decide (notifWrap == drvNextAvail.wrapCounter)",
                "def packedDrvNotificationPayloadOk (drvNextAvail : PackedIndex) (notifOff : Nat) (_notifWrap : Bool) : Bool :=\n  decide (notifOff == drvNextAvail.index)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Driver.lean",
                "  (drv', shouldKick, drv.availCursor.index, drv.availCursor.wrapCounter)",
                "  (drv', shouldKick, drv.availCursor.index, !drv.availCursor.wrapCounter)",
            ),
        ),
        executable_oracle=False,
    ),
    SpecMutant(
        "P07_PAIR_SPLIT_AVAIL_MONOTONIC_DROP_MAX_SIZE",
        "paired_clause",
        "split.avail.monotonic_idx",
        "Drop size <= MAX_QUEUE_SIZE in BOTH splitAvailMonotonicOk and SplitAvailMonotonicStep",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "decide (size ≤ MAX_QUEUE_SIZE) && decide (inFlightCount + delta ≤ size)",
                "decide (inFlightCount + delta ≤ size)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "  size ≤ MAX_QUEUE_SIZE ∧\n  inFlightCount + (newAvailIdx - oldAvailIdx).toNat ≤ size",
                "  True ∧\n  inFlightCount + (newAvailIdx - oldAvailIdx).toNat ≤ size",
            ),
        ),
        executable_oracle=False,
    ),
    SpecMutant(
        "P08_PAIR_SPLIT_LAYOUT_DROP_RINGS_DISJOINT",
        "paired_clause",
        "split.layout.alignment_and_contiguity",
        "Drop desc_avail_disjoint in BOTH VqConfig.splitAreasDisjoint and SplitQueueLayoutOk",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "  GuestRange.disjointBool cfg.splitDescArea cfg.splitAvailArea &&\n",
                "  true &&\n",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "  desc_avail_disjoint : GuestRange.disjoint cfg.splitDescArea cfg.splitAvailArea",
                "  desc_avail_disjoint : True",
            ),
        ),
    ),
    SpecMutant(
        "P09_PAIR_PACKED_LAYOUT_DROP_RINGS_DISJOINT",
        "paired_clause",
        "packed.layout.alignment_and_size",
        "Drop desc_driver_event_disjoint in BOTH VqConfig.packedAreasDisjoint and PackedQueueLayoutOk",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "  GuestRange.disjointBool cfg.packedDescArea cfg.packedDriverArea &&\n",
                "  true &&\n",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "  desc_driver_event_disjoint : GuestRange.disjoint cfg.packedDescArea cfg.packedDriverArea",
                "  desc_driver_event_disjoint : True",
            ),
        ),
    ),
    SpecMutant(
        "P10_PAIR_SPLIT_RAW_ALLOW_ZERO_LEN",
        "paired_clause",
        "split.framing.writable_after_readable",
        "Drop zeroLenReadAfterWriteIsViolation check in BOTH ReadAfterWrite and walkSplitChain/Indirect",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "def ReadAfterWrite (pol : ChainPolicy) (earlier later : SplitDesc) : Prop :=\n  earlier.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ earlier.len.toNat > 0) ∧\n    later.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ later.len.toNat > 0)",
                "def ReadAfterWrite (_pol : ChainPolicy) (earlier later : SplitDesc) : Prop :=\n  earlier.isWrite = true ∧ earlier.len.toNat > 0 ∧\n    later.isWrite = false ∧ later.len.toNat > 0",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "(pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0)",
                "(d.len.toNat > 0)",
                count=0,
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Split.lean",
                "(pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))",
                "decide (d.len.toNat > 0)",
                count=0,
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P11_PAIR_PACKED_RAW_ALLOW_ZERO_LEN",
        "paired_clause",
        "packed.sg.writable_after_readable",
        "Drop zeroLenReadAfterWriteIsViolation check in BOTH PackedReadAfterWrite and walkPackedChain/Indirect",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "def PackedReadAfterWrite (pol : ChainPolicy) (earlier later : PackedDesc) : Prop :=\n  earlier.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ earlier.len.toNat > 0) ∧\n    later.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ later.len.toNat > 0)",
                "def PackedReadAfterWrite (_pol : ChainPolicy) (earlier later : PackedDesc) : Prop :=\n  earlier.isWrite = true ∧ earlier.len.toNat > 0 ∧\n    later.isWrite = false ∧ later.len.toNat > 0",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "(pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0)",
                "(d.len.toNat > 0)",
                count=0,
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "(pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))",
                "decide (d.len.toNat > 0)",
                count=0,
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P14_PAIR_SPLIT_USED_LEN_PRIOR_DROP_POST_CHECK",
        "paired_clause",
        "split.used.len_prior_to_idx",
        "Drop post-idx slot-len-write prohibition in BOTH SplitUsedLenPriorToIdx and splitUsedLenPriorToIdxCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "    (∀ e ∈ pre, e.isIdxWrite = false) ∧\n    (∀ e ∈ post, e.isSlotLenWrite slot = false)",
                "    (∀ e ∈ pre, e.isIdxWrite = false) ∧\n    True",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
                "    (lastSlotLenWrite slot pre == some elem.len) &&\n    post.all (fun e => !e.isSlotLenWrite slot)",
                "    (lastSlotLenWrite slot pre == some elem.len) &&\n    true",
            ),
        ),
        executable_oracle=False,
    ),
    SpecMutant(
        "P15_PAIR_PACKED_EVENT_MODE_ALLOW_DESC_NO_EI",
        "paired_clause",
        "packed.notify.event_suppression_protocol",
        "Allow RingEventMode.Desc when !eventIdx in BOTH PackedEventModeValid and packedEventModeCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "  | .Desc => features.eventIdx = true",
                "  | .Desc => True",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Packed.lean",
                "def packedEventModeCheck (features : VqFeatures) (mode : RingEventMode) : Bool :=\n  match mode with\n  | .Enable => true\n  | .Disable => true\n  | .Desc => features.eventIdx",
                "def packedEventModeCheck (features : VqFeatures) (mode : RingEventMode) : Bool :=\n  match mode with\n  | .Enable => true\n  | .Disable => true\n  | .Desc => true",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P16_PAIR_CONSUMER_WRITE_DROP_PAYLOAD_LEN",
        "paired_clause",
        "split.desc.no_write_readable",
        "Drop payload.length == r.len in BOTH ConsumerMemOpValid and consumerMemOpCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .writeRange r payload => payload.length = r.len ∧ ∀ a ∈ r.flat, a ∈ flatRanges writable",
                "  | .writeRange r _payload => ∀ a ∈ r.flat, a ∈ flatRanges writable",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .writeRange r payload =>\n    let wFlat := flatRanges writable\n    decide (payload.length = r.len) && r.flat.all (fun a => wFlat.contains a)",
                "  | .writeRange r _payload =>\n    let wFlat := flatRanges writable\n    r.flat.all (fun a => wFlat.contains a)",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P17_PAIR_CONSUMER_WRITE_ALLOW_READONLY",
        "paired_clause",
        "split.desc.no_write_readable",
        "Allow writing into readable ranges in BOTH ConsumerMemOpValid and consumerMemOpCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .writeRange r payload => payload.length = r.len ∧ ∀ a ∈ r.flat, a ∈ flatRanges writable",
                "  | .writeRange r payload => payload.length = r.len ∧ ∀ a ∈ r.flat, a ∈ flatRanges readable ++ flatRanges writable",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .writeRange r payload =>\n    let wFlat := flatRanges writable",
                "  | .writeRange r payload =>\n    let wFlat := flatRanges readable ++ flatRanges writable",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P18_PAIR_CONSUMER_DISCARD_ALLOW_READONLY",
        "paired_clause",
        "packed.desc.no_write_readable",
        "Allow discarding readable ranges in BOTH ConsumerMemOpValid and consumerMemOpCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .discardRange r => ∀ a ∈ r.flat, a ∈ flatRanges writable",
                "  | .discardRange r => ∀ a ∈ r.flat, a ∈ flatRanges readable ++ flatRanges writable",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .discardRange r =>\n    let wFlat := flatRanges writable",
                "  | .discardRange r =>\n    let wFlat := flatRanges readable ++ flatRanges writable",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P19_PAIR_CONSUMER_READ_ALLOW_WRITEONLY",
        "paired_clause",
        "split.desc.no_write_readable",
        "Allow reading from write-only ranges in BOTH ConsumerMemOpValid and consumerMemOpCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .readRange r => ∀ a ∈ r.flat, a ∈ flatRanges readable",
                "  | .readRange r => ∀ a ∈ r.flat, a ∈ flatRanges readable ++ flatRanges writable",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  | .readRange r =>\n    let rFlat := flatRanges readable",
                "  | .readRange r =>\n    let rFlat := flatRanges readable ++ flatRanges writable",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P20_PAIR_USED_LEN_ALLOW_UNDERREPORT",
        "paired_clause",
        "split.used.len_and_write_bounds",
        "Relax exact reportedUsedLen == payload.length to <= in BOTH ConsumerUsedLenSound and consumerUsedLenCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  exact_used_len  : reportedUsedLen = payload.length",
                "  exact_used_len  : reportedUsedLen ≤ payload.length",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  decide (reportedUsedLen = payloadLen) &&",
                "  decide (reportedUsedLen ≤ payloadLen) &&",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P21_PAIR_USED_LEN_DROP_WRITABLE_CAP",
        "paired_clause",
        "split.used.len_and_write_bounds",
        "Drop payload.length <= totalRangeBytes writable in BOTH ConsumerUsedLenSound and consumerUsedLenCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  within_writable : payload.length ≤ totalRangeBytes writable",
                "  within_writable : True",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "def consumerUsedLenCheck (writable : List GuestRange)\n    (payloadLen : Nat) (reportedUsedLen : Nat) : Bool :=\n  decide (reportedUsedLen = payloadLen) &&\n  decide (payloadLen ≤ totalRangeBytes writable) &&\n  decide (payloadLen < U32_MOD)",
                "def consumerUsedLenCheck (_writable : List GuestRange)\n    (payloadLen : Nat) (reportedUsedLen : Nat) : Bool :=\n  decide (reportedUsedLen = payloadLen) &&\n  true &&\n  decide (payloadLen < U32_MOD)",
            ),
        ),
        executable_oracle=True,
    ),
    SpecMutant(
        "P22_PAIR_USED_LEN_DROP_U32_BOUND",
        "paired_clause",
        "split.used.len_and_write_bounds",
        "Drop payload.length < U32_MOD in BOTH ConsumerUsedLenSound and consumerUsedLenCheck",
        (
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  fits_u32        : payload.length < U32_MOD",
                "  fits_u32        : True",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean",
                "  decide (payloadLen ≤ totalRangeBytes writable) &&\n  decide (payloadLen < U32_MOD)",
                "  decide (payloadLen ≤ totalRangeBytes writable) &&\n  true",
            ),
        ),
        executable_oracle=True,
    ),
)

MUTANTS_BY_ID: Dict[str, SpecMutant] = {m.mutant_id: m for m in MUTANTS}


def lean_env() -> Dict[str, str]:
    env = os.environ.copy()
    home = Path.home()
    env["PATH"] = f"{home / '.elan' / 'bin'}:{home / '.cargo' / 'bin'}:{env.get('PATH', '')}"
    return env


def apply_edits(base_dir: Path, edits: Tuple[SpecEdit, ...]) -> None:
    src_root = _spec_src_root(base_dir)
    now = time.time() + 5.0
    for ed in edits:
        path = src_root / ed.rel_path
        txt = path.read_text(encoding="utf-8")
        if ed.old not in txt:
            raise RuntimeError(f"Edit target not found in {ed.rel_path}:\n{ed.old!r}")
        new_txt = txt.replace(ed.old, ed.new) if ed.count == 0 else txt.replace(ed.old, ed.new, ed.count)
        if new_txt == txt:
            raise RuntimeError(f"Edit produced no change in {ed.rel_path}")
        path.write_text(new_txt, encoding="utf-8")
        os.utime(path, (now, now))


def validate_all_mutants_apply(lean_root: Path = LEAN_VIRTIO_DIR) -> int:
    """Verify syntactically in memory that every registered mutant applies cleanly."""
    src_root = _spec_src_root(lean_root)
    seen_ids = set()
    file_cache: Dict[str, str] = {}
    for m in MUTANTS:
        if m.mutant_id in seen_ids:
            raise RuntimeError(f"Duplicate mutant_id: {m.mutant_id}")
        seen_ids.add(m.mutant_id)
        staged: Dict[str, str] = {}
        for ed in m.edits:
            if ed.rel_path not in staged:
                if ed.rel_path not in file_cache:
                    file_cache[ed.rel_path] = (src_root / ed.rel_path).read_text(encoding="utf-8")
                staged[ed.rel_path] = file_cache[ed.rel_path]
            txt = staged[ed.rel_path]
            if ed.old not in txt:
                raise RuntimeError(f"Edit target not found in {ed.rel_path}:\n{ed.old!r}")
            new_txt = txt.replace(ed.old, ed.new) if ed.count == 0 else txt.replace(ed.old, ed.new, ed.count)
            if new_txt == txt:
                raise RuntimeError(f"Edit produced no change in {ed.rel_path}")
            staged[ed.rel_path] = new_txt
    return len(MUTANTS)


def _prepare_oracle_only_copy(dst: Path, touched_spec_rels: Sequence[str]) -> None:
    """In an isolated `/tmp` copy ONLY (invoked when `LeanVirtio` failed to compile under a
    mutant), relax `warningAsError` and stub inline `Spec/` theorem proofs with `sorry` so
    `lake build lean_virtio_oracle` compiles native machine code for the mutated Spec defs
    while keeping `lakefile.toml` untouched (reusing Lake's `.olean`/`.o` cache)."""
    now = time.time() + 10.0

    # 1. Relax warningAsError inside touched Spec modules (and stub inline theorems only when
    #    a lower-DAG Spec module was mutated so untouched `.olean`/`.o` caches stay warm).
    inline_thm_specs = {
        "LeanVirtio/Spec/Basic.lean",
        "LeanVirtio/Spec/Virtqueue/Split.lean",
        "LeanVirtio/Spec/Virtqueue/Packed.lean",
        "LeanVirtio/Spec/Virtqueue/Consumer/ByteStream.lean",
        "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean",
        "LeanVirtio/Spec/Virtqueue/StateMachine/Driver.lean",
    }
    lower_dag_touched = any(
        r in {
            "LeanVirtio/Spec/Basic.lean",
            "LeanVirtio/Spec/Features.lean",
            "LeanVirtio/Spec/Virtqueue/Common.lean",
            "LeanVirtio/Spec/Virtqueue/Consumer/ByteStream.lean",
            "LeanVirtio/Spec/Virtqueue/Split.lean",
            "LeanVirtio/Spec/Virtqueue/Packed.lean",
        }
        for r in touched_spec_rels
    )
    stub_targets = (inline_thm_specs if lower_dag_touched else set()) | (
        set(touched_spec_rels) & inline_thm_specs
    )
    if "LeanVirtio/Spec/Virtqueue/StateMachine/Queue.lean" in touched_spec_rels:
        stub_targets.add("LeanVirtio/Spec/Virtqueue/StateMachine/Driver.lean")
    src_dst = _spec_src_root(dst)
    for rel in set(touched_spec_rels) | stub_targets:
        sp = src_dst / rel
        if not sp.is_file():
            continue
        s_txt = sp.read_text(encoding="utf-8")
        if "namespace LeanVirtio" in s_txt and "set_option warningAsError false" not in s_txt:
            s_txt = s_txt.replace(
                "namespace LeanVirtio",
                "namespace LeanVirtio\nset_option warningAsError false",
                1,
            )
        if rel in stub_targets:
            lines = s_txt.splitlines()
            out_lines: List[str] = []
            i = 0
            while i < len(lines):
                if lines[i].lstrip().startswith("theorem "):
                    sig_lines = [lines[i]]
                    i += 1
                    while i < len(lines) and ":=" not in sig_lines[-1]:
                        sig_lines.append(lines[i])
                        i += 1
                    before_assign = "\n".join(sig_lines).split(":=", 1)[0]
                    out_lines.append(before_assign + ":= by sorry")
                    while i < len(lines) and (lines[i] == "" or lines[i].startswith("  ")):
                        i += 1
                    out_lines.append("")
                    continue
                out_lines.append(lines[i])
                i += 1
            s_txt = "\n".join(out_lines) + "\n"
        sp.write_text(s_txt, encoding="utf-8")
        os.utime(sp, (now, now))


def evaluate_mutant(
    mutant: SpecMutant,
    scenarios: Sequence[Tuple[str, str]],
    baseline_scenarios: Sequence[str],
    lean_root: Path = LEAN_VIRTIO_DIR,
    extra_oracle_hook: Optional[Callable[[Path], Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    env = lean_env()
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix=f"lv_mut_{mutant.mutant_id}_") as tmp:
        dst = Path(tmp) / "lean-virtio"

        def _ignore_copy(cur_dir: str, names: List[str]) -> set[str]:
            rel = Path(cur_dir).resolve().relative_to(lean_root.resolve()).as_posix()
            ignored: set[str] = set()
            for n in names:
                if n in {".git", ".beam", "__pycache__", "dist", "target"}:
                    ignored.add(n)
                elif rel == "." and n in {"third_party", "viewer", "docs"}:
                    ignored.add(n)
                elif rel == "trace" and n == "build":
                    ignored.add(n)
                elif rel == ".lake/build/bin" and n.startswith("trace_export"):
                    ignored.add(n)
                elif rel == ".lake/build/ir" and (n == "Tooling" or n.startswith("TraceExport")):
                    ignored.add(n)
            return ignored

        shutil.copytree(lean_root, dst, ignore=_ignore_copy)
        apply_edits(dst, mutant.edits)

        # (b) Proof kill check: LeanVirtioSpecVirtqueue (spec + inline theorems) -> LeanVirtioProofsVirtqueue
        r_lv = subprocess.run(["lake", "build", "LeanVirtioSpecVirtqueue"], cwd=dst, env=env, capture_output=True, text=True)
        lv_ok = r_lv.returncode == 0
        if lv_ok:
            r_st = subprocess.run(["lake", "build", "LeanVirtioProofsVirtqueue"], cwd=dst, env=env, capture_output=True, text=True)
            st_ok = r_st.returncode == 0
            combined = r_st.stdout + "\n" + r_st.stderr
        else:
            st_ok = False
            combined = r_lv.stdout + "\n" + r_lv.stderr
        err_lines = [ln.strip() for ln in combined.splitlines() if "error:" in ln and "build failed" not in ln]
        first_err = err_lines[0] if err_lines else None

        # (a) Executable oracle divergence check (only stub inline spec theorems if LeanVirtio failed to build)
        if not lv_ok:
            _prepare_oracle_only_copy(dst, [ed.rel_path for ed in mutant.edits])
        r_or = subprocess.run(["lake", "build", "lean_virtio_oracle"], cwd=dst, env=env, capture_output=True, text=True)
        or_bin = dst / ".lake" / "build" / "bin" / "lean_virtio_oracle"
        or_built = r_or.returncode == 0 and or_bin.is_file()

        scen_kills: List[str] = []
        extra_data: Dict[str, Any] = {}
        if or_built:
            stdin_payload = "\n".join(cmd for _, cmd in scenarios) + "\n"
            proc = subprocess.run([str(or_bin)], input=stdin_payload, text=True, capture_output=True, check=True)
            mut_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
            for (nm, _), base_ln, mut_ln in zip(scenarios, baseline_scenarios, mut_lines):
                if mut_ln != base_ln:
                    scen_kills.append(nm)
            if extra_oracle_hook is not None:
                extra_data = extra_oracle_hook(or_bin)

        result: Dict[str, Any] = {
            "mutant_id": mutant.mutant_id,
            "category": mutant.category,
            "req_id": mutant.req_id,
            "description": mutant.description,
            "executable_oracle": mutant.executable_oracle,
            "algebraically_redundant": mutant.algebraically_redundant,
            "lean_virtio_compiled": lv_ok,
            "strong_theorems_compiled": st_ok,
            "killed_by_theorems": not st_ok,
            "first_lean_error": first_err,
            "oracle_built": or_built,
            "oracle_build_err": None if or_built else (r_or.stdout + "\n" + r_or.stderr)[-400:],
            "scenario_kill_count": len(scen_kills),
            "scenario_kills_sample": scen_kills[:5],
            "elapsed_sec": round(time.time() - t0, 2),
        }
        result.update(extra_data)
        return result


def run_suite(
    mutant_ids: Optional[Sequence[str]] = None,
    workers: int = 8,
    lean_root: Path = LEAN_VIRTIO_DIR,
    extra_oracle_hook: Optional[Callable[[Path], Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    validate_all_mutants_apply(lean_root)
    selected = [MUTANTS_BY_ID[mid] for mid in mutant_ids] if mutant_ids else list(MUTANTS)

    oracle_bin = lean_root / ".lake" / "build" / "bin" / "lean_virtio_oracle"
    if not oracle_bin.is_file():
        raise FileNotFoundError(f"Missing compiled oracle binary at {oracle_bin}")
    scenarios = tsm.build_scenarios()
    proc = subprocess.run(
        [str(oracle_bin)],
        input="\n".join(cmd for _, cmd in scenarios) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    baseline_scenarios = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]

    t0 = time.time()
    rows: List[Dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=max(1, workers)) as pool:
        futs = {
            pool.submit(evaluate_mutant, m, scenarios, baseline_scenarios, lean_root, extra_oracle_hook): m.mutant_id
            for m in selected
        }
        for fut in as_completed(futs):
            rows.append(fut.result())

    order = [m.mutant_id for m in selected]
    rows.sort(key=lambda r: order.index(r["mutant_id"]))

    non_redundant = [r for r in rows if not r["algebraically_redundant"]]
    unexpected_st_survivals = [r["mutant_id"] for r in non_redundant if r["strong_theorems_compiled"]]
    exec_rows = [r for r in non_redundant if r["executable_oracle"]]
    oracle_build_failures = [r["mutant_id"] for r in exec_rows if not r["oracle_built"]]
    scenario_survivals = [r["mutant_id"] for r in exec_rows if r["oracle_built"] and r["scenario_kill_count"] == 0]

    return {
        "total_mutants": len(rows),
        "non_redundant_mutants": len(non_redundant),
        "algebraically_redundant_mutants": [r["mutant_id"] for r in rows if r["algebraically_redundant"]],
        "scenario_count": len(scenarios),
        "killed_by_lean_virtio": sum(1 for r in non_redundant if not r["lean_virtio_compiled"]),
        "killed_only_by_strong_theorems": sum(
            1 for r in non_redundant if r["lean_virtio_compiled"] and not r["strong_theorems_compiled"]
        ),
        "unexpected_strong_theorems_survivals": unexpected_st_survivals,
        "executable_oracle_mutants": len(exec_rows),
        "oracle_build_failures": oracle_build_failures,
        "killed_by_scenarios": sum(1 for r in exec_rows if r["scenario_kill_count"] > 0),
        "scenario_survivals": scenario_survivals,
        "wall_sec": round(time.time() - t0, 2),
        "results": rows,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--validate-only", action="store_true", help="Validate all mutant patch anchors and exit")
    parser.add_argument("--mutants", nargs="*", default=None, help="Specific mutant IDs to evaluate (default: all)")
    parser.add_argument("--workers", type=int, default=8, help="Parallel worker processes")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report path")
    args = parser.parse_args(argv)

    if args.validate_only:
        n = validate_all_mutants_apply(LEAN_VIRTIO_DIR)
        print(f"OK: validated {n} Lean spec-relaxation mutants cleanly.")
        return 0

    report = run_suite(mutant_ids=args.mutants, workers=args.workers)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"Spec-relaxation audit: {report['non_redundant_mutants']} non-redundant mutants "
        f"(+{len(report['algebraically_redundant_mutants'])} algebraically redundant) in {report['wall_sec']}s\n"
        f"  StrongTheorems kills : {report['non_redundant_mutants'] - len(report['unexpected_strong_theorems_survivals'])}"
        f"/{report['non_redundant_mutants']} (unexpected survivals: {report['unexpected_strong_theorems_survivals']})\n"
        f"  Scenario kills       : {report['killed_by_scenarios']}/{report['executable_oracle_mutants']} "
        f"(survivals: {report['scenario_survivals']}, build_failures: {report['oracle_build_failures']})"
    )
    if (
        report["unexpected_strong_theorems_survivals"]
        or report["oracle_build_failures"]
        or report["scenario_survivals"]
    ):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
