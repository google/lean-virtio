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

"""lv-audit: Offline Trace Auditor for OASIS VIRTIO 1.4 `lv-trace-v1` traces.

A device implementation records what it already does (register accesses it
serves and per-queue service observations) as newline-delimited JSON, see
`TRACE_FORMAT.md`. `lv-audit` replays the trace against the executable
`lean_virtio_oracle` through ONE long-lived subprocess (one request line in,
one response line out) and reports violations with clause citations.

Subcommands:
  audit <trace.jsonl> [--format text|json|sarif] [--out F] [--explain] [--note-should-not]
                      [--viewer-base URL] [--strict-amb21]
  validate <trace.jsonl>

Exit codes: 0 conformant, 1 violations found, 2 malformed input or oracle error.

Python 3.11+ standard library only. Importing this module has no side effects; the
quirk helpers below (`resolve_oracle`, `parse_verdict`, `notify_clause`,
`zero_len_standin_clause` and their constants) are the single shared copy that
`conformance/auditor/explain/lv_explain.py` imports.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tomllib
import urllib.parse
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Iterator, Optional

TOOL_NAME = "lv-audit"
TOOL_VERSION = "0.1.0"
TRACE_FORMAT = "lv-trace-v1"
RESULT_FORMAT = "lv-audit-v1"

AUDIT_DIR = Path(__file__).resolve().parent
AUDITOR_DIR = AUDIT_DIR.parent
REPO_ROOT = AUDIT_DIR.parents[2]
DEFAULT_ORACLE = REPO_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"
EXPLAIN_DIR = AUDITOR_DIR / "explain"
REQUIREMENTS_DIR = REPO_ROOT / "traceability" / "ledgers"
VIEWER_BASE_ENV = "LV_VIEWER_BASE"

# Rule id of every finding that reports missing evidence in the trace (a recorder
# `lv-rec:` note, queue records without descriptors, ...). Such findings use actor
# `recorder`: they say the trace cannot support a verdict, never that the device erred.
RECORDER_INCOMPLETE_RULE = "recorder.incomplete_trace"
RECORDER_NOTE_PREFIX = "lv-rec:"

EXIT_OK = 0
EXIT_VIOLATIONS = 1
EXIT_ERROR = 2

U16 = 1 << 16
U32 = 1 << 32
U64 = 1 << 64
MAX_QUEUE_SIZE = 32768
MAX_FEATURE_BITS = 128
CLAUSE_EMPTY = 0xFFFF

OUTCOME_NAMES = {
    0: "ok",
    1: "driver_violation_tolerated",
    2: "spec_violation",
    3: "safety_or_contract_bug",
    4: "protocol_error",
}
OBLIGATION_NAMES = {0: "may", 1: "must", 2: "must_not"}

# Session-step `outcome=2` (`spec_violation`) reasons caused by the device rather than
# an unlatched driver fault (reported as device `error` findings).
DEVICE_SIDE_SPEC_REASONS = {
    "unexpected_needs_reset",
    "needs_reset_cleared_without_reset",
    "in_order_violation",
    "invalid_completion_id",
}

# ---------------------------------------------------------------------------
# Transport register tables
# ---------------------------------------------------------------------------

# BEGIN GENERATED WIRE OFFSETS (LeanVirtio/Tools/WireOffsets.lean)
PCI_COMMON_DFSELECT = 0x0
PCI_COMMON_DF = 0x4
PCI_COMMON_GFSELECT = 0x8
PCI_COMMON_GF = 0xc
PCI_COMMON_MSIX_CONFIG = 0x10
PCI_COMMON_NUM_QUEUES = 0x12
PCI_COMMON_STATUS = 0x14
PCI_COMMON_CFGGENERATION = 0x15
PCI_COMMON_Q_SELECT = 0x16
PCI_COMMON_Q_SIZE = 0x18
PCI_COMMON_Q_MSIX = 0x1a
PCI_COMMON_Q_ENABLE = 0x1c
PCI_COMMON_Q_NOFF = 0x1e
PCI_COMMON_Q_DESCLO = 0x20
PCI_COMMON_Q_DESCHI = 0x24
PCI_COMMON_Q_DRIVERLO = 0x28
PCI_COMMON_Q_DRIVERHI = 0x2c
PCI_COMMON_Q_DEVICELO = 0x30
PCI_COMMON_Q_DEVICEHI = 0x34
PCI_COMMON_Q_NOTIF_DATA = 0x38
PCI_COMMON_Q_RESET = 0x3a
PCI_COMMON_ADMIN_Q_IDX = 0x3c
PCI_COMMON_ADMIN_Q_NUM = 0x3e
MMIO_REG_MAGIC_VALUE = 0x0
MMIO_REG_VERSION = 0x4
MMIO_REG_DEVICE_ID = 0x8
MMIO_REG_VENDOR_ID = 0xc
MMIO_REG_DEVICE_FEATURES = 0x10
MMIO_REG_DEVICE_FEATURES_SEL = 0x14
MMIO_REG_DRIVER_FEATURES = 0x20
MMIO_REG_DRIVER_FEATURES_SEL = 0x24
MMIO_REG_QUEUE_SEL = 0x30
MMIO_REG_QUEUE_SIZE_MAX = 0x34
MMIO_REG_QUEUE_SIZE = 0x38
MMIO_REG_QUEUE_READY = 0x44
MMIO_REG_QUEUE_NOTIFY = 0x50
MMIO_REG_INTERRUPT_STATUS = 0x60
MMIO_REG_INTERRUPT_ACK = 0x64
MMIO_REG_STATUS = 0x70
MMIO_REG_QUEUE_DESC_LOW = 0x80
MMIO_REG_QUEUE_DESC_HIGH = 0x84
MMIO_REG_QUEUE_DRIVER_LOW = 0x90
MMIO_REG_QUEUE_DRIVER_HIGH = 0x94
MMIO_REG_QUEUE_DEVICE_LOW = 0xa0
MMIO_REG_QUEUE_DEVICE_HIGH = 0xa4
MMIO_REG_SHM_SEL = 0xac
MMIO_REG_SHM_LEN_LOW = 0xb0
MMIO_REG_SHM_LEN_HIGH = 0xb4
MMIO_REG_SHM_BASE_LOW = 0xb8
MMIO_REG_SHM_BASE_HIGH = 0xbc
MMIO_REG_QUEUE_RESET = 0xc0
MMIO_REG_CONFIG_GENERATION = 0xfc
MMIO_REG_CONFIG_BASE = 0x100
# END GENERATED WIRE OFFSETS

# PCI common configuration (§4.1.4.3): offset -> (field name, requirement id,
# value-checked?). Value checks are restricted to registers whose read value
# is fully determined by the transport model and the trace header.
PCI_COMMON_REGS: dict[int, tuple[str, str, bool]] = {
    PCI_COMMON_DFSELECT: ("device_feature_select", "pci.common.feature_selectors", True),
    PCI_COMMON_DF: ("device_feature", "pci.common.feature_selectors", True),
    PCI_COMMON_GFSELECT: ("driver_feature_select", "pci.common.feature_selectors", True),
    PCI_COMMON_GF: ("driver_feature", "pci.common.feature_selectors", True),
    PCI_COMMON_MSIX_CONFIG: ("config_msix_vector", "pci.msix.vector_mapping_and_delivery", True),
    PCI_COMMON_NUM_QUEUES: ("num_queues", "pci.common.readonly_fields", True),
    PCI_COMMON_STATUS: ("device_status", "lifecycle.status.monotonic_init", True),
    # GenerationTracker checks changes, not the numerical value.
    PCI_COMMON_CFGGENERATION: ("config_generation", "config.generation.device_bump_on_change", False),
    PCI_COMMON_Q_SELECT: ("queue_select", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_SIZE: ("queue_size", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_MSIX: ("queue_msix_vector", "pci.msix.vector_mapping_and_delivery", True),
    PCI_COMMON_Q_ENABLE: ("queue_enable", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_NOFF: ("queue_notify_off", "pci.notify.cap_layout", False),
    PCI_COMMON_Q_DESCLO: ("queue_desc_lo", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_DESCHI: ("queue_desc_hi", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_DRIVERLO: ("queue_driver_lo", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_DRIVERHI: ("queue_driver_hi", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_DEVICELO: ("queue_device_lo", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_DEVICEHI: ("queue_device_hi", "pci.common.queue_size_and_enable", True),
    PCI_COMMON_Q_NOTIF_DATA: ("queue_notify_data", "pci.notify.width_and_payload_data", False),
    # VIRTIO_F_RING_RESET (bit 40, §2.6.1, §4.1.4.3): reads 1 while a queue reset is in
    # progress (until the device reports `queue_reset_done`), 0 otherwise.
    PCI_COMMON_Q_RESET: ("queue_reset", "pci.common.queue_reset", True),
    # VIRTIO_F_ADMIN_VQ (bit 41): device-specific values, replayed for access legality.
    PCI_COMMON_ADMIN_Q_IDX: ("admin_queue_index", "pci.common.admin_vq_bounds", False),
    PCI_COMMON_ADMIN_Q_NUM: ("admin_queue_num", "pci.common.admin_vq_bounds", False),
}

# MMIO register block (§4.2.2): offset -> (name, requirement id, value-checked?).
MMIO_REGS: dict[int, tuple[str, str, bool]] = {
    MMIO_REG_MAGIC_VALUE: ("MagicValue", "mmio.probe.magic_version_and_placeholder", True),
    MMIO_REG_VERSION: ("Version", "mmio.probe.magic_version_and_placeholder", True),
    MMIO_REG_DEVICE_ID: ("DeviceID", "mmio.probe.magic_version_and_placeholder", True),
    MMIO_REG_VENDOR_ID: ("VendorID", "mmio.probe.magic_version_and_placeholder", False),
    MMIO_REG_DEVICE_FEATURES: ("DeviceFeatures", "mmio.regs.width_align_direction_and_selectors", True),
    MMIO_REG_DEVICE_FEATURES_SEL: ("DeviceFeaturesSel", "mmio.regs.width_align_direction_and_selectors", False),
    MMIO_REG_DRIVER_FEATURES: ("DriverFeatures", "mmio.regs.width_align_direction_and_selectors", False),
    MMIO_REG_DRIVER_FEATURES_SEL: ("DriverFeaturesSel", "mmio.regs.width_align_direction_and_selectors", False),
    MMIO_REG_QUEUE_SEL: ("QueueSel", "mmio.queue.size_ready_and_post_enable_immutability", False),
    MMIO_REG_QUEUE_SIZE_MAX: ("QueueNumMax", "mmio.queue.size_ready_and_post_enable_immutability", True),
    MMIO_REG_QUEUE_SIZE: ("QueueNum", "mmio.queue.size_ready_and_post_enable_immutability", False),
    MMIO_REG_QUEUE_READY: ("QueueReady", "mmio.queue.size_ready_and_post_enable_immutability", True),
    MMIO_REG_QUEUE_NOTIFY: ("QueueNotify", "lifecycle.notify.no_before_driver_ok", False),
    MMIO_REG_INTERRUPT_STATUS: ("InterruptStatus", "mmio.irq.status_ack_and_reset_clear", True),
    MMIO_REG_INTERRUPT_ACK: ("InterruptACK", "mmio.irq.status_ack_and_reset_clear", False),
    MMIO_REG_STATUS: ("Status", "lifecycle.status.monotonic_init", True),
    MMIO_REG_QUEUE_DESC_LOW: ("QueueDescLow", "mmio.queue.size_ready_and_post_enable_immutability", False),
    MMIO_REG_QUEUE_DESC_HIGH: ("QueueDescHigh", "mmio.queue.size_ready_and_post_enable_immutability", False),
    MMIO_REG_QUEUE_DRIVER_LOW: ("QueueDriverLow", "mmio.queue.size_ready_and_post_enable_immutability", False),
    MMIO_REG_QUEUE_DRIVER_HIGH: ("QueueDriverHigh", "mmio.queue.size_ready_and_post_enable_immutability", False),
    MMIO_REG_QUEUE_DEVICE_LOW: ("QueueDeviceLow", "mmio.queue.size_ready_and_post_enable_immutability", False),
    MMIO_REG_QUEUE_DEVICE_HIGH: ("QueueDeviceHigh", "mmio.queue.size_ready_and_post_enable_immutability", False),
    # Shared memory discovery (§4.2.2): SHMSel selects a region; the four read-only
    # registers return its length / base, or 0xFFFFFFFF (-1) for a non-existent region.
    # The transport model takes the regions from header `mmio.shm_regions`.
    MMIO_REG_SHM_SEL: ("SHMSel", "mmio.regs.width_align_direction_and_selectors", False),
    MMIO_REG_SHM_LEN_LOW: ("SHMLenLow", "mmio.regs.width_align_direction_and_selectors", True),
    MMIO_REG_SHM_LEN_HIGH: ("SHMLenHigh", "mmio.regs.width_align_direction_and_selectors", True),
    MMIO_REG_SHM_BASE_LOW: ("SHMBaseLow", "mmio.regs.width_align_direction_and_selectors", True),
    MMIO_REG_SHM_BASE_HIGH: ("SHMBaseHigh", "mmio.regs.width_align_direction_and_selectors", True),
    # VIRTIO_F_RING_RESET (bit 40, §2.6.1, §4.2.2): QueueReset.
    MMIO_REG_QUEUE_RESET: ("QueueReset", "mmio.queue.reset_and_reenable", True),
    MMIO_REG_CONFIG_GENERATION: ("ConfigGeneration", "config.generation.device_bump_on_change", False),
}

# Transport model rejection tags (`E:<TAG>`) -> requirement id (best-effort hint;
# the explain catalog has the final word).
PCI_ERR_REQ = {
    "NOTIFY_BEFORE_DRIVER_OK": "lifecycle.notify.no_before_driver_ok",
    "FEAT_WRITE_DISALLOWED": "lifecycle.features.immutable_after_features_ok",
    "UNDEF_BITS": "lifecycle.status.monotonic_init",
    "CLEARED_BITS": "lifecycle.status.monotonic_init",
    "BAD_TRANS": "lifecycle.status.monotonic_init",
    "DRIVER_WROTE_NEEDS_RESET": "lifecycle.status.monotonic_init",
    "AFTER_FAILED": "lifecycle.status.failed_and_needs_reset_gates",
    "AFTER_NEEDS_RESET": "lifecycle.status.failed_and_needs_reset_gates",
    "READ_ONLY": "pci.common.readonly_fields",
    "BAD_QSEL": "pci.common.queue_size_and_enable",
    "BAD_QSIZE": "pci.common.queue_size_and_enable",
    "QENABLE_ZERO_FORBIDDEN": "pci.common.queue_size_and_enable",
    "BAD_QENABLE_VAL": "pci.common.queue_size_and_enable",
    "BAD_QLAYOUT": "pci.common.queue_size_and_enable",
    "QCFG_DISALLOWED": "pci.common.post_enable_immutability_and_max_size",
    "Q_ALREADY_ENABLED": "pci.common.post_enable_immutability_and_max_size",
    "CFG_DISALLOWED": "config.access.pre_features_ok_read_only",
    "CFG_OOB": "config.access.width_alignment_and_bounds",
    "INVALID_ACCESS": "config.access.width_alignment_and_bounds",
    "NOTIFY_WIDTH_MISMATCH": "pci.notify.width_and_payload_data",
    "NOTIFY_INACTIVE_Q": "pci.notify.width_and_payload_data",
    "RING_RESET_UNNEGOTIATED": "pci.common.queue_reset",
    "BAD_QRESET_VAL": "pci.common.queue_reset",
    "SUSPEND_UNNEGOTIATED": "lifecycle.suspend.driver_preconditions_and_handshake",
}
MMIO_ERR_REQ = {
    "NOTIFY_BEFORE_DRIVER_OK": "lifecycle.notify.no_before_driver_ok",
    "NOTIFY_INACTIVE_Q": "mmio.queue.size_ready_and_post_enable_immutability",
    "FEAT_WRITE_DISALLOWED": "lifecycle.features.immutable_after_features_ok",
    "UNDEF_BITS": "lifecycle.status.monotonic_init",
    "CLEARED_BITS": "lifecycle.status.monotonic_init",
    "BAD_TRANS": "lifecycle.status.monotonic_init",
    "DRIVER_WROTE_NEEDS_RESET": "lifecycle.status.monotonic_init",
    "AFTER_FAILED": "lifecycle.status.failed_and_needs_reset_gates",
    "AFTER_NEEDS_RESET": "lifecycle.status.failed_and_needs_reset_gates",
    "PLACEHOLDER_DEVICE": "mmio.probe.magic_version_and_placeholder",
    "BAD_WIDTH_OR_ALIGN": "mmio.regs.width_align_direction_and_selectors",
    "UNKNOWN_REG": "mmio.regs.width_align_direction_and_selectors",
    "READ_WRITE_ONLY": "mmio.regs.width_align_direction_and_selectors",
    "WRITE_READ_ONLY": "mmio.regs.width_align_direction_and_selectors",
    "BAD_QSEL": "mmio.queue.size_ready_and_post_enable_immutability",
    "BAD_QSIZE": "mmio.queue.size_ready_and_post_enable_immutability",
    "BAD_QREADY_VAL": "mmio.queue.size_ready_and_post_enable_immutability",
    "BAD_QLAYOUT": "mmio.queue.size_ready_and_post_enable_immutability",
    "QCFG_DISALLOWED": "mmio.queue.size_ready_and_post_enable_immutability",
    "Q_ALREADY_READY": "mmio.queue.size_ready_and_post_enable_immutability",
    "BAD_INT_ACK": "mmio.irq.status_ack_and_reset_clear",
    "CFG_DISALLOWED": "config.access.pre_features_ok_read_only",
    "CFG_OOB": "config.access.width_alignment_and_bounds",
    "RING_RESET_UNNEGOTIATED": "mmio.queue.reset_and_reenable",
    "BAD_QRESET_VAL": "mmio.queue.reset_and_reenable",
    "SUSPEND_UNNEGOTIATED": "lifecycle.suspend.driver_preconditions_and_handshake",
}

# Device-side requirement cited when a value-checked register READ disagrees
# with the model (the access tables above describe driver access rules). Only a
# requirement with a sentence that names the value the device must present for
# that register is cited. `None` means no ledger sentence governs the read value;
# the finding then uses rule id `pci.common.read_value.<register>` /
# `mmio.regs.read_value.<register>` and no requirement (never an unrelated one).
READ_VALUE_REQ: dict[str, dict[str, Optional[str]]] = {
    "pci": {
        # §4.1.4.3.1: "The device MUST present the feature bits it is offering in
        # device_feature ..." / "... any valid feature bits the driver has written in
        # driver_feature ...". The selector registers themselves have no readback rule.
        "device_feature_select": None,
        "device_feature": "pci.common.feature_selectors",
        "driver_feature_select": None,
        "driver_feature": "pci.common.feature_selectors",
        # §4.1.5.1.2.1: "The device MUST return vector mapped to a given event ...".
        "config_msix_vector": "pci.msix.vector_mapping_and_delivery",
        "queue_msix_vector": "pci.msix.vector_mapping_and_delivery",
        "num_queues": None,
        "queue_select": None,
        # §4.1.4.3: queue_size "On reset, specifies the maximum queue size ...".
        "queue_size": "pci.common.post_enable_immutability_and_max_size",
        # Reset value only (see `read_value_requirement`): §4.1.4.3.1 "The device
        # MUST present a 0 in queue_enable on reset."
        "queue_enable": None,
        # No ledger sentence states the read value of the ring address registers.
        "queue_desc_lo": None,
        "queue_desc_hi": None,
        "queue_driver_lo": None,
        "queue_driver_hi": None,
        "queue_device_lo": None,
        "queue_device_hi": None,
        "isr_status": "pci.isr.status_and_read_to_clear",
        # §4.1.4.3.1: "... continue to present 1 in queue_reset as long as the queue reset
        # is ongoing" / "... present 0 in both queue_reset and queue_enable when queue
        # reset has completed".
        "queue_reset": "pci.common.queue_reset",
    },
    "mmio": {
        # §4.2.2.1: "The device MUST return 0x74726976 in MagicValue." / "... value
        # 0x2 in Version." DeviceID, DeviceFeatures, QueueNumMax and QueueReady
        # readback values only appear in the descriptive register table, with no
        # device-presentation requirement of their own in the ledger.
        "MagicValue": "mmio.probe.magic_version_and_placeholder",
        "Version": "mmio.probe.magic_version_and_placeholder",
        "DeviceID": None,
        "DeviceFeatures": None,
        "QueueNumMax": None,
        "QueueReady": None,
        "InterruptStatus": "mmio.irq.status_ack_and_reset_clear",
        # §4.2.2 states the SHM read values ("-1" for a non-existent region) only in the
        # descriptive register table; the ledger folds the sentinel into the driver-actor
        # `mmio.regs.width_align_direction_and_selectors`, so no device requirement is cited.
        "SHMLenLow": None,
        "SHMLenHigh": None,
        "SHMBaseLow": None,
        "SHMBaseHigh": None,
        "QueueReset": "mmio.queue.reset_and_reenable",
    },
}

STATUS_ACKNOWLEDGE = 0x01
STATUS_DRIVER = 0x02
STATUS_DRIVER_OK = 0x04
STATUS_FEATURES_OK = 0x08
STATUS_SUSPEND = 0x10
STATUS_NEEDS_RESET = 0x40
STATUS_FAILED = 0x80
STATUS_INIT_DRIVER_OK = (
    STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_FEATURES_OK | STATUS_DRIVER_OK
)
STATUS_SUSPENDED = (
    STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_FEATURES_OK | STATUS_SUSPEND
)
STATUS_SUSPENDING = STATUS_SUSPENDED | STATUS_DRIVER_OK

# Queue clauses whose verdict depends on the `dirty` evidence (write confinement). A
# step without `dirty` never counts them as exercised (`confinement_unobserved`).
CONFINEMENT_CLAUSE_NAMES = frozenset({
    "split.desc.no_write_readable",
    "split.desc.no_write_desc_table",
    "packed.desc.no_write_readable",
    "consumer.contract.dirty_outside_writable",
})

# `sentence_focus` phrases for read-value findings whose requirement covers several
# registers: the sentence naming the register read is printed first.
READ_VALUE_FOCUS: dict[str, list[str]] = {
    "device_feature": ["in device_feature"],
    "driver_feature": ["in driver_feature"],
    "config_msix_vector": ["on read of config_msix_vector"],
    "queue_msix_vector": ["on read of config_msix_vector"],
    "queue_enable": ["in queue_enable"],
    "isr_status": ["isr status"],
    "MagicValue": ["in magicvalue"],
    "Version": ["in version"],
    "InterruptStatus": ["interruptstatus"],
    "queue_reset": ["in queue_reset"],
    "QueueReset": ["in queuereset"],
}

# MSI-X (§4.1.5.1.2): a vector read-back of NO_VECTOR after the driver wrote a vector
# means the device could not map it, which OASIS allows ("... mapping ... could fail").
VIRTIO_MSI_NO_VECTOR = 0xFFFF
MSIX_VECTOR_REGS = ("config_msix_vector", "queue_msix_vector")


def read_value_requirement(transport: str, reg: Optional[str], expected: int,
                           observed: int) -> Optional[str]:
    """Device/invariant requirement governing the value of a register read."""
    if reg in ("device_status", "Status"):
        diff = expected ^ observed
        if expected == 0:
            return ("pci.common.device_reset_and_sync" if transport == "pci"
                    else "lifecycle.reset.device_zero_and_quiesce")
        if diff & STATUS_NEEDS_RESET:
            return "lifecycle.status.device_operational_and_needs_reset"
        if diff & STATUS_FEATURES_OK:
            return "lifecycle.features.device_offered_and_features_ok"
        return None
    if transport == "pci" and reg == "queue_enable" and expected == 0:
        # A queue that was never enabled since the last reset reads 0.
        return "pci.common.device_reset_and_sync"
    return READ_VALUE_REQ.get(transport, {}).get(reg or "")


# ---------------------------------------------------------------------------
# Feature bits (§2.2, §6)
# ---------------------------------------------------------------------------

VIRTIO_F_EVENT_IDX = 29
VIRTIO_F_VERSION_1 = 32
VIRTIO_F_RING_PACKED = 34

# Transport-common feature bits defined by OASIS VIRTIO 1.4 CS01 §6 (bits 24..49).
_COMMON_FEATURE_BITS = (28, 29, 32, 33, 34, 35, 36, 38, 40, 43)
# PCI-only bits (§6): SR_IOV (37, the auditor models a PCI SR-IOV capability),
# NOTIF_CONFIG_DATA (39) and ADMIN_VQ (41).
_PCI_ONLY_FEATURE_BITS = (37, 39, 41)


def allowed_features_mask(transport: str) -> int:
    """Feature bits a modern OASIS VIRTIO 1.4 device may offer on `transport`.

    Mirrors `allowedFeaturesMask` (LeanVirtio/Spec/Features.lean): device-type
    bits 0..23 and 50..127 plus the transport-common and transport-specific reserved
    bits of §6. Legacy bits 24..27, bit 42, the gaps 30..31 and 44..49, and bits >= 128
    are never valid offers. The oracle's `TRANSPORT_FEATURE_NEGOTIATE` stays the authority;
    this mask is only used to name the offending bits and to sanitize the model offer.
    """
    mask = ((1 << 24) - 1) | (((1 << 78) - 1) << 50)
    bits = _COMMON_FEATURE_BITS + (_PCI_ONLY_FEATURE_BITS if transport == "pci" else ())
    for b in bits:
        mask |= 1 << b
    return mask


def _bit_list(mask: int) -> list[int]:
    return [b for b in range(mask.bit_length()) if mask >> b & 1]


# Ambiguity AMB-21 (traceability/ledgers/transport.toml): §2.2 allocates feature bits 41
# and 42 to the device type (legacy VIRTIO_NET_F_GUEST_RSC4 / _RSC6), while §6 defines
# bit 41 as the PCI-only VIRTIO_F_ADMIN_VQ and the model excludes bit 42. An offer of
# such a bit outside `allowed_features_mask` is reported as an AMB-21 `note` (never an
# error unless `--strict-amb21`), and the bit is masked for the transport replay.
AMB21_ID = "AMB-21"
AMB21_BITS = (41, 42)


def amb21_mask(transport: str) -> int:
    """AMB-21 bits that `allowed_features_mask(transport)` excludes."""
    allowed = allowed_features_mask(transport)
    mask = 0
    for b in AMB21_BITS:
        if not allowed >> b & 1:
            mask |= 1 << b
    return mask


# ---------------------------------------------------------------------------
# Used-buffer notification citations (§2.7.7.2, §2.8.10)
# ---------------------------------------------------------------------------

# The oracle's `missed_must_irq` / `spurious_must_not_irq` verdicts carry the generic
# consumer-contract clause 63 in slot 3. For `missed_must_irq`, the broken rule is the
# ring's used-buffer notification requirement, selected by ring layout and
# VIRTIO_F_EVENT_IDX. `spurious_must_not_irq` is only emitted when zero descriptors were
# completed since the previous check (oracle no-progress contract, clause 63).
# (Shared with lv_explain, which imports these names from this module.)
NOTIFY_IRQ_REASONS = ("missed_must_irq", "spurious_must_not_irq")
NOTIFY_MUST_IRQ_REASON = "missed_must_irq"
NOTIFY_SPURIOUS_IRQ_REASON = "spurious_must_not_irq"
SPURIOUS_NO_COMPLETION_RULE = "queue.contract.spurious_irq_without_completion"
CLAUSE_CONSUMER_CONTRACT = 63           # consumer.contract.used_len_or_irq_violation
CLAUSE_SPLIT_NOTIFY_NO_EVENT_IDX = 19   # split.notify.dev_used_no_event_idx (§2.7.7.2)
CLAUSE_SPLIT_NOTIFY = CLAUSE_SPLIT_NOTIFY_NO_EVENT_IDX
CLAUSE_SPLIT_NOTIFY_EVENT_IDX = 20      # split.notify.dev_used_event_idx (§2.7.7.2)
CLAUSE_PACKED_NOTIFY = 35               # packed.notify.event_suppression_protocol (§2.8.10)


def notify_clause(ring: str, event_idx: bool) -> int:
    """Queue clause id of the used-buffer notification requirement for `ring`."""
    if ring == "packed":
        return CLAUSE_PACKED_NOTIFY
    return CLAUSE_SPLIT_NOTIFY_EVENT_IDX if event_idx else CLAUSE_SPLIT_NOTIFY_NO_EVENT_IDX


def notify_should_not_requirement(ring: str, event_idx: bool) -> str:
    """Requirement id cited by `--note-should-not` for notifications under suppression."""
    if ring == "packed":
        return "packed.notify.event_suppression_protocol"
    return ("split.notify.dev_used_event_idx.should_not" if event_idx
            else "split.notify.dev_used_no_event_idx.should_not")


# ---------------------------------------------------------------------------
# Zero-length descriptor policy fault (`fault=20`, `policyZeroLenDescriptor`)
# ---------------------------------------------------------------------------

# `SESSION_INIT` policy bit 2 (`allow_zero_len_desc`) off makes the oracle reject a chain
# with a zero-length buffer descriptor as fault 20. The verdict then carries the ring's
# writable-after-readable clause in slot 0 (`if fSub == 20 then ...` in
# `LeanVirtio/Oracle/Virtqueue/Session.lean`). No OASIS sentence forbids zero-length descriptors,
# so findings name the policy (rule id below) and never cite that clause. The OASIS-literal
# default is `allow_zero_len_desc: true`; `false` is an opt-in strict policy.
FAULT_POLICY_ZERO_LEN = 20
POLICY_ZERO_LEN_RULE = "queue.policy.zero_len_descriptor"
# Fallback stand-ins (split.framing.writable_after_readable / packed.sg.writable_after_readable)
# when the Lean source is not available (release tarball without `LeanVirtio/`).
_ZERO_LEN_STANDIN_DEFAULT = {"split": 5, "packed": 44}
_ZERO_LEN_STANDIN: dict[Path, dict[str, int]] = {}

# SESSION_INIT policy bits (`SessionPolicy` in LeanVirtio/Oracle/Virtqueue/Session.lean).
POLICY_STRICT_OASIS = 1
POLICY_ENFORCE_RW_ORDER = 2
POLICY_ALLOW_ZERO_LEN_DESC = 4
POLICY_REQUIRE_POW2 = 8
DEFAULT_POLICY_FLAGS = POLICY_STRICT_OASIS | POLICY_ENFORCE_RW_ORDER | POLICY_ALLOW_ZERO_LEN_DESC


def zero_len_standin_clause(ring: str, repo_root: Optional[Path] = None) -> int:
    """Slot-0 stand-in clause of a fault-20 verdict for `ring` (parsed from Session.lean)."""
    root = Path(repo_root).resolve() if repo_root is not None else REPO_ROOT
    cached = _ZERO_LEN_STANDIN.get(root)
    if cached is None:
        found: dict[str, int] = {}
        try:
            sess_path = root / "LeanVirtio" / "Oracle" / "Virtqueue" / "Session.lean"
            if not sess_path.is_file():
                sess_path = root / "spec" / "Oracle" / "Virtqueue" / "Session.lean"
            src = sess_path.read_text(encoding="utf-8")
            for cid, kind in re.findall(
                    r"if fSub == 20 then (\d+) else (split|packed)FaultClauseId", src):
                found[kind] = int(cid)
        except (OSError, UnicodeDecodeError):
            pass
        cached = {k: found.get(k, v) for k, v in _ZERO_LEN_STANDIN_DEFAULT.items()}
        _ZERO_LEN_STANDIN[root] = cached
    return cached["packed" if ring == "packed" else "split"]


_LEDGER: Optional[dict[str, dict]] = None


def ledger_requirements() -> dict[str, dict]:
    """Requirement records of `traceability/ledgers/*.toml` by id ({} if unavailable)."""
    global _LEDGER
    if _LEDGER is None:
        reqs: dict[str, dict] = {}
        paths = sorted(REQUIREMENTS_DIR.glob("*.toml")) if REQUIREMENTS_DIR.is_dir() else []
        for path in paths:
            if path.name == "spec_audit_allowlist.toml":
                continue
            try:
                with open(path, "rb") as fh:
                    doc = tomllib.load(fh)
            except (OSError, tomllib.TOMLDecodeError):
                continue
            for r in doc.get("requirements") or []:
                if isinstance(r, dict) and isinstance(r.get("id"), str):
                    reqs.setdefault(r["id"], r)
        _LEDGER = reqs
    return _LEDGER


def ledger_actor(req_id: Optional[str]) -> Optional[str]:
    """`actor` of a requirement in `traceability/ledgers/*.toml` (None if unknown)."""
    if req_id is None:
        return None
    actor = ledger_requirements().get(req_id, {}).get("actor")
    return actor if isinstance(actor, str) else None


# SESSION_INIT rejection reasons -> requirement id.
INIT_ERR_REQ = {
    "split": {
        "invalid_queue_size": "split.layout.max_queue_size",
        "non_pow2_queue_size": "split.layout.queue_size_power_of_two",
        "unaligned_ring_layout": "split.layout.alignment_and_contiguity",
        "ring_outside_ram": "split.layout.alignment_and_contiguity",
        "overlapping_ring_areas": "split.layout.alignment_and_contiguity",
        "ring_u64_overflow": "split.layout.alignment_and_contiguity",
    },
    "packed": {
        "invalid_queue_size": "packed.layout.alignment_and_size",
        "non_pow2_queue_size": "packed.layout.alignment_and_size",
        "unaligned_ring_layout": "packed.layout.alignment_and_size",
        "ring_outside_ram": "packed.layout.alignment_and_size",
        "overlapping_ring_areas": "packed.layout.alignment_and_size",
        "ring_u64_overflow": "packed.layout.alignment_and_size",
    },
}

QUEUE_MESSAGES = {
    "ok": "queue {q}: service step conforms",
    "idle": "queue {q}: idle service step conforms",
    "used_len_exceeds_writable_cap": (
        "queue {q}: used element id={uid} reports len={ulen}, larger than the "
        "device-writable capacity {cap} of that buffer"
    ),
    "dirty_outside_writable": (
        "queue {q}: device wrote guest memory outside every device-writable buffer "
        "made available to it"
    ),
    "missed_must_irq": (
        "queue {q}: device did not send a used-buffer notification although the "
        "notification suppression state required one"
    ),
    "spurious_must_not_irq": (
        "queue {q}: device sent a used-buffer notification with no new descriptor "
        "completions since the previous check (oracle no-progress contract, not "
        "OASIS notification suppression)"
    ),
    "oob_used_id": "queue {q}: used element id={uid} is out of range for the queue",
    "unpopped_or_dup_used_id": (
        "queue {q}: used element id={uid} does not name a buffer the device has "
        "taken from the available ring (never made available, or already used)"
    ),
    "used_after_needs_reset": (
        "queue {q}: device wrote used element id={uid} after DEVICE_NEEDS_RESET was latched"
    ),
    "needs_reset_cleared_without_reset": (
        "queue {q}: DEVICE_NEEDS_RESET cleared without a device reset"
    ),
    "unexpected_needs_reset": (
        "queue {q}: device signalled DEVICE_NEEDS_RESET although the oracle found no fault"
    ),
    "in_order_violation": (
        "queue {q}: device completed buffer id={uid} out of available-ring order "
        "while VIRTIO_F_IN_ORDER was negotiated"
    ),
    "invalid_completion_id": (
        "queue {q}: used element id={uid} reported a packed descriptor slot count "
        "(`used[].slots`) that does not match the completed buffer chain"
    ),
    "fault_latched_needs_reset": (
        "queue {q}: driver fault '{fault_token}' correctly latched with DEVICE_NEEDS_RESET"
    ),
    "halted_needs_reset": "queue {q}: queue halted after DEVICE_NEEDS_RESET",
    "driver_violation_tolerated": (
        "queue {q}: driver violated the protocol; device behavior tolerated"
    ),
}


class TraceError(Exception):
    """Malformed trace input (exit 2)."""

    def __init__(self, line: int, msg: str):
        super().__init__(f"line {line}: {msg}")
        self.line = line
        self.msg = msg


class OracleError(Exception):
    """Oracle subprocess failure or protocol error (exit 2)."""


# ---------------------------------------------------------------------------
# Field parsing and validation
# ---------------------------------------------------------------------------

_INT_RE = re.compile(r"\A(?:0[xX][0-9a-fA-F]+|[0-9]+)\Z")
# Longest accepted integer string: a 128-bit value is 34 characters in `0x` hex and 39
# decimal digits. Longer strings are rejected before conversion (no quadratic int parse).
_INT_MAX_CHARS = 48
_HEX_BYTES_RE = re.compile(r"\A(?:[0-9a-fA-F]{2})+\Z")
_EXT_PREFIX = "x_"
_COMMON_KEYS = {"type", "ts", "seq"}


def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"non-standard JSON constant {token!r}")


def parse_int(value: Any) -> Optional[int]:
    """Parse a JSON number or a decimal / `0x` hexadecimal string; None if invalid.

    Decimal strings may have leading zeros (`"0123"` is 123, never octal). Whitespace is
    rejected (aligned with `lv-trace-v1.schema.json`).
    """
    if isinstance(value, bool):
        return None
    if isinstance(value, int):
        return value if value >= 0 else None
    if isinstance(value, str):
        if len(value) > _INT_MAX_CHARS or not _INT_RE.fullmatch(value):
            return None
        return int(value[2:], 16) if value[:2] in ("0x", "0X") else int(value, 10)
    return None


class _Rec:
    """Small helper that validates fields of one JSON record."""

    def __init__(self, rec: dict, line: int, where: str):
        self.rec = rec
        self.line = line
        self.where = where

    def fail(self, msg: str) -> None:
        raise TraceError(self.line, f"{self.where}: {msg}")

    def check_keys(self, allowed: set[str], *, allow_common: bool = True) -> None:
        for k in self.rec:
            if k in allowed:
                continue
            if allow_common and (k in _COMMON_KEYS or k.startswith(_EXT_PREFIX)):
                continue
            self.fail(f"unknown field '{k}'")

    def int_(self, key: str, limit: int, required: bool = True,
             default: Optional[int] = None, src: Optional[dict] = None) -> Optional[int]:
        src = self.rec if src is None else src
        if key not in src:
            if required:
                self.fail(f"missing required field '{key}'")
            return default
        v = parse_int(src[key])
        if v is None:
            self.fail(f"field '{key}' must be a non-negative integer or decimal/0x string")
        if v >= limit:
            self.fail(f"field '{key}'={v:#x} out of range (< {limit:#x})")
        return v

    def bool_(self, key: str, default: bool = False, src: Optional[dict] = None,
              *, allow_int: bool = True) -> bool:
        src = self.rec if src is None else src
        if key not in src:
            return default
        v = src[key]
        if isinstance(v, bool):
            return v
        if allow_int and isinstance(v, int) and v in (0, 1):
            return bool(v)
        self.fail(f"field '{key}' must be a boolean")
        return default

    def list_(self, key: str, required: bool = False) -> list:
        if key not in self.rec:
            if required:
                self.fail(f"missing required field '{key}'")
            return []
        v = self.rec[key]
        if not isinstance(v, list):
            self.fail(f"field '{key}' must be an array")
        return v

    def obj_items(self, key: str, required: bool = False) -> list["_Rec"]:
        out = []
        for i, item in enumerate(self.list_(key, required)):
            if not isinstance(item, dict):
                self.fail(f"{key}[{i}] must be an object")
            out.append(_Rec(item, self.line, f"{self.where}.{key}[{i}]"))
        return out

    def ranges(self, key: str, required: bool = False) -> list[tuple[int, int]]:
        out = []
        for i, item in enumerate(self.list_(key, required)):
            out.append(parse_range(item, self.line, f"{self.where}.{key}[{i}]"))
        return out


def parse_range(item: Any, line: int, where: str) -> tuple[int, int]:
    if isinstance(item, list) and len(item) == 2:
        base, ln = parse_int(item[0]), parse_int(item[1])
    elif isinstance(item, dict) and set(item) == {"addr", "len"}:
        base, ln = parse_int(item["addr"]), parse_int(item["len"])
    else:
        raise TraceError(line, f"{where}: range must be [base, len] or {{\"addr\", \"len\"}}")
    if base is None or ln is None:
        raise TraceError(line, f"{where}: range values must be non-negative integers")
    if base >= U64:
        raise TraceError(line, f"{where}: range base {base:#x} out of range (< {U64:#x})")
    if ln >= U64:
        raise TraceError(line, f"{where}: range len {ln:#x} out of range (< {U64:#x})")
    if base + ln > U64:
        raise TraceError(line, f"{where}: range [{base:#x}, +{ln:#x}) overflows 64 bits")
    return base, ln


@dataclass
class QueueCfg:
    index: int
    max_size: int
    size: Optional[int] = None
    desc: Optional[int] = None
    driver: Optional[int] = None
    device: Optional[int] = None
    layout: Optional[str] = None

    def fully_specified(self) -> bool:
        return None not in (self.size, self.desc, self.driver, self.device)


@dataclass
class Header:
    transport: str
    device_features: int
    ram: list[tuple[int, int]]
    queues: list[QueueCfg]
    driver_features: Optional[int] = None
    msix: bool = False
    msix_vectors: int = 0
    mmio_device_id: int = 1
    mmio_shm_regions: list[tuple[int, int]] = field(default_factory=list)
    policy_flags: int = DEFAULT_POLICY_FLAGS
    producer: Optional[str] = None
    line: int = 1


def parse_header(rec: Any, line: int) -> Header:
    if not isinstance(rec, dict):
        raise TraceError(line, "header must be a JSON object")
    r = _Rec(rec, line, "header")
    if rec.get("type") != "header":
        r.fail("first record must have \"type\": \"header\"")
    r.check_keys({"format", "transport", "device_features", "driver_features", "ram",
                  "queues", "pci", "mmio", "policy", "producer"})
    if rec.get("format") != TRACE_FORMAT:
        r.fail(f"field 'format' must be \"{TRACE_FORMAT}\"")
    transport = rec.get("transport")
    if transport not in ("pci", "mmio"):
        r.fail("field 'transport' must be \"pci\" or \"mmio\"")
    dev_feat = r.int_("device_features", 1 << MAX_FEATURE_BITS)
    drv_feat = r.int_("driver_features", 1 << MAX_FEATURE_BITS, required=False)
    ram = r.ranges("ram", required=True)
    if not ram:
        r.fail("field 'ram' must list at least one guest RAM range")
    queues: list[QueueCfg] = []
    for i, q in enumerate(r.obj_items("queues", required=True)):
        q.check_keys({"index", "max_size", "size", "desc", "driver", "device", "layout"},
                     allow_common=False)
        idx = q.int_("index", U16)
        if idx != i:
            q.fail(f"queues must be listed by consecutive index from 0 (expected {i})")
        layout = q.rec.get("layout")
        if layout is not None and layout not in ("split", "packed"):
            q.fail("field 'layout' must be \"split\" or \"packed\"")
        if (layout == "split" and drv_feat is not None
                and (drv_feat >> VIRTIO_F_RING_PACKED) & 1):
            q.fail("layout \"split\" contradicts VIRTIO_F_RING_PACKED in header.driver_features")
        size = q.int_("size", MAX_QUEUE_SIZE + 1, required=False)
        if size == 0:
            q.fail("field 'size' must be >= 1")
        queues.append(QueueCfg(
            index=idx,
            max_size=q.int_("max_size", MAX_QUEUE_SIZE + 1),
            size=size,
            desc=q.int_("desc", U64, required=False),
            driver=q.int_("driver", U64, required=False),
            device=q.int_("device", U64, required=False),
            layout=layout,
        ))
    hdr = Header(transport=transport, device_features=dev_feat, ram=ram, queues=queues,
                 driver_features=drv_feat, line=line)
    if "pci" in rec:
        if transport != "pci" or not isinstance(rec["pci"], dict):
            r.fail("field 'pci' requires transport \"pci\" and must be an object")
        p = _Rec(rec["pci"], line, "header.pci")
        p.check_keys({"msix", "msix_vectors"}, allow_common=False)
        hdr.msix = p.bool_("msix")
        hdr.msix_vectors = p.int_("msix_vectors", 0x801, required=False, default=0)
    if "mmio" in rec:
        if transport != "mmio" or not isinstance(rec["mmio"], dict):
            r.fail("field 'mmio' requires transport \"mmio\" and must be an object")
        m = _Rec(rec["mmio"], line, "header.mmio")
        m.check_keys({"device_id", "shm_regions"}, allow_common=False)
        hdr.mmio_device_id = m.int_("device_id", U32, required=False, default=1)
        hdr.mmio_shm_regions = m.ranges("shm_regions")
    if "policy" in rec:
        if not isinstance(rec["policy"], dict):
            r.fail("field 'policy' must be an object")
        p = _Rec(rec["policy"], line, "header.policy")
        p.check_keys({"strict_oasis", "enforce_rw_order", "allow_zero_len_desc", "require_pow2"},
                     allow_common=False)
        flags = 0
        flags |= POLICY_STRICT_OASIS if p.bool_("strict_oasis", True) else 0
        flags |= POLICY_ENFORCE_RW_ORDER if p.bool_("enforce_rw_order", True) else 0
        # OASIS VIRTIO 1.4 states no rule against zero-length descriptors: accept them by
        # default; `false` is an opt-in strict policy (TRACE_FORMAT.md section 5).
        flags |= POLICY_ALLOW_ZERO_LEN_DESC if p.bool_("allow_zero_len_desc", True) else 0
        flags |= POLICY_REQUIRE_POW2 if p.bool_("require_pow2", False) else 0
        hdr.policy_flags = flags
    if "producer" in rec:
        if not isinstance(rec["producer"], str):
            r.fail("field 'producer' must be a string")
        hdr.producer = rec["producer"]
    return hdr


@dataclass
class Event:
    line: int
    type: str
    rec: dict
    # Normalized payload (filled in by `parse_event`).
    data: dict = field(default_factory=dict)


def _width_limit(width: int) -> int:
    return 1 << (8 * width)


def parse_event(rec: Any, line: int, hdr: Header) -> Optional[Event]:
    """Validate and normalize one non-header record."""
    if not isinstance(rec, dict):
        raise TraceError(line, "record must be a JSON object")
    typ = rec.get("type")
    if typ == "note":
        # Free-form producer note. Recorder degradation notes (`lv-rec: ...`) become
        # `recorder.incomplete_trace` warnings; other notes are reported as notes.
        if "text" in rec:
            text = rec["text"]
            if not isinstance(text, str):
                raise TraceError(line, "note: field 'text' must be a string")
        elif "message" in rec:
            text = rec["message"]
            if not isinstance(text, str):
                raise TraceError(line, "note: field 'message' must be a string")
        else:
            text = ""
        return Event(line=line, type="note", rec=rec, data={"text": text})
    if typ == "header":
        raise TraceError(line, "duplicate header record")
    r = _Rec(rec, line, str(typ))
    ev = Event(line=line, type=str(typ), rec=rec)
    nq = len(hdr.queues)
    if typ == "reg":
        r.check_keys({"dir", "space", "off", "width", "value"})
        d = rec.get("dir")
        if d not in ("r", "w"):
            r.fail("field 'dir' must be \"r\" or \"w\"")
        space = rec.get("space", "mmio" if hdr.transport == "mmio" else None)
        allowed = ("common", "device", "isr", "notify") if hdr.transport == "pci" else ("mmio",)
        if space not in allowed:
            r.fail(f"field 'space' must be one of {', '.join(allowed)} for transport "
                   f"\"{hdr.transport}\"")
        if space == "isr":
            if d != "r":
                r.fail("ISR status is read-only")
            width = r.int_("width", 9, required=False, default=1)
            if width != 1:
                r.fail("ISR status reads are 1 byte wide")
            off = r.int_("off", U32, required=False, default=0)
        else:
            off = r.int_("off", U32)
            width = r.int_("width", 9)
            if width not in (1, 2, 4, 8):
                r.fail("field 'width' must be 1, 2, 4 or 8")
        if space == "notify" and d != "w":
            r.fail("notifications are driver writes")
        value = r.int_("value", _width_limit(width), required=(d == "w"))
        ev.data = {"dir": d, "space": space, "off": off, "width": width, "value": value}
    elif typ == "dev":
        e = rec.get("event")
        if "ok" in rec and e not in ("suspend_done", "resume_done"):
            r.fail("field 'ok' is only allowed for suspend_done and resume_done")
        if e == "config_change":
            r.check_keys({"event", "off", "data"})
            off = r.int_("off", U32)
            data = rec.get("data")
            if not isinstance(data, str) or not _HEX_BYTES_RE.fullmatch(data):
                r.fail("field 'data' must be a non-empty even-length hex string")
            ev.data = {"event": e, "off": off, "data": data.lower()}
        elif e == "needs_reset":
            r.check_keys({"event"})
            ev.data = {"event": e}
        elif e in ("used_irq", "queue_reset_done"):
            r.check_keys({"event", "queue"})
            q = r.int_("queue", U16)
            if e == "queue_reset_done" and q >= nq:
                r.fail(f"queue {q} is not declared in the header")
            ev.data = {"event": e, "queue": q}
        elif e in ("suspend_done", "resume_done"):
            r.check_keys({"event", "ok"})
            ev.data = {"event": e, "ok": r.bool_("ok", True, allow_int=False)}
        else:
            r.fail("field 'event' must be config_change, needs_reset, used_irq, "
                   "queue_reset_done, suspend_done or resume_done")
    elif typ in ("split", "packed"):
        common = {"queue", "descs", "indirect", "used", "dirty", "irq", "needs_reset",
                  "driver_violated"}
        if typ == "split":
            r.check_keys(common | {"avail_flags", "avail_idx", "used_event", "avail_ring"})
        else:
            r.check_keys(common | {"event_off_wrap", "event_flags", "kick"})
        q = r.int_("queue", U16)
        if q >= nq:
            r.fail(f"queue {q} is not declared in the header")
        data: dict[str, Any] = {"queue": q}
        if typ == "split":
            data["avail_flags"] = r.int_("avail_flags", U16, required=False, default=0)
            data["avail_idx"] = r.int_("avail_idx", U16)
            data["used_event"] = r.int_("used_event", U16, required=False, default=0)
            descs = []
            for d in r.obj_items("descs"):
                d.check_keys({"idx", "addr", "len", "flags", "next"}, allow_common=False)
                descs.append((d.int_("idx", MAX_QUEUE_SIZE), d.int_("addr", U64),
                              d.int_("len", U32), d.int_("flags", U16),
                              d.int_("next", U16, required=False, default=0)))
            for d in r.obj_items("indirect"):
                d.check_keys({"slot", "idx", "addr", "len", "flags", "next"}, allow_common=False)
                # With "slot" (descriptor-table index of the INDIRECT descriptor) the entry
                # belongs to that descriptor's own table; without it, to the queue's single
                # shared shadow table (TRACE_FORMAT.md section 8).
                slot = d.int_("slot", MAX_QUEUE_SIZE, required=False)
                sub = d.int_("idx", MAX_QUEUE_SIZE)
                descs.append((f"{slot}@{sub}" if slot is not None else MAX_QUEUE_SIZE + sub,
                              d.int_("addr", U64), d.int_("len", U32), d.int_("flags", U16),
                              d.int_("next", U16, required=False, default=0)))
            data["descs"] = descs
            ring = []
            for a in r.obj_items("avail_ring"):
                a.check_keys({"slot", "head"}, allow_common=False)
                ring.append((a.int_("slot", U16), a.int_("head", U16)))
            data["avail_ring"] = ring
            used = []
            for u in r.obj_items("used"):
                u.check_keys({"id", "len"}, allow_common=False)
                used.append((u.int_("id", U32), u.int_("len", U32), None))
            data["used"] = used
        else:
            data["event_off_wrap"] = r.int_("event_off_wrap", U16, required=False, default=0)
            data["event_flags"] = r.int_("event_flags", U16, required=False, default=0)
            kick = None
            if "kick" in rec:
                if not isinstance(rec["kick"], dict):
                    r.fail("field 'kick' must be an object {\"off\", \"wrap\"}")
                k = _Rec(rec["kick"], line, "packed.kick")
                k.check_keys({"off", "wrap"}, allow_common=False)
                kick = (k.int_("off", MAX_QUEUE_SIZE), k.bool_("wrap"))
            data["kick"] = kick
            descs = []
            for d in r.obj_items("descs"):
                d.check_keys({"slot", "addr", "len", "id", "flags"}, allow_common=False)
                descs.append((str(d.int_("slot", MAX_QUEUE_SIZE)), d.int_("addr", U64),
                              d.int_("len", U32), d.int_("id", U16), d.int_("flags", U16)))
            for d in r.obj_items("indirect"):
                d.check_keys({"slot", "idx", "addr", "len", "id", "flags"}, allow_common=False)
                descs.append((f"{d.int_('slot', MAX_QUEUE_SIZE)}@{d.int_('idx', U16)}",
                              d.int_("addr", U64), d.int_("len", U32),
                              d.int_("id", U16, required=False, default=0), d.int_("flags", U16)))
            data["descs"] = descs
            used = []
            for u in r.obj_items("used"):
                u.check_keys({"id", "len", "slots"}, allow_common=False)
                slots = u.int_("slots", U16, required=False)
                if slots == 0:
                    u.fail("field 'slots' must be >= 1")
                used.append((u.int_("id", U16), u.int_("len", U32), slots))
            data["used"] = used
        data["dirty"] = r.ranges("dirty")
        # Evidence presence (TRACE_FORMAT.md section 7, capability table): an absent key
        # means "not observed", an empty list means "observed, nothing there".
        data["has_dirty"] = "dirty" in rec
        data["has_descs"] = "descs" in rec or "indirect" in rec
        data["has_avail_ring"] = "avail_ring" in rec
        data["has_irq"] = "irq" in rec
        data["irq"] = r.bool_("irq")
        data["needs_reset"] = r.bool_("needs_reset")
        data["driver_violated"] = r.bool_("driver_violated")
        ev.data = data
    else:
        raise TraceError(line, f"unknown record type {typ!r}")
    return ev


def iter_trace(path: Path) -> Iterator[tuple[int, Any]]:
    """Yield (1-based line number, decoded JSON) for every non-blank, non-comment line.

    Every malformed input (non-UTF-8 bytes, invalid JSON, oversized integers, nesting deep
    enough to exhaust the parser) raises TraceError, so the CLI exits 2.
    """
    try:
        fh = open(path, "rb")
    except OSError as exc:
        raise TraceError(0, f"cannot open trace: {exc}") from exc
    with fh:
        lineno = 0
        while True:
            try:
                raw_bytes = fh.readline()
            except OSError as exc:
                raise TraceError(lineno + 1, f"cannot read trace: {exc}") from exc
            if not raw_bytes:
                break
            lineno += 1
            try:
                raw = raw_bytes.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise TraceError(lineno, f"invalid UTF-8 at byte {exc.start}: "
                                         f"{exc.reason}") from exc
            s = raw.strip()
            if not s or s.startswith("#"):
                continue
            try:
                rec = json.loads(s, parse_constant=_reject_json_constant)
            except json.JSONDecodeError as exc:
                raise TraceError(lineno, f"invalid JSON: {exc.msg}") from exc
            except RecursionError as exc:
                raise TraceError(lineno, "invalid JSON: nesting too deep") from exc
            except ValueError as exc:  # e.g. integer literal above the int digit limit
                raise TraceError(lineno, f"invalid JSON: {exc}") from exc
            yield lineno, rec


def iter_events(path: Path) -> Iterator[tuple[Header, Optional[Event]]]:
    """Validate a trace while streaming it; first yields (header, None)."""
    hdr: Optional[Header] = None
    for lineno, rec in iter_trace(path):
        if hdr is None:
            hdr = parse_header(rec, lineno)
            yield hdr, None
            continue
        ev = parse_event(rec, lineno, hdr)
        if ev is not None:
            yield hdr, ev
    if hdr is None:
        raise TraceError(0, "empty trace: missing header record")


# ---------------------------------------------------------------------------
# Oracle client
# ---------------------------------------------------------------------------

def resolve_oracle(cli_value: Optional[str]) -> Path:
    """Oracle path from `--oracle`, then `$LEAN_VIRTIO_ORACLE`, then the repo default.

    The result is absolute (`Path.resolve()`), so a relative `--oracle ./x` runs that
    file and is never looked up on `$PATH` by `subprocess`.
    """
    raw = cli_value or os.environ.get("LEAN_VIRTIO_ORACLE") or None
    path = Path(raw).expanduser() if raw else DEFAULT_ORACLE
    try:
        return path.resolve()
    except (OSError, RuntimeError):
        return path.absolute()


class Oracle:
    """One long-lived `lean_virtio_oracle` subprocess: one line in, one line out."""

    def __init__(self, path: Path):
        if not path.is_file() or not os.access(path, os.X_OK):
            raise OracleError(f"oracle binary not found or not executable: {path} "
                              "(build it with `lake build lean_virtio_oracle`, "
                              "or pass --oracle / set LEAN_VIRTIO_ORACLE)")
        self.path = path
        self.requests = 0
        try:
            self.proc = subprocess.Popen(
                [str(path.absolute())], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL, text=True, encoding="utf-8", bufsize=1)
        except OSError as exc:
            raise OracleError(f"cannot start oracle {path}: {exc}") from exc
        self._catalog: Optional[dict[int, str]] = None
        self._sections: dict[int, Optional[str]] = {}

    def ask(self, line: str) -> str:
        if "\n" in line or "\r" in line or not line.strip():
            raise OracleError("internal error: invalid oracle request line")
        assert self.proc.stdin is not None and self.proc.stdout is not None
        try:
            self.proc.stdin.write(line + "\n")
            self.proc.stdin.flush()
            resp = self.proc.stdout.readline()
        except (BrokenPipeError, OSError, UnicodeDecodeError) as exc:
            raise OracleError(f"oracle pipe failure: {exc}") from exc
        if not resp:
            raise OracleError(f"oracle exited unexpectedly (request: {line[:120]})")
        self.requests += 1
        return resp.rstrip("\r\n")

    def close(self) -> None:
        try:
            if self.proc.stdin:
                self.proc.stdin.close()
            self.proc.wait(timeout=10)
        except (OSError, subprocess.TimeoutExpired):
            self.proc.kill()
            try:
                self.proc.wait(timeout=5)
            except (OSError, subprocess.TimeoutExpired):
                pass
        finally:
            if self.proc.stdout:
                self.proc.stdout.close()

    def clause_catalog(self) -> dict[int, str]:
        if self._catalog is None:
            resp = self.ask("CLAUSE_CATALOG")
            if not resp.startswith("CLAUSES "):
                raise OracleError(f"unexpected CLAUSE_CATALOG response: {resp[:120]}")
            cat: dict[int, str] = {}
            for item in resp[len("CLAUSES "):].split(","):
                cid, _, name = item.partition(":")
                if cid.isascii() and cid.isdigit():
                    cat[int(cid)] = name
            self._catalog = cat
        return self._catalog

    def clause_section(self, cid: int) -> Optional[str]:
        if cid not in self._sections:
            resp = self.ask(f"CLAUSE_CATALOG {cid}")
            parts = resp.split()
            self._sections[cid] = parts[3] if len(parts) == 4 and parts[0] == "CLAUSE" else None
        return self._sections[cid]


# `VERDICT` keys this client needs (PROTOCOL.md section 2.2). The line is parsed by key:
# keys may be appended before `reason=` in a later minor protocol version and unknown
# keys are ignored.
_VERDICT_INT_KEYS = ("outcome", "fault", "obligation", "err", "used_id", "used_len",
                     "writable_cap")


def _parse_nonneg_dec(raw: str) -> int:
    if not (raw and len(raw) <= _INT_MAX_CHARS and raw.isascii() and raw.isdigit()):
        raise ValueError(f"non-negative integer expected, got {raw[:40]!r}")
    return int(raw, 10)


def parse_verdict(resp: str) -> dict:
    """Parse a `VERDICT k=v ...` line by key (unknown keys ignored); OracleError if invalid."""
    parts = resp.split()
    if not parts or parts[0] != "VERDICT":
        raise OracleError(f"unexpected SESSION_STEP response: {resp[:160]}")
    kv: dict[str, str] = {}
    for tok in parts[1:]:
        k, sep, v = tok.partition("=")
        if not sep or not k:
            raise OracleError(f"malformed VERDICT field {tok[:40]!r}: {resp[:160]}")
        kv.setdefault(k, v)
    try:
        out: dict[str, Any] = {k: _parse_nonneg_dec(kv[k]) for k in _VERDICT_INT_KEYS}
        nr = kv["needs_reset"]
        if nr not in ("0", "1"):
            raise ValueError("needs_reset")
        clauses = [_parse_nonneg_dec(c) for c in kv["clauses"].split(",")]
        if len(clauses) != 4:
            raise ValueError("clauses")
        reason = kv["reason"]
    except (KeyError, ValueError) as exc:
        raise OracleError(f"unexpected SESSION_STEP response ({exc}): {resp[:160]}") from exc
    out.update({"needs_reset": nr == "1", "clauses": clauses, "reason": reason})
    return out


# ---------------------------------------------------------------------------
# Auditor
# ---------------------------------------------------------------------------

def _hex(n: int) -> str:
    return f"{n:#x}"


def _dash(items: list[str]) -> str:
    return ",".join(items) if items else "-"


@dataclass
class TStep:
    token: str
    line: int
    origin: str          # "reg" (driver access), "dev" (device event), "implicit"
    reg_name: Optional[str] = None
    requirement: Optional[str] = None
    observed: Optional[int] = None
    width: int = 0
    compare: bool = False
    feat_sel: int = 0    # device feature word selected at a device_feature read
    drv_feat_sel: int = 0  # driver feature word selected at a driver_feature write
    written: Optional[int] = None  # value of a driver write
    cfg_off: Optional[int] = None  # device-specific config offset (data access or update)
    cfg_data: Optional[bytes] = None  # bytes of a device config update (`config_change`)


GEN_REQ = "config.generation.device_bump_on_change"


class GenerationTracker:
    """Check that reading changed data is followed by a changed generation.

    Remember the byte before each update and the generation last seen before it.
    This allows devices to advance the counter either on update or on data read.
    """

    def __init__(self, transport: str):
        self.pci = transport == "pci"
        self.exercised = False
        self.reset()

    def reset(self) -> None:
        self.last_gen: Optional[int] = None
        self.seen_read = False  # has the driver read device config since reset?
        self.known: dict[int, int] = {}
        self.before: dict[int, dict[int, int]] = {}  # offset -> generation -> old byte
        self.moved: set[int] = set()  # offsets changed since the latest generation read
        self.deferred: dict[int, tuple[int, set[int]]] = {}  # final byte and generations
        self.owed: dict[int, int] = {}  # stale generation -> first changed read's line

    def _update(self, off: int, value: int, bases: set[int]) -> None:
        old = self.known.get(off)
        self.known[off] = value
        # Changes before the first driver config read need not advance the
        # generation (PCI §4.1.4.3.1 counts changes since config was last read).
        if not self.seen_read or old is None or old == value:
            return
        before = self.before.setdefault(off, {})
        # Each MMIO generation read starts a new snapshot, even if the number repeats.
        for gen in bases:
            if not self.pci and gen == self.last_gen and off not in self.moved:
                before[gen] = old
            else:
                before.setdefault(gen, old)
        self.moved.add(off)

    def _data(self, step: TStep, off: int) -> None:
        for i in range(step.width):
            k = off + i
            before = self.before.pop(k, {})
            if step.written is not None:
                self.known[k] = (step.written >> (8 * i)) & 0xFF
                continue
            if step.observed is not None:
                self.known[k] = (step.observed >> (8 * i)) & 0xFF
            for gen, old in before.items():
                if self.known[k] != old:
                    self.owed.setdefault(gen, step.line)
        # PCI §4.1.4.3.1 counts changes since *any* part was last read.
        # MMIO §4.2.2.1 also covers snapshots spanning multiple reads.
        if step.written is None:
            self.seen_read = True
            if self.pci:
                self.before.clear()

    def step(self, step: TStep, tag: str, status: int, is_reset: bool) -> Optional[tuple[int, int]]:
        """Return the stale generation and the line that observed changed data."""
        if tag.startswith("E:"):
            return None
        if is_reset:
            self.reset()
        elif step.token in ("NR", "CS:0", "CR:0") or (
                step.reg_name in ("device_status", "Status") and step.written is not None
                and step.written & STATUS_FAILED):
            self.deferred.clear()
        elif step.token == "CR:1":
            # Publish only the final staged bytes, relative to the pre-resume value too.
            for off, (value, bases) in self.deferred.items():
                if self.last_gen is not None:
                    bases.add(self.last_gen)
                self._update(off, value, bases)
            self.deferred.clear()
        elif step.cfg_off is not None and step.cfg_data is not None:
            defer = status & STATUS_SUSPEND and not status & (STATUS_FAILED | STATUS_NEEDS_RESET)
            bases = {self.last_gen} if self.last_gen is not None else set()
            for off, value in enumerate(step.cfg_data, step.cfg_off):
                if defer:
                    _, prior = self.deferred.get(off, (value, set()))
                    self.deferred[off] = (value, prior | bases)
                else:
                    self._update(off, value, bases)
        elif (step.cfg_off is not None and step.reg_name == "device_config"
              and (step.written is not None or tag.startswith("R:"))):
            self._data(step, step.cfg_off)
        elif (step.reg_name in ("config_generation", "ConfigGeneration")
              and tag.startswith("R:")):
            self.moved.clear()
            if step.observed is None:
                # A generation read without a value still ends the current
                # snapshot; drop obligations we can no longer confirm.
                self.last_gen = None
                self.owed.clear()
                return None
            self.last_gen = step.observed
            line = self.owed.get(step.observed)
            if self.owed and line is None:
                self.exercised = True
            self.owed.clear()
            if line is not None:
                return step.observed, line
        return None


class Auditor:
    def __init__(self, oracle: Oracle, hdr: Header, trace_name: str,
                 note_should_not: bool = False, strict_amb21: bool = False):
        self.oracle = oracle
        self.hdr = hdr
        self.trace_name = trace_name
        self.note_should_not = note_should_not
        self.strict_amb21 = strict_amb21
        self.tsteps: list[TStep] = []
        self.has_reg = False
        self.sessions: dict[int, Optional[int]] = {}
        self.layouts: dict[int, str] = {}
        self.nr_emitted = False
        self.verdicts: list[dict] = []
        self.ex_clauses: set[int] = set()
        self.ex_reqs: set[str] = set()
        self.records = 0
        self.queue_steps = 0
        self.catalog = oracle.clause_catalog()
        self.event_idx: dict[int, bool] = {}
        self.dev_feat_sel = 0
        self.drv_feat_sel = 0
        self._offer_state: Optional[dict] = None
        self._transport_cache: Optional[tuple[int, dict]] = None
        # Queue-service gate (§3.1.1 DRIVER_OK, queue enable / QueueReady): transport state
        # re-derived only after a step that can change status or queue enablement.
        self.status_written = False
        self._gate_state: Optional[dict] = None
        self._gate_dirty = True
        # Evidence bookkeeping (TRACE_FORMAT.md section 7).
        self.qevidence: dict[int, dict[str, bool]] = {}
        self.irq_evidence = False
        self.confinement_unobserved = False
        self.incomplete_notes: list[str] = []
        self.trace_notes: list[dict] = []
        self.confinement_clauses = {
            cid for cid, name in self.catalog.items() if name in CONFINEMENT_CLAUSE_NAMES}

    # -- device feature offer (§2.2.2, §6) --------------------------------
    def _negotiate_device_ok(self, offered: int) -> bool:
        """Oracle verdict on the validity of a device feature offer (`devOk`)."""
        cmd = f"TRANSPORT_FEATURE_NEGOTIATE|{self.hdr.transport}|1|-|{_hex(offered)}|0x0"
        resp = self.oracle.ask(cmd)
        f = resp.split("|")
        if len(f) != 6 or f[0] != "RES" or f[1] not in ("0", "1"):
            raise OracleError(f"unexpected TRANSPORT_FEATURE_NEGOTIATE response: {resp[:160]}")
        return f[1] == "1"

    def _offer(self) -> dict:
        """Validate the header's device feature offer once and pick the model offer.

        When the offer sets bits that OASIS VIRTIO 1.4 does not define for the transport
        (and removing exactly those bits yields a valid offer), the transport model is fed
        the offer without them: the invalid offer is reported once as a device finding,
        and the rest of the exchange (FEATURES_OK, queue configuration, queue service) is
        still audited instead of collapsing into a rejected FEATURES_OK.
        """
        if self._offer_state is None:
            raw = self.hdr.device_features
            st = {"offered": raw, "model": raw, "invalid": 0, "valid": True,
                  "model_valid": True}
            if not self._negotiate_device_ok(raw):
                invalid = raw & ~allowed_features_mask(self.hdr.transport)
                st["valid"] = False
                st["invalid"] = invalid
                if invalid and self._negotiate_device_ok(raw & ~invalid):
                    st["model"] = raw & ~invalid
                else:
                    st["model_valid"] = False
            self._offer_state = st
        return self._offer_state

    def _offer_finding(self) -> None:
        st = self._offer()
        if st["valid"]:
            # The oracle accepted the device offer (`TRANSPORT_FEATURE_NEGOTIATE` devOk).
            self.ex_reqs.update(("lifecycle.features.device_offered_and_features_ok",
                                 "lifecycle.features.version_1_required"))
            return
        tkind = self.hdr.transport
        base = {"line": self.hdr.line, "layer": "transport", "transport": tkind,
                "step": None, "step_index": None, "tag": None, "register": None,
                "severity": "error", "actor": "device", "outcome": None,
                "offered": _hex(st["offered"])}
        if st["model_valid"]:
            base["model_device_features"] = _hex(st["model"])
        tail = ("; the remaining exchange is audited against the offer without them "
                f"({_hex(st['model'])})" if st["model_valid"] else "")
        invalid = st["invalid"]
        amb = invalid & amb21_mask(tkind)
        hard = invalid & ~amb
        missing_v1 = not (st["offered"] >> VIRTIO_F_VERSION_1) & 1
        rid = "lifecycle.features.device_offered_and_features_ok"
        if hard:
            bits = _bit_list(hard)
            self._add({**base, "invalid_bits": bits,
                       "reason": "device_offered_invalid_features",
                       "rule_id": rid, "requirement": rid,
                       "sentence_focus": ["reserved feature bits"],
                       "message": (f"device offers feature bit(s) {', '.join(map(str, bits))} "
                                   "that OASIS VIRTIO 1.4 does not define for the "
                                   f"{tkind.upper()} transport" + tail)})
            tail = ""
        if amb:
            bits = _bit_list(amb)
            self._add({**base, "invalid_bits": bits,
                       "severity": "error" if self.strict_amb21 else "note",
                       "reason": "device_offered_ambiguous_features",
                       "rule_id": rid, "requirement": rid,
                       "ambiguity_ids": [AMB21_ID],
                       "sentence_focus": ["device-specific", "reserved feature bits"],
                       "message": (f"device offers feature bit(s) {', '.join(map(str, bits))}: "
                                   "OASIS VIRTIO 1.4 §2.2 allocates bits 41 and 42 to the "
                                   "device type (legacy VIRTIO_NET_F_GUEST_RSC4/RSC6), while "
                                   "§6 defines bit 41 as the PCI-only VIRTIO_F_ADMIN_VQ and "
                                   "the modern feature model excludes them on the "
                                   f"{tkind.upper()} transport (ambiguity {AMB21_ID}; "
                                   + ("reported as an error under --strict-amb21"
                                      if self.strict_amb21 else
                                      "not a violation by default, use --strict-amb21 "
                                      "to fail on it") + ")" + tail)})
        if missing_v1:
            v1_rid = "lifecycle.features.version_1_required"
            self._add({**base, "invalid_bits": [],
                       "reason": "device_offer_missing_version_1",
                       "rule_id": v1_rid, "requirement": v1_rid,
                       "sentence_focus": ["device must offer", "must offer virtio_f_version_1"],
                       "message": "device does not offer VIRTIO_F_VERSION_1 (bit 32)"})
        elif not st["model_valid"] and not hard:
            self._add({**base, "invalid_bits": [],
                       "reason": "device_offered_invalid_features",
                       "rule_id": rid, "requirement": rid,
                       "sentence_focus": ["reserved feature bits"],
                       "message": "device feature offer is invalid under OASIS VIRTIO 1.4"})

    # -- transport -------------------------------------------------------
    def _transport_cmd(self, tokens: Optional[list[str]] = None) -> str:
        h = self.hdr
        max_sizes = _dash([str(q.max_size) for q in h.queues])
        ram = ";".join(f"{_hex(b)},{_hex(n)}" for b, n in h.ram)
        if tokens is None:
            tokens = [s.token for s in self.tsteps]
        steps = ";".join(tokens) or "NONE"
        feat = _hex(self._offer()["model"])
        if h.transport == "pci":
            return (f"TRANSPORT_PCI_TRACE|{feat}|{max_sizes}|{ram}|{int(h.msix)}|"
                    f"{h.msix_vectors}|{steps}")
        mmio_cfg = str(h.mmio_device_id)
        if h.mmio_shm_regions:
            mmio_cfg += "@" + ";".join(f"{_hex(b)},{_hex(n)}" for b, n in h.mmio_shm_regions)
        return f"TRANSPORT_MMIO_TRACE|{feat}|{max_sizes}|{ram}|{steps}|{mmio_cfg}"

    def _ask_transport(self, tokens: list[str]) -> dict:
        cmd = self._transport_cmd(tokens)
        resp = self.oracle.ask(cmd)
        if not resp.startswith("RES|"):
            raise OracleError(f"transport replay rejected by oracle: {resp[:160]}")
        f = resp.split("|")
        n = 11 if self.hdr.transport == "pci" else 10
        if len(f) != n:
            raise OracleError(f"unexpected transport response arity: {resp[:160]}")
        queues = []
        min_slot_fields = 7 if self.hdr.transport == "pci" else 6
        try:
            if f[8] != "-":
                for slot in f[8].split(","):
                    p = slot.split(":")
                    if len(p) < min_slot_fields:
                        raise ValueError("queue slot arity")
                    queues.append({"size": int(p[0]), "enabled": p[1] == "1",
                                   "resetting": p[2] == "1",
                                   "desc": int(p[3], 0), "driver": int(p[4], 0),
                                   "device": int(p[5], 0)})
            status, drv_feat = int(f[1]), int(f[2], 0)
        except (IndexError, ValueError) as exc:
            raise OracleError(f"unexpected transport response: {resp[:160]}") from exc
        outs = [] if f[n - 1] == "-" else f[n - 1].split(",")
        if len(outs) != len(tokens):
            raise OracleError("transport replay returned a step count mismatch")
        return {"status": status, "driver_features": drv_feat, "queues": queues,
                "outs": outs, "command_len": len(cmd), "recovery": []}

    def _eval_transport(self) -> dict:
        """Replay the transport steps recorded so far (cached per step count).

        If FEATURES_OK was rejected only because the driver accepted feature bits outside
        the (model) offer, and the trace shows that the device kept FEATURES_OK anyway, the
        steps are replayed a second time with those driver feature writes masked to the
        offer. The result then carries the replayed tags, except at the FEATURES_OK write
        and at the Status read that shows FEATURES_OK, which keep the tags of the first
        replay so that both primary findings are still reported (`recovery`).
        """
        if self._transport_cache is not None and self._transport_cache[0] == len(self.tsteps):
            return self._transport_cache[1]
        tokens = [s.token for s in self.tsteps]
        st = self._ask_transport(tokens)
        points = self._feature_recovery_points(st["outs"])
        if points:
            masked = list(tokens)
            for p in points:
                for k, tok in p["rewrites"].items():
                    masked[k] = tok
            st2 = self._ask_transport(masked)
            good = [p for p in points if st2["outs"][p["fok"]] == "OK"]
            if good and len(good) < len(points):
                masked = list(tokens)
                for p in good:
                    for k, tok in p["rewrites"].items():
                        masked[k] = tok
                st2 = self._ask_transport(masked)
                good = [p for p in good if st2["outs"][p["fok"]] == "OK"]
            if good:
                outs = list(st2["outs"])
                for p in good:
                    outs[p["fok"]] = st["outs"][p["fok"]]
                    outs[p["read"]] = st["outs"][p["read"]]
                st2["outs"] = outs
                st2["recovery"] = good
                st = st2
        self._transport_cache = (len(self.tsteps), st)
        return st

    _STATUS_REGS = ("device_status", "Status")
    _DRIVER_FEATURE_REGS = ("driver_feature", "DriverFeatures")

    def _status_width(self) -> int:
        return 1 if self.hdr.transport == "pci" else 4

    def _is_reset(self, step: TStep) -> bool:
        return (step.origin == "reg" and step.reg_name in self._STATUS_REGS
                and step.width == self._status_width()
                and step.written == 0)

    def _driver_feature_writes(self, idx: int, outs: list[str]) -> tuple[int, dict[int, int]]:
        """Driver features validly written (`outs[k] == "OK"`) since the last reset before `idx`.

        Returns (accepted feature mask, {step index: selected word}) for the driver
        feature writes that make up the mask (the last accepted write to each word wins).
        """
        words: dict[int, tuple[int, int]] = {}
        for k in range(idx - 1, -1, -1):
            s = self.tsteps[k]
            if self._is_reset(s) and outs[k] == "OK":
                break
            if (outs[k] == "OK" and s.origin == "reg"
                    and s.reg_name in self._DRIVER_FEATURE_REGS
                    and s.written is not None and s.drv_feat_sel < 4
                    and s.drv_feat_sel not in words):
                words[s.drv_feat_sel] = (k, s.written)
        mask = 0
        for sel, (_k, v) in words.items():
            mask |= (v & (U32 - 1)) << (32 * sel)
        return mask, {k: sel for sel, (k, _v) in words.items()}

    def _feature_recovery_points(self, outs: list[str]) -> list[dict]:
        """FEATURES_OK rejections caused only by unoffered driver bits (see TRACE_FORMAT §6.2)."""
        model = self._offer()["model"]
        raw = self._offer()["offered"]
        points = []
        for idx, tag in enumerate(outs):
            if tag != "FOK_REJ" or not self._offer()["model_valid"]:
                continue
            accepted, writes = self._driver_feature_writes(idx, outs)
            unoffered = accepted & ~model
            if not unoffered:
                continue
            read = None
            for k in range(idx + 1, len(self.tsteps)):
                s = self.tsteps[k]
                if self._is_reset(s) and outs[k] == "OK":
                    break
                if s.reg_name in self._STATUS_REGS and s.observed is not None:
                    read = k
                    break
            if read is None or not self.tsteps[read].observed & STATUS_FEATURES_OK:
                continue  # the device did reject FEATURES_OK: the first replay is right
            rewrites = {}
            for k, sel in writes.items():
                s = self.tsteps[k]
                nv = s.written & (model >> (32 * sel)) & (U32 - 1)
                rewrites[k] = s.token.rsplit(":", 1)[0] + ":" + _hex(nv)
            points.append({"fok": idx, "read": read, "rewrites": rewrites,
                           "accepted": accepted, "unoffered": unoffered,
                           "never_offered": accepted & ~raw,
                           "masked": accepted & model})
        return points

    def _reg_meta(self, space: str, off: int) -> tuple[Optional[str], Optional[str], bool]:
        if space == "common":
            name, req, cmp_ = PCI_COMMON_REGS.get(off, (None, None, False))
            return name, req, cmp_
        if space == "isr":
            return "isr_status", "pci.isr.status_and_read_to_clear", True
        if space == "device":
            return "device_config", "config.access.width_alignment_and_bounds", False
        if space == "notify":
            return "notify", "pci.notify.width_and_payload_data", False
        if off >= MMIO_REG_CONFIG_BASE:
            return "device_config", "config.access.width_alignment_and_bounds", False
        name, req, cmp_ = MMIO_REGS.get(off, (None, None, False))
        return name, req, cmp_

    def on_reg(self, ev: Event) -> None:
        d = ev.data
        self.has_reg = True
        space, off, w, v = d["space"], d["off"], d["width"], d["value"]
        name, req, cmp_ = self._reg_meta(space, off)
        if (d["dir"] == "w" and w == 4
                and name in ("device_feature_select", "DeviceFeaturesSel",
                             "driver_feature_select", "DriverFeaturesSel")):
            can_sel = not (self.hdr.transport == "mmio" and self.hdr.mmio_device_id == 0)
            if can_sel and self.status_written:
                can_sel = not (self._gate()["status"] & STATUS_SUSPEND)
            if can_sel:
                if name in ("device_feature_select", "DeviceFeaturesSel"):
                    self.dev_feat_sel = v
                else:
                    self.drv_feat_sel = v
        if space == "common":
            tok = f"RC:{_hex(off)}:{w}" if d["dir"] == "r" else f"WC:{_hex(off)}:{w}:{_hex(v)}"
        elif space == "device":
            tok = f"RDC:{_hex(off)}:{w}" if d["dir"] == "r" else f"WDC:{_hex(off)}:{w}:{_hex(v)}"
        elif space == "isr":
            tok = "ISR"
        elif space == "notify":
            # `TRANSPORT_PCI_TRACE` parses `N:w:v` with `parseU32OrHexM`; for an 8-byte
            # write, `stepPci` always rejects `w != 2/4` (`NOTIFY_WIDTH_MISMATCH` or
            # `NOTIFY_BEFORE_DRIVER_OK`) before inspecting `rawVal`, so masking to u32
            # avoids `ERR|RANGE` while reporting the exact transport violation.
            tok = f"N:{w}:{_hex(v & (U32 - 1))}"
        else:
            tok = f"R:{_hex(off)}:{w}" if d["dir"] == "r" else f"W:{_hex(off)}:{w}:{_hex(v)}"
        self.tsteps.append(TStep(
            token=tok, line=ev.line, origin="reg", reg_name=name, requirement=req,
            observed=v if d["dir"] == "r" else None, width=w,
            compare=cmp_ and d["dir"] == "r" and v is not None,
            feat_sel=self.dev_feat_sel, drv_feat_sel=self.drv_feat_sel,
            written=v if d["dir"] == "w" else None,
            cfg_off=(off if space == "device"
                     else off - MMIO_REG_CONFIG_BASE
                     if space == "mmio" and off >= MMIO_REG_CONFIG_BASE else None)))
        status_off = PCI_COMMON_STATUS if self.hdr.transport == "pci" else MMIO_REG_STATUS
        status_w = self._status_width()
        if d["dir"] == "w" and space in ("common", "mmio"):
            gate_offs = ((PCI_COMMON_STATUS, PCI_COMMON_Q_ENABLE, PCI_COMMON_Q_RESET)
                         if self.hdr.transport == "pci"
                         else (MMIO_REG_STATUS, MMIO_REG_QUEUE_READY, MMIO_REG_QUEUE_RESET))
            if off in gate_offs:
                self._gate_dirty = True
            if off == status_off and w == status_w:
                self.status_written = True
                if v == 0 and not (self.hdr.transport == "mmio" and self.hdr.mmio_device_id == 0):
                    self._device_reset()

    def _free_session(self, q: int) -> None:
        sid = self.sessions.pop(q, None)
        if sid is not None:
            self.oracle.ask(f"SESSION_FREE {sid}")
        self.layouts.pop(q, None)
        self.event_idx.pop(q, None)
        self.qevidence.pop(q, None)

    def _device_reset(self) -> None:
        for q in list(self.sessions):
            self._free_session(q)
        self.dev_feat_sel = 0
        self.drv_feat_sel = 0
        self.nr_emitted = False
        self._gate_dirty = True

    def _irq_requirement(self) -> str:
        if self.hdr.transport == "mmio":
            return "mmio.irq.status_ack_and_reset_clear"
        if self.hdr.msix:
            return "pci.msix.vector_mapping_and_delivery"
        return "pci.isr.status_and_read_to_clear"

    def on_dev(self, ev: Event) -> None:
        d = ev.data
        e = d["event"]
        cfg_off: Optional[int] = None
        cfg_data: Optional[bytes] = None
        if e == "config_change":
            tok, req = f"UC:{_hex(d['off'])}:{d['data']}", GEN_REQ
            cfg_off, cfg_data = d["off"], bytes.fromhex(d["data"])
        elif e == "needs_reset":
            tok, req = "NR", "lifecycle.status.device_operational_and_needs_reset"
            self.nr_emitted = True
            self._gate_dirty = True
        elif e == "queue_reset_done":
            # VIRTIO_F_RING_RESET: end the queue's oracle session only when the transport
            # actually had a queue reset in progress (otherwise `CQR:q` is rejected and
            # the live session's cursors remain intact).
            q = d["queue"]
            tok = f"CQR:{q}"
            req = ("pci.common.queue_reset" if self.hdr.transport == "pci"
                   else "mmio.queue.reset_and_reenable")
            should_free = not self.has_reg
            if self.has_reg:
                g = self._gate()
                status = g["status"]
                tq = g["queues"][q] if q < len(g["queues"]) else None
                can_reset = not (status & (STATUS_SUSPEND | STATUS_FAILED | STATUS_NEEDS_RESET))
                should_free = bool(can_reset and tq is not None and tq["resetting"])
            if should_free:
                self._free_session(q)
            self._gate_dirty = True
        elif e in ("suspend_done", "resume_done"):
            tok = f"{'CS' if e == 'suspend_done' else 'CR'}:{int(d['ok'])}"
            req = "lifecycle.suspend.device_completion_or_needs_reset"
            self._gate_dirty = True
        else:
            tok, req = f"SU:{d['queue']}", self._irq_requirement()
            self.irq_evidence = True
        self.tsteps.append(TStep(token=tok, line=ev.line, origin="dev", requirement=req,
                                 cfg_off=cfg_off, cfg_data=cfg_data))

    def on_note(self, ev: Event) -> None:
        """A producer `note` record: `lv-rec:` notes report a degraded recording."""
        text = ev.data["text"]
        base = {"line": ev.line, "layer": "trace", "outcome": None, "requirement": None,
                "text": text}
        if text.strip().startswith(RECORDER_NOTE_PREFIX):
            self._incomplete(f"line {ev.line}: {text.strip()}")
            self._add({**base, "severity": "warning", "actor": "recorder",
                       "reason": "recorder_note", "rule_id": RECORDER_INCOMPLETE_RULE,
                       "incomplete_evidence": True,
                       "message": (f"recorder reported a degraded trace: {text.strip()}; "
                                   "verdicts near this point may rest on incomplete evidence")})
        else:
            # Free-form producer notes are context, not findings: they never change the
            # verdict and are listed under `trace_notes` (and in the text report).
            self.trace_notes.append({"line": ev.line, "text": text})

    def _incomplete(self, note: str) -> None:
        if note not in self.incomplete_notes:
            self.incomplete_notes.append(note)

    # -- queue-service gate (§3.1.1, §3.4.2, §4.1.4.3, §4.2.2) -------------
    def _suspend_phase(self, outs: list[str]) -> str:
        """§3.4 suspend sub-phase ('none', 'suspending', 'suspended', 'resuming').

        Mirrors `Lifecycle.lean` / `Pci.lean` / `Mmio.lean`: writing `STATUS_SUSPENDING`
        (0x1f) from live enters 'suspending'; `CS:1` enters 'suspended' (0x1b); writing
        0x1f from 'suspended' enters 'resuming'; `CR:1`, failure (`CS:0`/`CR:0`/`NR`),
        `FAILED`, or reset returns to 'none'.
        """
        phase = "none"
        status_w = self._status_width()
        for step, tag in zip(self.tsteps, outs):
            if tag != "OK":
                continue
            if self._is_reset(step):
                phase = "none"
            elif (step.origin == "reg" and step.reg_name in self._STATUS_REGS
                  and step.written is not None and step.width == status_w):
                if step.written & STATUS_FAILED:
                    phase = "none"
                elif step.written == STATUS_SUSPENDING:
                    phase = "resuming" if phase == "suspended" else "suspending"
                else:
                    phase = "none"
            elif step.token == "NR":
                phase = "none"
            elif step.token == "CS:1":
                phase = "suspended"
            elif step.token in ("CS:0", "CR:1", "CR:0"):
                phase = "none"
        return phase

    def _gate(self) -> dict:
        """Transport status, suspend sub-phase, and per-queue enablement at current position."""
        if self._gate_dirty or self._gate_state is None:
            st = self._eval_transport()
            self._gate_state = {
                "status": st["status"],
                "queues": st["queues"],
                "suspend_phase": self._suspend_phase(st["outs"]),
            }
            self._gate_dirty = False
        return self._gate_state

    def _queue_gate(self, ev: Event, q: int) -> bool:
        """True if the queue may be serviced now; otherwise reports a device error.

        Mirrors `canStepBridgedQueue` (`LeanVirtio/Spec/Transport/Runtime.lean`):
        - Live (`DRIVER_OK` without `SUSPEND`/`FAILED`/`DEVICE_NEEDS_RESET`) and queue
          enabled & not resetting: allows all service records.
        - Suspending drain (`0x0f -> 0x1f` before `suspend_done`) on an enabled,
          non-resetting queue: allows draining already in-flight completions
          (`used`/`dirty`/`irq`) when no new available buffers are consumed, while
          blocking new buffer consumption (§3.4.2).
        - `STATUS_SUSPENDED` (`0x1b`), resuming (`0x1b -> 0x1f`), `DEVICE_NEEDS_RESET`,
          `FAILED`, pre-`DRIVER_OK`, disabled queue, or queue reset in progress: blocks
          active queue service without wiping live queue sessions (cursors survive
          suspend/resume and MMIO `QueueReady=0` stop/re-enable).
        Applies only when the trace records the transport from a status write on (so the
        model knows DRIVER_OK and queue enablement); queue-only traces are not gated.
        """
        if not (self.has_reg and self.status_written):
            return True
        if not self._offer()["model_valid"]:
            # The device offer itself is invalid and unrecoverable (reported once at the
            # header): the model never reaches FEATURES_OK / DRIVER_OK, so it cannot gate.
            return True
        g = self._gate()
        status = g["status"]
        phase = g["suspend_phase"]
        tq = g["queues"][q] if q < len(g["queues"]) else None
        pci = self.hdr.transport == "pci"
        d = ev.data
        consumes_new = bool(d["descs"] or d.get("avail_ring") or d.get("kick") is not None)
        drains = bool(d["used"] or d["irq"] or d["dirty"])
        active = consumes_new or drains
        disabled = tq is None or not tq["enabled"] or tq["resetting"]

        if status & STATUS_NEEDS_RESET:
            kind = "queue_service_after_needs_reset"
            rid = "lifecycle.status.device_operational_and_needs_reset"
            focus = ["device_needs_reset"]
            why = (f"after DEVICE_NEEDS_RESET was latched (device status {_hex(status)}; "
                   "the device must not service virtqueues until reset)")
        elif status & STATUS_FAILED:
            kind = "queue_service_after_failed"
            rid = "lifecycle.status.device_operational_and_needs_reset"
            focus = ["before driver_ok", "set device_needs_reset"]
            why = (f"after FAILED was set in device status ({_hex(status)}; "
                   "the device is no longer operational until reset)")
        elif status & STATUS_SUSPEND:
            if status == STATUS_SUSPENDING and phase == "suspending":
                if disabled:
                    kind = "queue_service_while_disabled"
                    rid = ("pci.common.queue_size_and_enable" if pci
                           else "mmio.queue.size_ready_and_post_enable_immutability")
                    focus = ["queue_enable"] if pci else ["access virtqueue contents when queueready"]
                    reg = "queue_enable" if pci else "QueueReady"
                    if tq is not None and tq["resetting"]:
                        why = ("while a queue reset is in progress (the trace has no "
                               "`queue_reset_done` for it yet)")
                    else:
                        why = (f"while the queue is not enabled ({reg} is 0: never enabled since "
                               "the last device reset, or reset since)")
                elif consumes_new:
                    kind = "queue_service_while_suspending"
                    rid = "lifecycle.suspend.device_drain_before_suspended"
                    focus = ["stop consuming more buffers"]
                    why = ("to consume new buffers while suspending (device status "
                           f"{_hex(status)}; §3.4.2: the device must stop consuming more buffers "
                           "and only drain already in-flight completions before presenting "
                           "SUSPENDED)")
                elif drains:
                    return True
                else:
                    return False
            elif status == STATUS_SUSPENDING and phase == "resuming":
                kind = "queue_service_while_resuming"
                rid = "lifecycle.suspend.device_quiescence_and_deferred_config_irq"
                focus = ["access any virtqueues", "must not send any notifications"]
                why = (f"while resuming from suspend (device status {_hex(status)}; "
                       "SUSPEND is still set until `resume_done`)")
            else:
                kind = "queue_service_while_suspended"
                rid = "lifecycle.suspend.device_quiescence_and_deferred_config_irq"
                focus = ["access any virtqueues", "must not send any notifications"]
                why = "while the device is suspended (SUSPEND set in device status)"
        elif not status & STATUS_DRIVER_OK:
            kind = "queue_service_before_driver_ok"
            rid = "lifecycle.status.device_operational_and_needs_reset"
            focus = ["before driver_ok"]
            why = (f"before DRIVER_OK (device status {_hex(status)}; §3.1.1: the device MUST "
                   "NOT consume buffers or send any used buffer notifications to the driver "
                   "before DRIVER_OK)")
        elif disabled:
            kind = "queue_service_while_disabled"
            rid = ("pci.common.queue_size_and_enable" if pci
                   else "mmio.queue.size_ready_and_post_enable_immutability")
            focus = ["queue_enable"] if pci else ["access virtqueue contents when queueready"]
            reg = "queue_enable" if pci else "QueueReady"
            if tq is not None and tq["resetting"]:
                why = ("while a queue reset is in progress (the trace has no "
                       "`queue_reset_done` for it yet)")
            else:
                why = (f"while the queue is not enabled ({reg} is 0: never enabled since the "
                       "last device reset, or reset since)")
        else:
            return True
        if active:
            self._add({
                "line": ev.line, "layer": "queue", "ring": ev.type, "queue": q,
                "severity": "error", "actor": "device", "outcome": None,
                "reason": kind, "rule_id": rid, "requirement": rid, "clauses": [],
                "device_status": status, "sentence_focus": focus,
                "message": f"queue {q}: device serviced the virtqueue {why}"})
        return False

    # -- queues ----------------------------------------------------------
    def _open_session(self, q: int, ev: Event) -> Optional[int]:
        qc = self.hdr.queues[q]
        feat = self.hdr.driver_features
        size, desc, drv, dev = qc.size, qc.desc, qc.driver, qc.device
        st: Optional[dict] = None
        if not qc.fully_specified() or feat is None:
            if not self.has_reg:
                raise TraceError(ev.line, f"queue {q}: no register events to derive the queue "
                                          "configuration; give header driver_features and "
                                          "queues[].size/desc/driver/device")
            st = self._eval_transport()
            if q >= len(st["queues"]):
                raise TraceError(ev.line, f"queue {q} does not exist in the transport model "
                                          "(check header queues[].max_size)")
            tq = st["queues"][q]
            size = size if size is not None else tq["size"]
            desc = desc if desc is not None else tq["desc"]
            drv = drv if drv is not None else tq["driver"]
            dev = dev if dev is not None else tq["device"]
            feat = feat if feat is not None else st["driver_features"]
        if self.has_reg and feat & ~self._offer()["model"]:
            # Header driver features with unoffered bits: when the transport replay
            # recovered from the device keeping FEATURES_OK (TRACE_FORMAT.md section 6.2),
            # the queue is audited with the features masked to the offer, like the model.
            st = st if st is not None else self._eval_transport()
            if st["recovery"]:
                feat &= self._offer()["model"]
        packed_feat = bool(feat & (1 << VIRTIO_F_RING_PACKED))
        if qc.layout == "split" and packed_feat:
            raise TraceError(ev.line, f"queue {q}: header layout \"split\" contradicts "
                                      "negotiated VIRTIO_F_RING_PACKED")
        layout = qc.layout or ("packed" if packed_feat else "split")
        self.layouts[q] = layout
        self.event_idx[q] = bool(feat & (1 << VIRTIO_F_EVENT_IDX))
        if layout != ev.type:
            raise TraceError(ev.line, f"queue {q} uses the {layout} layout but the record type "
                                      f"is \"{ev.type}\"")
        cmd = "SESSION_INIT_PACKED" if layout == "packed" else "SESSION_INIT"
        ram = ",".join(f"{_hex(b)}:{_hex(n)}" for b, n in self.hdr.ram)
        req = (f"{cmd} {size} {_hex(feat & (U64 - 1))} {_hex(desc)} {_hex(drv)} {_hex(dev)} "
               f"{ram} {self.hdr.policy_flags}")
        resp = self.oracle.ask(req)
        if resp.startswith("OK "):
            parts = resp.split()
            if len(parts) != 2 or not (parts[1].isascii() and parts[1].isdigit()):
                raise OracleError(f"unexpected {cmd} response: {resp[:160]}")
            return int(parts[1], 10)
        if not resp.startswith("ERR "):
            raise OracleError(f"unexpected {cmd} response: {resp[:160]}")
        reason = resp[4:]
        rid = INIT_ERR_REQ[layout].get(reason)
        self._add({
            "line": ev.line, "layer": "queue", "ring": layout, "queue": q,
            "severity": "warning", "actor": "driver", "outcome": None,
            "reason": reason, "rule_id": rid or f"queue.init.{reason}", "requirement": rid,
            "clauses": [], "message": (f"queue {q}: the oracle rejected the configured ring "
                                       f"layout ({reason}); service records for this queue are "
                                       "not audited until the next device reset"),
            "oracle": {"request": req, "response": resp},
        })
        return None

    def _evidence_ok(self, ev: Event, q: int) -> bool:
        """False (and one `recorder.incomplete_trace` warning) when a record reports used
        elements but the trace never showed the buffers they complete.

        The oracle keeps shadow copies, so a completion may rely on descriptors / avail
        entries logged in an earlier record of the same session; a queue whose records
        never carry them cannot be audited, and the oracle would otherwise blame the
        device (`unpopped_or_dup_used_id`, `used_len_or_irq_violation`). An explicit empty
        list (`"descs": []`, `"avail_ring": []`) counts as observed evidence so fabricated
        completions on an empty queue are caught by the oracle.
        """
        d = ev.data
        st = self.qevidence.setdefault(q, {"descs": False, "avail": False})
        if d["has_descs"]:
            st["descs"] = True
        if ev.type == "packed" or d["has_avail_ring"]:
            st["avail"] = True
        if not d["used"] or (st["descs"] and st["avail"]):
            return True
        missing = [k for k, ok in (("descs", st["descs"]), ("avail_ring", st["avail"])) if not ok]
        what = " and ".join(f"`{m}`" for m in missing)
        self._incomplete(f"queue {q}: used elements without {what} evidence (line {ev.line})")
        self._add({
            "line": ev.line, "layer": "queue", "ring": ev.type, "queue": q,
            "severity": "warning", "actor": "recorder", "outcome": None,
            "reason": "missing_descriptor_evidence", "rule_id": RECORDER_INCOMPLETE_RULE,
            "requirement": None, "clauses": [], "incomplete_evidence": True,
            "missing": missing,
            "message": (f"queue {q}: the record reports used elements but the trace has no "
                        f"{what} for this queue since its session started, so the oracle "
                        "cannot tell which buffers were made available; the queue is not "
                        "audited until the next reset (insufficient evidence, not a device "
                        "violation; see TRACE_FORMAT.md section 7)")})
        return False

    def on_queue(self, ev: Event) -> None:
        d = ev.data
        q = d["queue"]
        self.queue_steps += 1
        if d["has_irq"]:
            self.irq_evidence = True
        if not self._queue_gate(ev, q):
            return
        if q not in self.sessions:
            self.sessions[q] = self._open_session(q, ev)
        elif self.layouts.get(q) != ev.type:
            raise TraceError(ev.line, f"queue {q} uses the {self.layouts.get(q)} layout but the "
                                      f"record type is \"{ev.type}\"")
        sid = self.sessions[q]
        if d["irq"]:
            self.tsteps.append(TStep(token=f"SU:{q}", line=ev.line, origin="implicit",
                                     requirement=self._irq_requirement()))
        if d["needs_reset"] and not self.nr_emitted:
            self.nr_emitted = True
            self._gate_dirty = True
            self.tsteps.append(TStep(
                token="NR", line=ev.line, origin="implicit",
                requirement="lifecycle.status.device_operational_and_needs_reset"))
        if sid is None:
            return
        if not self._evidence_ok(ev, q):
            # Stop auditing this queue until it is reset (no cascade of findings).
            self.oracle.ask(f"SESSION_FREE {sid}")
            self.sessions[q] = None
            return
        dirty = _dash([f"{_hex(b)}:{n}" for b, n in d["dirty"]])
        flags = f"{int(d['irq'])} {int(d['needs_reset'])}"
        if ev.type == "split":
            descs = _dash([f"{i}:{_hex(a)}:{ln}:{_hex(fl)}:{nx}" for i, a, ln, fl, nx in d["descs"]])
            ring = _dash([f"{s}:{h}" for s, h in d["avail_ring"]])
            used = _dash([f"{u}:{ln}" for u, ln, _ in d["used"]])
            req = (f"SESSION_STEP {sid} {int(d['driver_violated'])} {d['avail_flags']} "
                   f"{d['avail_idx']} {d['used_event']} {descs} {ring} {used} {dirty} {flags}")
        else:
            descs = _dash([f"{s}:{_hex(a)}:{ln}:{i}:{_hex(fl)}" for s, a, ln, i, fl in d["descs"]])
            used = _dash([f"{u}:{ln}" + (f":{sl}" if sl else "") for u, ln, sl in d["used"]])
            kick = "" if d["kick"] is None else f" {d['kick'][0]}:{int(d['kick'][1])}"
            req = (f"SESSION_STEP_PACKED {sid} {int(d['driver_violated'])} "
                   f"{d['event_off_wrap']} {d['event_flags']}{kick} {descs} {used} {dirty} {flags}")
        resp = self.oracle.ask(req)
        v = parse_verdict(resp)
        if v["outcome"] == 4:
            raise OracleError(f"line {ev.line}: oracle protocol error ({v['reason']}) for "
                              f"request: {req}")
        unobserved = bool(d["used"]) and not d["has_dirty"]
        if unobserved and not self.confinement_unobserved:
            self.confinement_unobserved = True
            self._incomplete(f"queue {q}: service records without `dirty` (first at line "
                             f"{ev.line}); write confinement is not observed")
        self._add(self._queue_record(ev, q, v, req, resp, confinement_unobserved=unobserved))
        if self.note_should_not:
            note = self._should_not_note(ev, q, v)
            if note is not None:
                self._add(note)

    def _queue_record(self, ev: Event, q: int, v: dict, req: str, resp: str,
                      confinement_unobserved: bool = False) -> dict:
        clauses = [c for c in v["clauses"] if c != CLAUSE_EMPTY]
        reason = v["reason"]
        outcome = v["outcome"]
        c0, c1, c2, c3 = v["clauses"]
        severity, actor = None, "device"
        if outcome == 1:
            severity, actor = "note", "driver"
        elif outcome == 2:
            if reason in DEVICE_SIDE_SPEC_REASONS:
                severity, actor = "error", "device"
            else:
                severity, actor = "warning", "driver"
        elif outcome == 3:
            severity = "error"
        event_idx = self.event_idx.get(q, False)
        order = [c0, c1, c2, c3]
        zero_len = v["fault"] == FAULT_POLICY_ZERO_LEN
        spurious_no_completion = reason == NOTIFY_SPURIOUS_IRQ_REASON
        if zero_len and c0 == zero_len_standin_clause(ev.type):
            # `policyZeroLenDescriptor`: the oracle puts the ring's write-order clause
            # (writable-after-readable) in slot 0 as a stand-in. That rule is unrelated to
            # zero-length descriptors, which no OASIS sentence forbids; the rejection comes
            # from the trace policy (`allow_zero_len_desc` false). Never cite the stand-in.
            clauses = [c for c in clauses if c != c0]
            order = [c1, c2, c3]
        if reason == "dirty_outside_writable":
            order = [c1] + order
        elif reason == NOTIFY_MUST_IRQ_REASON:
            # Slot 3 holds the generic consumer-contract clause 63 (cited by its
            # §2.7.8.2 catalog section); the broken rule is the ring's used-buffer
            # notification requirement (§2.7.7.2 / §2.8.10).
            order = [notify_clause(ev.type, event_idx)] + order
        order = [c for c in order if c != CLAUSE_EMPTY]
        if actor == "device":
            # Never cite a driver-actor requirement against the device.
            dev_order = [c for c in order
                         if ledger_actor(self.catalog.get(c)) != "driver"]
            order = dev_order or order
        primary = order[0] if order else None
        rule_name = self.catalog.get(primary) if primary is not None else None
        fault_token = reason if outcome == 2 else ""
        tmpl = QUEUE_MESSAGES.get(reason)
        if tmpl is None:
            if outcome == 2:
                tmpl = ("queue {q}: driver fault '{reason}' was not answered with "
                        "DEVICE_NEEDS_RESET (spec violation in the observed exchange)")
            else:
                tmpl = "queue {q}: {reason}"
        message = tmpl.format(q=q, uid=v["used_id"], ulen=v["used_len"], cap=v["writable_cap"],
                              reason=reason, fault_token=fault_token or reason)
        if zero_len or spurious_no_completion:
            primary, rule_name = None, None
        if zero_len:
            verb = ("and the device latched DEVICE_NEEDS_RESET" if outcome in (0, 1)
                    else "and the device did not answer it with DEVICE_NEEDS_RESET")
            message = (f"queue {q}: driver made a zero-length descriptor available, which the "
                       "trace policy rejects (header policy `allow_zero_len_desc` is false), "
                       f"{verb}. OASIS VIRTIO 1.4 states no rule against zero-length "
                       "descriptors; set `allow_zero_len_desc` to accept them")
        rec = {
            "line": ev.line, "layer": "queue", "ring": ev.type, "queue": q,
            "severity": severity, "actor": actor,
            "outcome": outcome, "outcome_name": OUTCOME_NAMES.get(outcome, str(outcome)),
            "clauses": clauses,
            "clause_names": [self.catalog.get(c, str(c)) for c in clauses],
            "rule_id": (POLICY_ZERO_LEN_RULE if zero_len else
                        SPURIOUS_NO_COMPLETION_RULE if spurious_no_completion else
                        rule_name or (f"clause.{primary}" if primary is not None else "queue")),
            "primary_clause": primary,
            "section": self.oracle.clause_section(primary) if primary is not None else None,
            "requirement": rule_name if primary is not None and primary < 50 else None,
            "fault": v["fault"], "err": v["err"], "reason": reason,
            "obligation": OBLIGATION_NAMES.get(v["obligation"], str(v["obligation"])),
            "needs_reset": v["needs_reset"],
            "event_idx": event_idx,
            "used_id": v["used_id"], "used_len": v["used_len"],
            "writable_cap": v["writable_cap"],
            "message": message,
            "oracle": {"request": req, "response": resp},
        }
        if zero_len:
            rec["policy"] = "allow_zero_len_desc"
        if confinement_unobserved:
            rec["confinement_unobserved"] = True
        if severity is None:
            self.ex_clauses.update(c for c in clauses if not (
                confinement_unobserved and c in self.confinement_clauses))
        elif reason == NOTIFY_MUST_IRQ_REASON:
            rec["sentence_focus"] = ["must send a notification", "consult the relevant structure"]
        return rec

    def _should_not_note(self, ev: Event, q: int, v: dict) -> Optional[dict]:
        """`--note-should-not`: a notification sent while the driver suppressed it.

        The oracle obligation is then `may` (Split: OASIS `SHOULD NOT` notify;
        Packed: §2.8.10 describes suppression without an explicit `SHOULD NOT`;
        driver tolerance of spurious notifications is mandatory), so the step is
        conformant. The note only makes such notifications visible; it never
        changes the verdict.
        """
        d = ev.data
        if not (d["irq"] and v["obligation"] == 0 and v["outcome"] == 0
                and not v["needs_reset"] and d["used"]):
            return None
        event_idx = self.event_idx.get(q, False)
        if ev.type == "split":
            if event_idx:
                state = (f"VIRTIO_F_EVENT_IDX negotiated and used_event={d['used_event']} was "
                         "not crossed by this step")
            elif d["avail_flags"] & 1:
                state = "avail flags has VIRTQ_AVAIL_F_NO_INTERRUPT set"
            else:
                return None
        elif d["event_flags"] == 1:
            state = "driver event suppression flags = RING_EVENT_FLAGS_DISABLE"
        elif d["event_flags"] == 2 and event_idx:
            state = (f"driver event suppression flags = RING_EVENT_FLAGS_DESC and the "
                     f"descriptor event (off_wrap={_hex(d['event_off_wrap'])}) was not crossed")
        else:
            return None
        clause = notify_clause(ev.type, event_idx)
        rid = notify_should_not_requirement(ev.type, event_idx)
        if ev.type == "packed":
            focus = ["consult the relevant structure"]
            message = (f"queue {q}: device sent a used-buffer notification although {state}; "
                       "the oracle obligation is `may`, so the step conforms; OASIS §2.8.10 "
                       "describes suppression without an explicit SHOULD NOT (--note-should-not)")
        else:
            focus = ["should not send a notification", "should not"]
            message = (f"queue {q}: device sent a used-buffer notification although {state}; "
                       "the oracle obligation is `may`, so the step conforms, but OASIS says "
                       "the device SHOULD NOT notify here (--note-should-not)")
        return {
            "line": ev.line, "layer": "queue", "ring": ev.type, "queue": q,
            "severity": "note", "actor": "device", "outcome": None,
            "reason": "notification_under_suppression", "clauses": [],
            "rule_id": rid, "primary_clause": clause,
            "section": self.oracle.clause_section(clause), "requirement": rid,
            "obligation": "may", "event_idx": event_idx, "suppression": state,
            "sentence_focus": focus,
            "message": message,
        }

    def _add(self, rec: dict) -> None:
        req = rec.get("requirement")
        if rec.get("actor") == "device" and ledger_actor(req) == "driver":
            # Safety net: a device finding must not cite a driver-actor requirement.
            rec["requirement"] = None
            if rec.get("rule_id") == req:
                rec["rule_id"] = f"{rec['layer']}.{rec.get('reason') or 'finding'}"
        self.verdicts.append(rec)

    # -- driver ----------------------------------------------------------
    def feed(self, ev: Event) -> None:
        if ev.type == "note":
            self.on_note(ev)
            return
        self.records += 1
        if ev.type == "reg":
            self.on_reg(ev)
        elif ev.type == "dev":
            self.on_dev(ev)
        else:
            self.on_queue(ev)

    def finish(self) -> None:
        if not self.has_reg:
            return
        st = self._eval_transport()
        tkind = self.hdr.transport
        err_map = PCI_ERR_REQ if tkind == "pci" else MMIO_ERR_REQ
        self._offer_finding()
        offer = self._offer()
        amb_offered = offer["invalid"] & amb21_mask(tkind)
        recovery = {p["fok"]: p for p in st["recovery"]}
        recovery_reads = {p["read"]: p for p in st["recovery"]}
        cur_status = 0
        driver_ok_reached = False
        status_w = self._status_width()
        gen = GenerationTracker(tkind)
        for idx, (step, tag) in enumerate(zip(self.tsteps, st["outs"])):
            base = {"line": step.line, "layer": "transport", "transport": tkind,
                    "step": step.token, "step_index": idx, "tag": tag,
                    "register": step.reg_name}
            stale = gen.step(step, tag, cur_status, self._is_reset(step))
            if stale is not None:
                value, data_line = stale
                focus = ("present a changed config_generation" if tkind == "pci" else
                         "change value returned in configgeneration")
                self._add({**base, "severity": "error", "actor": "device", "outcome": None,
                           "reason": "config_generation_not_changed", "observed": value,
                           "rule_id": GEN_REQ, "requirement": GEN_REQ, "sentence_focus": [focus],
                           "message": (f"{step.reg_name} still reads {_hex(value)} after the "
                                       f"driver read changed configuration data on line {data_line}")})
            if tag.startswith("E:"):
                etag = tag[2:].split(":")[0]
                driver = step.origin == "reg"
                # Device-originated steps cite their own device-side requirement; the
                # rejection-tag table describes driver access rules.
                if driver and etag == "CFG_DISALLOWED" and (cur_status & STATUS_SUSPEND):
                    req = "lifecycle.suspend.driver_quiescence"
                else:
                    req = (err_map.get(etag) or step.requirement) if driver else step.requirement
                who = "driver access" if driver else "device event"
                self._add({**base,
                           "severity": "warning" if driver else "error",
                           "actor": "driver" if driver else "device",
                           "outcome": None, "reason": f"transport_rejected_{etag.lower()}",
                           "rule_id": req or f"transport.{etag.lower()}",
                           "requirement": req,
                           "message": (f"{who} `{step.token}` rejected by the {tkind.upper()} "
                                       f"transport model ({etag})")})
            elif tag == "FOK_REJ" and not offer["model_valid"]:
                # The device offer itself is invalid (already reported as a device
                # error); the model rejects any FEATURES_OK against it.
                req = "lifecycle.features.device_offered_and_features_ok"
                self._add({**base, "severity": "note", "actor": "device", "outcome": None,
                           "reason": "features_ok_rejected_invalid_offer", "rule_id": req,
                           "requirement": req,
                           "message": ("FEATURES_OK cannot be accepted because the device "
                                       "feature offer is invalid; later queue configuration "
                                       "is replayed without FEATURES_OK")})
            elif tag == "FOK_REJ":
                req = "lifecycle.features.driver_subset_and_deps"
                accepted, _writes = self._driver_feature_writes(idx, st["outs"])
                unoffered_mask = accepted & ~offer["model"]
                unoffered = _bit_list(unoffered_mask)
                rec = {**base, "severity": "warning", "actor": "driver", "outcome": None,
                       "reason": "features_ok_rejected", "rule_id": req,
                       "requirement": req,
                       "message": ("driver set FEATURES_OK with a feature set the model "
                                   "rejects; the device must not keep FEATURES_OK set")}
                if unoffered:
                    # Bits the device never offered vs. bits it offered although they are
                    # invalid for the transport (masked out of the model offer).
                    never = _bit_list(unoffered_mask & ~offer["offered"])
                    invalid_offered = unoffered_mask & offer["offered"]
                    amb = invalid_offered & amb21_mask(tkind)
                    rec["unoffered_bits"] = unoffered
                    parts = []
                    if never:
                        parts.append(f"feature bit(s) {', '.join(map(str, never))} that the "
                                     "device did not offer")
                        rec["sentence_focus"] = ["did not offer"]
                    if invalid_offered:
                        parts.append(f"feature bit(s) {', '.join(map(str, _bit_list(invalid_offered)))} "
                                     "that the device offered although OASIS VIRTIO 1.4 does not "
                                     f"define them for the {tkind.upper()} transport")
                        rec.setdefault(
                            "sentence_focus",
                            ["marked as reserved", "not supported for the specific transport"],
                        )
                        rec["invalid_offered_bits"] = _bit_list(invalid_offered)
                    rec["message"] = (f"driver accepted {' and '.join(parts)}, and set "
                                      "FEATURES_OK; the device must not keep FEATURES_OK set")
                    if amb and amb == unoffered_mask:
                        # Only AMB-21 bits the device itself offered: the driver followed
                        # the device's §2.2 reading; not a violation by default.
                        rec["ambiguity_ids"] = [AMB21_ID]
                        rec["reason"] = "features_ok_rejected_ambiguous"
                        if not self.strict_amb21:
                            rec["severity"] = "note"
                        rec["message"] = (f"driver accepted feature bit(s) "
                                          f"{', '.join(map(str, _bit_list(amb)))} that the device "
                                          "offered; §2.2 allocates them to the device type, "
                                          "while the modern feature model excludes them "
                                          f"(ambiguity {AMB21_ID})")
                    if idx in recovery:
                        rec["message"] += ("; the device kept it, so the rest of the trace is "
                                           "audited against the accepted features masked to "
                                           f"the offer ({_hex(recovery[idx]['masked'])})")
                        rec["model_driver_features"] = _hex(recovery[idx]["masked"])
                self._add(rec)
            elif tag.startswith("R:") and step.compare and step.observed is not None:
                raw_val = tag[2:]
                if not (raw_val and len(raw_val) <= _INT_MAX_CHARS
                        and raw_val.isascii() and raw_val.isdigit()):
                    raise OracleError(f"malformed transport read tag {tag[:80]!r}")
                expected = int(raw_val, 10)
                req = read_value_requirement(tkind, step.reg_name, expected, step.observed)
                if (expected != step.observed and offer["invalid"] and offer["model_valid"]
                        and step.reg_name in ("device_feature", "DeviceFeatures")
                        and step.observed == expected | self._invalid_word(step.feat_sel)):
                    # The device presents exactly its declared offer; the invalid bits in
                    # it are already reported by the device-offer finding.
                    expected = step.observed
                if (expected != step.observed and tkind == "pci"
                        and step.reg_name == "driver_feature"
                        and step.drv_feat_sel < 4 and amb_offered and st["recovery"]):
                    # Recovery masked offered AMB-21 bits out of driver_feature writes in
                    # the model; tolerate readback matching the unmasked driver write.
                    accepted_unmasked, _ = self._driver_feature_writes(idx, st["outs"])
                    amb_word = (
                        (accepted_unmasked & amb_offered) >> (32 * step.drv_feat_sel)
                    ) & (U32 - 1)
                    if amb_word and not (expected & amb_word) and step.observed == (expected | amb_word):
                        expected = step.observed
                rp = recovery_reads.get(idx)
                if rp is not None and expected != step.observed and not rp["never_offered"]:
                    # The driver accepted only bits the device itself offered, but the offer
                    # bits are invalid (already reported by the device-offer finding); the
                    # device keeping FEATURES_OK is consistent with its own offer.
                    expected = step.observed
                if expected != step.observed and (
                        step.reg_name in MSIX_VECTOR_REGS
                        and step.observed == VIRTIO_MSI_NO_VECTOR):
                    # §4.1.5.1.2: mapping an event to a vector "could fail"; the device then
                    # MUST report NO_VECTOR on read. Legal, so a note (never an error).
                    self._add({**base, "severity": "note", "actor": "device", "outcome": None,
                               "reason": "msix_vector_mapping_failed",
                               "rule_id": "pci.msix.vector_mapping_and_delivery",
                               "requirement": "pci.msix.vector_mapping_and_delivery",
                               "expected": expected, "observed": step.observed,
                               "sentence_focus": ["report mapping failures",
                                                  "should not cause mapping"],
                               "message": (f"device returned NO_VECTOR (0xffff) for "
                                           f"{step.reg_name} where the model maps vector "
                                           f"{_hex(expected)}: the device could not map the "
                                           "vector, which OASIS VIRTIO 1.4 allows (§4.1.5.1.2: "
                                           "devices MUST report mapping failures by returning "
                                           "NO_VECTOR, and SHOULD NOT fail a mapping unless it "
                                           "is impossible to satisfy)")})
                    continue
                if expected != step.observed and (
                        step.reg_name in ("InterruptStatus", "isr_status")
                        and not self.irq_evidence
                        and driver_ok_reached
                        and step.observed == (expected | 1)):
                    # The trace records no used-buffer notification at all (`dev used_irq`
                    # or explicit `irq` field on queue records), so the model never raised
                    # the used-buffer bit.
                    self._incomplete("no used-buffer notification events (`dev used_irq` or "
                                     "`irq` field on queue records) in the trace; interrupt "
                                     "status reads are not checked")
                    self._add({**base, "severity": "warning", "actor": "recorder",
                               "outcome": None, "reason": "missing_irq_evidence",
                               "rule_id": RECORDER_INCOMPLETE_RULE, "requirement": None,
                               "incomplete_evidence": True,
                               "expected": expected, "observed": step.observed,
                               "message": (f"device returned {_hex(step.observed)} for "
                                           f"{step.reg_name} with the used-buffer bit set, but "
                                           "the trace records no used-buffer notification "
                                           "(`dev used_irq` or `irq` on queue records); record "
                                           "them to audit interrupt status (insufficient "
                                           "evidence, not a device violation)")})
                    continue
                if expected != step.observed:
                    msg = (f"device returned {_hex(step.observed)} for "
                           f"{step.reg_name} read (`{step.token}`), the "
                           f"{tkind.upper()} transport model expects "
                           f"{_hex(expected)}")
                    if rp is not None:
                        bits = ", ".join(map(str, _bit_list(rp["never_offered"])))
                        msg += (f": the device kept FEATURES_OK although the driver accepted "
                                f"feature bit(s) {bits} it never offered; later steps are "
                                "audited against the accepted features masked to the offer "
                                f"({_hex(rp['masked'])})")
                    self._add({**base, "severity": "error", "actor": "device", "outcome": None,
                               "reason": "read_value_mismatch",
                               "rule_id": req or (f"{'pci.common' if tkind == 'pci' else 'mmio.regs'}"
                                                  f".read_value.{step.reg_name}"),
                               "requirement": req,
                               "expected": expected, "observed": step.observed,
                               "sentence_focus": (READ_VALUE_FOCUS.get(step.reg_name or "", [])
                                                  if rp is None else
                                                  ["fail to set the features_ok"]),
                               "message": msg})
                elif req:
                    self.ex_reqs.add(req)
            elif step.requirement and tag == "OK" and step.origin == "reg":
                self.ex_reqs.add(step.requirement)

            if tag == "OK" or idx in recovery:
                if self._is_reset(step):
                    cur_status = 0
                    driver_ok_reached = False
                elif (step.origin == "reg" and step.reg_name in self._STATUS_REGS
                      and step.written is not None and step.width == status_w):
                    cur_status = step.written
                    if cur_status & STATUS_DRIVER_OK:
                        driver_ok_reached = True
                elif step.token == "NR":
                    cur_status |= STATUS_NEEDS_RESET
                elif step.token == "CS:1":
                    cur_status = STATUS_SUSPENDED
                elif step.token in ("CS:0", "CR:0"):
                    cur_status |= STATUS_NEEDS_RESET
                elif step.token == "CR:1":
                    cur_status = STATUS_INIT_DRIVER_OK
                    driver_ok_reached = True
        if gen.exercised:
            self.ex_reqs.add(GEN_REQ)

    def _invalid_word(self, sel: int) -> int:
        """32-bit word `sel` of the invalid offered feature bits (0 past bit 127)."""
        if sel >= 4:
            return 0
        return (self._offer()["invalid"] >> (32 * sel)) & (U32 - 1)

    def result(self, trace_path: str) -> dict:
        self.verdicts.sort(key=lambda r: (r["line"], 0 if r["layer"] == "transport" else 1))
        findings = [r for r in self.verdicts if r.get("severity")]
        counts = {"error": 0, "warning": 0, "note": 0}
        for f in findings:
            counts[f["severity"]] += 1
        violated = counts["error"] + counts["warning"] > 0
        layers = []
        if self.queue_steps:
            layers.append("queue")
        if self.has_reg:
            layers.append("transport")
        return {
            "format": RESULT_FORMAT,
            "tool": {"name": TOOL_NAME, "version": TOOL_VERSION},
            "trace": trace_path,
            "trace_format": TRACE_FORMAT,
            "transport": self.hdr.transport,
            "producer": self.hdr.producer,
            "subject_actor": "device",
            "layers": layers,
            "steps": self.records,
            "verdict": "violations" if violated else "conformant",
            "summary": {
                "records": self.records,
                "transport_steps": len(self.tsteps) if self.has_reg else 0,
                "queue_steps": self.queue_steps,
                "oracle_requests": self.oracle.requests,
                "findings": counts,
            },
            "exercised": {"clauses": sorted(self.ex_clauses),
                          "clause_names": [self.catalog.get(c, str(c))
                                           for c in sorted(self.ex_clauses)],
                          "requirements": sorted(self.ex_reqs)},
            # Evidence quality (TRACE_FORMAT.md section 7): `incomplete_evidence` when the
            # recorder reported degradation or records lacked the evidence a check needs;
            # `confinement_unobserved` when service records with used elements had no
            # `dirty` (write-confinement clauses are then never counted as exercised).
            "incomplete_evidence": bool(self.incomplete_notes),
            "incomplete_notes": list(self.incomplete_notes),
            "confinement_unobserved": self.confinement_unobserved,
            "trace_notes": list(self.trace_notes),
            "verdicts": self.verdicts,
            "findings": findings,
        }


# ---------------------------------------------------------------------------
# Explain integration
# ---------------------------------------------------------------------------

def load_explainer() -> Optional[Callable[[dict], dict]]:
    """Return `lv_explain.explain` if the explain library is present, else None."""
    if not (EXPLAIN_DIR / "lv_explain.py").is_file():
        return None
    if str(EXPLAIN_DIR) not in sys.path:
        sys.path.insert(0, str(EXPLAIN_DIR))
    try:
        import lv_explain  # type: ignore[import-not-found]
    except Exception:  # noqa: BLE001 - optional component, degrade gracefully
        return None
    fn = getattr(lv_explain, "explain", None)
    return fn if callable(fn) else None


def attach_explanations(result: dict) -> Optional[str]:
    """Attach `explanation` to each finding; returns a warning string on degradation."""
    explain = load_explainer()
    if explain is None:
        return "explain library (conformance/auditor/explain/lv_explain.py) unavailable; --explain skipped"
    failures = 0
    for rec in result["findings"]:
        try:
            rec["explanation"] = explain(rec)
        except Exception as exc:  # noqa: BLE001
            failures += 1
            rec["explanation"] = {"error": f"{type(exc).__name__}: {exc}"}
    return f"explain failed for {failures} finding(s)" if failures else None


# ---------------------------------------------------------------------------
# Output formats
# ---------------------------------------------------------------------------

def _cite(rec: dict) -> str:
    rid = rec.get("rule_id") or "?"
    sec = rec.get("section")
    return f"{rid} §{sec}" if sec else rid


def _is_listing(s: dict) -> bool:
    """OASIS unit that is a C listing or a table rather than a prose sentence."""
    return s.get("unit_kind") in ("code", "table")


def resolve_viewer_base(cli_value: Optional[str]) -> str:
    """`--viewer-base`, then `$LV_VIEWER_BASE`; '' when neither is set.

    Accepts only `https://...`, `http://...`, or a scheme-less relative path (no `:`
    before `/`, `?`, or `#`, and not protocol-relative `//`), with no whitespace,
    control characters, or `)`. Raises `ValueError` otherwise.
    """
    base = cli_value if cli_value is not None else os.environ.get(VIEWER_BASE_ENV, "")
    raw = base or ""
    if any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in raw):
        raise ValueError(f"invalid --viewer-base / {VIEWER_BASE_ENV} URL: {raw!r}")
    raw = raw.strip()
    if not raw:
        return ""
    if any(ch.isspace() or ch == ")" for ch in raw):
        raise ValueError(f"invalid --viewer-base / {VIEWER_BASE_ENV} URL: {raw!r}")
    url = raw.split("#", 1)[0]
    if not url:
        raise ValueError(f"invalid --viewer-base / {VIEWER_BASE_ENV} URL: {raw!r}")
    low = url.lower()
    if low.startswith(("https://", "http://")):
        if not urllib.parse.urlsplit(url).netloc:
            raise ValueError(f"invalid --viewer-base / {VIEWER_BASE_ENV} URL: {raw!r}")
        return url
    if url.startswith("//") or ":" in re.split(r"[/?#]", url, maxsplit=1)[0]:
        raise ValueError(f"invalid --viewer-base / {VIEWER_BASE_ENV} URL: {raw!r}")
    return url


def viewer_anchor(rec: dict) -> Optional[str]:
    """Spec-Book Viewer anchor (`#req-...`) of a finding, if it cites a requirement.

    Uses the explanation's anchor when `--explain` attached one, else the viewer's
    requirement anchor scheme (`tools/viewer/build_site.py`).
    """
    exp = rec.get("explanation")
    if isinstance(exp, dict):
        prim = exp.get("primary") or {}
        if isinstance(prim, dict) and prim.get("viewer_anchor"):
            return str(prim["viewer_anchor"])
    req = rec.get("requirement")
    if isinstance(req, str) and req:
        return "#req-" + re.sub(r"[^a-zA-Z0-9_-]", "-", req)
    return None


def _focused_sentences(f: dict) -> tuple[list[dict], Optional[str]]:
    """The (at most two) OASIS sentences printed under a finding, and the section."""
    exp = f.get("explanation")
    if not isinstance(exp, dict) or exp.get("error"):
        return [], None
    prim = exp.get("primary") or {}
    sec = prim.get("oasis_section")
    sents = [s for s in prim.get("sentences") or [] if isinstance(s, dict) and s.get("text")]
    # Prefer RFC 2119 prose, then other prose; C listings and tables (`unit_kind`
    # code / table) are only printed when the citation has nothing else.
    prose = [s for s in sents if not _is_listing(s)]
    normative = [s for s in prose if s.get("rfc2119")] or prose or sents
    # `sentence_focus`: lowercase phrases naming the sentences that state the
    # violated obligation; those are printed first.
    focus = [str(k).lower() for k in f.get("sentence_focus") or []]
    hits = [s for s in (prose or sents)
            if any(k in str(s.get("text") or "").lower() for k in focus)]
    return (hits + [s for s in normative if s not in hits])[:2], sec


def _obligation_tag(f: dict, text: str) -> str:
    """` (oracle: MUST_NOT)` when the oracle obligation is stronger than the quote says."""
    ob = f.get("obligation")
    if ob == "must_not" and "MUST NOT" not in text:
        return " (oracle: MUST_NOT)"
    if ob == "must" and "MUST" not in text:
        return " (oracle: MUST)"
    return ""


def format_text(result: dict, viewer_base: str = "") -> str:
    out = []
    # Identical citation blocks are printed once; repeats point back to the first.
    first_cite: dict[tuple, int] = {}
    for f in result["findings"]:
        out.append(f"{result['trace']}:{f['line']}: {f['severity']}: [{_cite(f)}] "
                   f"({f['actor']}) {f['message']}")
        if f.get("ambiguity_ids"):
            out.append(f"    ambiguity: {', '.join(map(str, f['ambiguity_ids']))} "
                       "(the specification is ambiguous here; see the requirement ledger)")
        sents, sec = _focused_sentences(f)
        anchor = viewer_anchor(f)
        exp = f.get("explanation")
        if not (viewer_base or (isinstance(exp, dict) and not exp.get("error"))):
            anchor = None
        if not sents and not anchor:
            continue
        key = (f.get("rule_id"), f.get("obligation"),
               tuple(str(s.get("text")) for s in sents))
        if key in first_cite:
            out.append(f"    (same OASIS citation as line {first_cite[key]} above)")
            continue
        first_cite[key] = f["line"]
        for i, s in enumerate(sents):
            txt = str(s.get("text"))
            tag = _obligation_tag(f, " ".join(str(x.get("text")) for x in sents)) if i == 0 else ""
            out.append(f"    OASIS {s.get('section') or sec or ''}: \"{txt}\"{tag}")
        if anchor:
            out.append(f"    viewer: {viewer_base}{anchor}" if viewer_base
                       else f"    viewer: {anchor}")
    s = result["summary"]
    c = s["findings"]
    out.append(f"{TOOL_NAME}: {result['verdict'].upper()} - {s['records']} record(s), "
               f"{s['transport_steps']} transport step(s), {s['queue_steps']} queue step(s); "
               f"{c['error']} error(s), {c['warning']} warning(s), {c['note']} note(s)")
    notes = result.get("incomplete_notes") or []
    if result.get("incomplete_evidence"):
        out.append(f"{TOOL_NAME}: INCOMPLETE EVIDENCE - the trace lacks evidence some checks "
                   "need (TRACE_FORMAT.md section 7):")
        out.extend(f"    - {n}" for n in notes[:8])
        if len(notes) > 8:
            out.append(f"    - ... {len(notes) - 8} more")
    return "\n".join(out) + "\n"


def _artifact_uri(trace_path: str) -> str:
    p = Path(trace_path)
    if p.is_absolute():
        return p.as_uri()
    return urllib.parse.quote(p.as_posix(), safe="/:@")


def _sarif_short_description(rid: str, layer: str) -> str:
    if rid == RECORDER_INCOMPLETE_RULE:
        return "Trace recorder evidence gap (insufficient evidence, not an OASIS rule)"
    if rid.startswith("queue.policy."):
        return f"Trace audit policy {rid} (not an OASIS VIRTIO 1.4 rule)"
    if rid.startswith("queue.contract."):
        return f"Oracle queue contract {rid} (not an OASIS VIRTIO 1.4 rule)"
    if ".read_value." in rid:
        return f"Transport model register readback check {rid} (no standalone OASIS requirement)"
    return f"OASIS VIRTIO 1.4 {layer} rule {rid}"


def format_sarif(result: dict, viewer_base: str = "") -> dict:
    rules: list[dict] = []
    rule_index: dict[str, int] = {}
    results = []
    trace_uri = _artifact_uri(result["trace"])
    for f in result["findings"]:
        rid = f.get("rule_id") or "lv-audit"
        if rid not in rule_index:
            rule_index[rid] = len(rules)
            rule: dict[str, Any] = {
                "id": rid,
                "name": rid,
                "shortDescription": {"text": _sarif_short_description(rid, f["layer"])},
                "properties": {"layer": f["layer"]},
            }
            anchor = viewer_anchor(f)
            if viewer_base and anchor:
                rule["helpUri"] = viewer_base + anchor
            if f.get("section"):
                rule["properties"]["oasisSection"] = f["section"]
            exp = f.get("explanation")
            if isinstance(exp, dict):
                prim = exp.get("primary") or {}
                sents = [s.get("text") for s in prim.get("sentences") or []
                         if isinstance(s, dict) and s.get("text") and not _is_listing(s)]
                if sents:
                    rule["fullDescription"] = {"text": " ".join(sents[:3])}
                if prim.get("oasis_section") and "oasisSection" not in rule["properties"]:
                    rule["properties"]["oasisSection"] = prim["oasis_section"]
            rules.append(rule)
        props = {k: f[k] for k in ("layer", "actor", "reason", "queue", "ring", "clauses",
                                   "fault", "err", "tag", "step", "expected", "observed",
                                   "requirement", "outcome_name", "obligation",
                                   "ambiguity_ids", "incomplete_evidence")
                 if f.get(k) is not None}
        results.append({
            "ruleId": rid,
            "ruleIndex": rule_index[rid],
            "level": f["severity"],
            "message": {"text": f["message"]},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": trace_uri},
                    "region": {"startLine": max(1, int(f["line"]))},
                }
            }],
            "properties": props,
        })
    return {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {"driver": {"name": TOOL_NAME, "version": TOOL_VERSION,
                                "informationUri": "https://github.com/google/lean-virtio",
                                "rules": rules}},
            "artifacts": [{"location": {"uri": trace_uri}}],
            "results": results,
            "invocations": [{"executionSuccessful": True}],
            "properties": {"verdict": result["verdict"], "summary": result["summary"],
                           "incomplete_evidence": result.get("incomplete_evidence", False),
                           "incomplete_notes": result.get("incomplete_notes", []),
                           "confinement_unobserved": result.get("confinement_unobserved",
                                                                False)},
        }],
    }


def error_result(trace: str, msg: str, line: Optional[int] = None) -> dict:
    return {"format": RESULT_FORMAT, "tool": {"name": TOOL_NAME, "version": TOOL_VERSION},
            "trace": trace, "verdict": "error", "error": msg, "error_line": line,
            "verdicts": [], "findings": []}


def emit(text: str, out: Optional[str]) -> None:
    if out:
        Path(out).write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def run_audit(trace: Path, oracle_path: Path, note_should_not: bool = False,
              strict_amb21: bool = False) -> dict:
    """Audit one trace file and return the `lv-audit-v1` result dict.

    `note_should_not` adds `note` findings for notifications sent under an active
    suppression state (oracle obligation `may`); notes never change the verdict.
    `strict_amb21` reports AMB-21 feature bits (41/42) as errors instead of notes.
    Raises TraceError (malformed input) or OracleError (oracle failure).
    """
    oracle: Optional[Oracle] = None
    try:
        auditor: Optional[Auditor] = None
        for hdr, ev in iter_events(trace):
            if ev is None:
                oracle = Oracle(oracle_path)
                auditor = Auditor(oracle, hdr, str(trace), note_should_not=note_should_not,
                                  strict_amb21=strict_amb21)
                continue
            assert auditor is not None
            auditor.feed(ev)
        assert auditor is not None
        auditor.finish()
        return auditor.result(str(trace))
    finally:
        if oracle is not None:
            oracle.close()


def cmd_audit(args: argparse.Namespace) -> int:
    trace = Path(args.trace)
    viewer_base = ""
    try:
        viewer_base = resolve_viewer_base(args.viewer_base)
        result = run_audit(trace, resolve_oracle(args.oracle),
                           note_should_not=args.note_should_not,
                           strict_amb21=args.strict_amb21)
    except TraceError as exc:
        msg = f"malformed trace: {exc}"
        code = EXIT_ERROR
        result = error_result(str(trace), msg, exc.line or None)
    except OracleError as exc:
        msg = f"oracle error: {exc}"
        code = EXIT_ERROR
        result = error_result(str(trace), msg)
    except (RecursionError, MemoryError, ValueError) as exc:
        # Defensive: no malformed input may surface as a traceback (exit 1 = violations).
        msg = f"cannot audit trace: {type(exc).__name__}: {exc}"
        code = EXIT_ERROR
        result = error_result(str(trace), msg)
    else:
        msg = None
        code = EXIT_VIOLATIONS if result["verdict"] == "violations" else EXIT_OK
        if args.explain:
            warn = attach_explanations(result)
            if warn:
                print(f"{TOOL_NAME}: warning: {warn}", file=sys.stderr)
        if result.get("incomplete_evidence"):
            print(f"{TOOL_NAME}: warning: incomplete evidence in the trace "
                  f"({len(result['incomplete_notes'])} gap(s)); see `incomplete_notes`",
                  file=sys.stderr)
    if msg:
        print(f"{TOOL_NAME}: {msg}", file=sys.stderr)
    if args.format == "json":
        emit(json.dumps(result, indent=2, sort_keys=False) + "\n", args.out)
    elif args.format == "sarif":
        if code == EXIT_ERROR:
            sarif = format_sarif({**result, "summary": {}, "findings": []})
            sarif["runs"][0]["invocations"] = [{
                "executionSuccessful": False,
                "toolExecutionNotifications": [{"level": "error", "message": {"text": msg}}]}]
        else:
            sarif = format_sarif(result, viewer_base)
        emit(json.dumps(sarif, indent=2) + "\n", args.out)
    elif code != EXIT_ERROR:
        emit(format_text(result, viewer_base), args.out)
    return code


def cmd_validate(args: argparse.Namespace) -> int:
    trace = Path(args.trace)
    n = 0
    try:
        for _hdr, ev in iter_events(trace):
            if ev is not None:
                n += 1
    except TraceError as exc:
        print(f"{trace}:{exc.line}: invalid: {exc.msg}", file=sys.stderr)
        return EXIT_ERROR
    print(f"{trace}: valid {TRACE_FORMAT} trace ({n} event record(s))")
    return EXIT_OK


def main(argv: Optional[list[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        prog="lv_audit.py",
        description="Offline OASIS VIRTIO 1.4 auditor for non-intrusive lv-trace-v1 device traces.")
    sub = ap.add_subparsers(dest="cmd", required=True)
    pa = sub.add_parser("audit", help="replay a trace against the oracle and report violations")
    pa.add_argument("trace", help="lv-trace-v1 JSONL file")
    pa.add_argument("--format", choices=("text", "json", "sarif"), default="text")
    pa.add_argument("--out", help="write the report to this file instead of stdout")
    pa.add_argument("--explain", action="store_true",
                    help="attach OASIS sentence citations via conformance/auditor/explain/lv_explain.py")
    pa.add_argument("--oracle", help="path to lean_virtio_oracle (default: $LEAN_VIRTIO_ORACLE "
                                     "or <repo>/.lake/build/bin/lean_virtio_oracle)")
    pa.add_argument("--note-should-not", action="store_true",
                    help="report a `note` (never an error; exit code unchanged) for every "
                         "used-buffer notification sent while the driver suppressed "
                         "notifications (oracle obligation `may`; Split OASIS SHOULD NOT; "
                         "Packed §2.8.10 has no explicit SHOULD NOT)")
    pa.add_argument("--viewer-base", default=None, metavar="URL",
                    help="base URL of the Spec-Book Viewer (default: $LV_VIEWER_BASE); prints "
                         "full `<URL>#req-...` links and sets SARIF rule `helpUri`")
    pa.add_argument("--strict-amb21", action="store_true",
                    help="fail on AMB-21 feature bits (41 on MMIO, 42 on PCI/MMIO): report "
                         "device offers as errors and driver acceptance as warnings instead "
                         "of notes")
    pa.set_defaults(func=cmd_audit)
    pv = sub.add_parser("validate", help="schema-only check of a trace (no oracle needed)")
    pv.add_argument("trace", help="lv-trace-v1 JSONL file")
    pv.set_defaults(func=cmd_validate)
    args = ap.parse_args(argv)
    try:
        return args.func(args)
    except OSError as exc:  # e.g. --out not writable
        print(f"{TOOL_NAME}: error: {exc}", file=sys.stderr)
        return EXIT_ERROR


if __name__ == "__main__":
    sys.exit(main())
