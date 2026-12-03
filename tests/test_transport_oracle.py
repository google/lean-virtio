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

"""
Cross-Validated Transport State Machine Suite and Reference-Evaluator Mutation
Adequacy Suite for Phase 2 (`LeanVirtio.Transport.*` & `Oracle.Transport.*`).

Verifies:
1. All static vectors in `vectors/transport_fsm.json` match `lean_virtio_oracle`.
2. Every command in `Oracle/Transport/Schema.lean` (all 6 `TRANSPORT_*` opcodes) is
   covered and bit-for-bit cross-validated between an independent Python reference
   evaluator, the compiled Lean 4 native `lean_virtio_oracle` binary, and the C shared
   library `liblean_virtio_ffi.so` across >= 50 scenarios.
3. 41 single-fault semantic mutants applied to the Python reference evaluator
   achieve a 100% mutation kill score (0 surviving mutants), proving that every
   modeled OASIS VIRTIO 1.4 transport, suspend/resume (§3.4), and bridged virtqueue
   rule is actively tested.
"""

from __future__ import annotations

import copy
import ctypes
import json
import os
import re
import subprocess
import unittest
from dataclasses import dataclass, field
from pathlib import Path
from typing import List, Optional, Tuple

TESTS_DIR = Path(__file__).resolve().parent
SPEC_ROOT = TESTS_DIR.parent
SPEC_DIR = SPEC_ROOT / "spec"
TRACE_DIR = SPEC_ROOT / "trace"
ORACLE_BIN = SPEC_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"
_FFI_ENV = os.environ.get("LEAN_VIRTIO_FFI_SO", "")
FFI_SO = Path(_FFI_ENV) if _FFI_ENV else (SPEC_ROOT / ".lake" / "build" / "lib" / "liblean_virtio_ffi.so")
SCHEMA_LEAN = SPEC_DIR / "Oracle" / "Transport" / "Schema.lean"
VECTORS_JSON = TRACE_DIR / "vectors" / "transport_fsm.json"

U16_MOD = 1 << 16
U32_MOD = 1 << 32
U64_MOD = 1 << 64
FEATURE_MASK_LIMIT = 1 << 160
MAX_QUEUE_SIZE = 32768
ADMIN_QUEUE_MAX_SIZE = 64
VIRTIO_MSI_NO_VECTOR = 0xFFFF

STATUS_ACK = 1
STATUS_DRIVER = 2
STATUS_DRIVER_OK = 4
STATUS_FEATURES_OK = 8
STATUS_SUSPEND = 16
STATUS_NEEDS_RESET = 64
STATUS_FAILED = 128
STATUS_SUSPENDING = STATUS_ACK | STATUS_DRIVER | STATUS_FEATURES_OK | STATUS_DRIVER_OK | STATUS_SUSPEND
STATUS_SUSPENDED = STATUS_ACK | STATUS_DRIVER | STATUS_FEATURES_OK | STATUS_SUSPEND
STATUS_KNOWN_MASK = (
    STATUS_ACK
    | STATUS_DRIVER
    | STATUS_DRIVER_OK
    | STATUS_FEATURES_OK
    | STATUS_SUSPEND
    | STATUS_NEEDS_RESET
    | STATUS_FAILED
)

F_INDIRECT = 28
F_EVENT_IDX = 29
F_VERSION_1 = 32
F_ACCESS_PLATFORM = 33
F_RING_PACKED = 34
F_IN_ORDER = 35
F_ORDER_PLATFORM = 36
F_SR_IOV = 37
F_NOTIFICATION_DATA = 38
F_NOTIF_CONFIG_DATA = 39
F_RING_RESET = 40
F_ADMIN_VQ = 41
F_SUSPEND = 43

MMIO_MAGIC = 0x74726976
MMIO_VER = 2
MMIO_INT_USED = 1
MMIO_INT_CFG = 2
MMIO_INT_KNOWN = 3
PCI_ISR_QUEUE = 1
PCI_ISR_CFG = 2


def is_pow2(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def has_bit(mask: int, idx: int) -> bool:
    return ((mask >> idx) & 1) != 0


def allowed_features_mask(
    kind: str, mutant: Optional[str] = None, sriov_cap: bool = True
) -> int:
    dev_low = (1 << 24) - 1
    dev_high = ((1 << 78) - 1) << 50
    common = (
        (1 << F_INDIRECT)
        | (1 << F_EVENT_IDX)
        | (1 << F_VERSION_1)
        | (1 << F_ACCESS_PLATFORM)
        | (1 << F_RING_PACKED)
        | (1 << F_IN_ORDER)
        | (1 << F_ORDER_PLATFORM)
        | (1 << F_NOTIFICATION_DATA)
        | (1 << F_RING_RESET)
        | (1 << F_SUSPEND)
    )
    eff_sriov = True if mutant == "M25_PCI_SRIOV_IGNORE_CAP" else sriov_cap
    pci_only = ((1 << F_SR_IOV) if eff_sriov else 0) | (1 << F_NOTIF_CONFIG_DATA) | (1 << F_ADMIN_VQ)
    if kind == "pci" or mutant == "M06_MMIO_ALLOWS_PCI_ONLY_FEATURES":
        return dev_low | common | pci_only | dev_high
    return dev_low | common | dev_high


def write_feature_word(mask: int, sel: int, word: int) -> int:
    if sel >= 4:
        return mask
    shift = sel * 32
    lo = mask % (1 << shift)
    hi = (mask >> (shift + 32)) << (shift + 32)
    return lo + ((word % U32_MOD) << shift) + hi


def feature_word(mask: int, sel: int) -> int:
    if sel >= 4:
        return 0
    return (mask >> (sel * 32)) % U32_MOD


def deps_satisfied(mask: int, deps: List[Tuple[int, int]]) -> bool:
    return all((not has_bit(mask, req)) or has_bit(mask, dep) for req, dep in deps)


def features_acceptable(
    kind: str,
    offered: int,
    accepted: int,
    mutant: Optional[str],
    sriov_cap: bool = True,
    deps: Optional[List[Tuple[int, int]]] = None,
) -> bool:
    d = deps or []
    allowed = allowed_features_mask(kind, mutant, sriov_cap=sriov_cap)
    off_ok = has_bit(offered, F_VERSION_1) and ((offered & allowed) == offered) and deps_satisfied(offered, d)
    ver_ok = True if mutant == "M04_SKIP_VERSION_1_CHECK" else has_bit(accepted, F_VERSION_1)
    sub_ok = True if mutant == "M05_ALLOW_UNOFFERED_FEATURE" else ((accepted & offered) == accepted)
    acc_ok = ver_ok and sub_ok and ((accepted & allowed) == accepted) and deps_satisfied(accepted, d)
    return off_ok and acc_ok


def validate_status(
    cur: int,
    new: int,
    acceptable: bool,
    mutant: Optional[str],
    suspend_negotiated: bool = False,
) -> Tuple[str, Optional[int], Optional[str]]:
    if new == 0:
        return ("RESET", 0, None)
    if mutant != "M01_SKIP_UNDEF_STATUS_BITS":
        if new >= 256 or (new & STATUS_KNOWN_MASK) != new:
            return ("REJ", None, "UNDEF_BITS")
    if mutant != "M02_ALLOW_DRIVER_NEEDS_RESET":
        if not (cur & STATUS_NEEDS_RESET) and (new & STATUS_NEEDS_RESET):
            return ("REJ", None, "DRIVER_WROTE_NEEDS_RESET")
    if mutant != "M03_ALLOW_CLEAR_STATUS_BIT":
        if (new & cur) != cur:
            return ("REJ", None, "CLEARED_BITS")
    if cur & STATUS_FAILED:
        if mutant == "M07_ALLOW_PROGRESS_AFTER_FAILED":
            return ("ADV", new, None)
        return ("REJ", None, "AFTER_FAILED")
    if new & STATUS_FAILED:
        if new == (cur | STATUS_FAILED):
            return ("FAILED", new, None)
        return ("REJ", None, "BAD_TRANS")
    if cur & STATUS_NEEDS_RESET:
        if mutant == "M08_ALLOW_PROGRESS_AFTER_NEEDS_RESET":
            return ("ADV", new, None)
        return ("REJ", None, "AFTER_NEEDS_RESET")
    if cur == 0 and new == 1:
        return ("ADV", 1, None)
    if cur == 1 and new == 3:
        return ("ADV", 3, None)
    if cur == 3 and new == 11:
        return ("ADV", 11, None) if acceptable else ("FOK_REJ", cur, None)
    if cur == 11 and new == 15:
        return ("ADV", 15, None)
    if cur == 15 and new == STATUS_SUSPENDING:
        if suspend_negotiated or mutant == "M33_ALLOW_SUSPEND_WITHOUT_FEATURE":
            return ("SUSP_REQ", STATUS_SUSPENDING, None)
        return ("REJ", None, "SUSPEND_UNNEGOTIATED")
    if cur == STATUS_SUSPENDED and new == STATUS_SUSPENDING:
        if suspend_negotiated or mutant == "M33_ALLOW_SUSPEND_WITHOUT_FEATURE":
            return ("RES_REQ", STATUS_SUSPENDING, None)
        return ("REJ", None, "SUSPEND_UNNEGOTIATED")
    if mutant == "M09_ALLOW_SKIP_DRIVER_STEP" and cur == 1 and new == 9:
        return ("ADV", 9, None)
    return ("REJ", None, "BAD_TRANS")


def is_device_live(status: int, mutant: Optional[str] = None) -> bool:
    susp_ok = True if mutant == "M34_SUSPEND_REMAINS_LIVE" else (not bool(status & STATUS_SUSPEND))
    return (
        bool(status & STATUS_DRIVER_OK)
        and susp_ok
        and not bool(status & STATUS_FAILED)
        and not bool(status & STATUS_NEEDS_RESET)
    )


def is_device_suspended(status: int) -> bool:
    return (
        bool(status & STATUS_SUSPEND)
        and not bool(status & STATUS_DRIVER_OK)
        and not bool(status & STATUS_FAILED)
        and not bool(status & STATUS_NEEDS_RESET)
    )


def is_suspending_drain(status: int, susp_trans: str) -> bool:
    return (
        bool(status & STATUS_DRIVER_OK)
        and bool(status & STATUS_SUSPEND)
        and not bool(status & STATUS_FAILED)
        and not bool(status & STATUS_NEEDS_RESET)
        and susp_trans == "SUSPENDING"
    )


def is_cfg_change_deferred(status: int, susp_trans: str, mutant: Optional[str] = None) -> bool:
    if bool(status & STATUS_FAILED) or bool(status & STATUS_NEEDS_RESET):
        return False
    if is_device_suspended(status):
        return True
    if bool(status & STATUS_SUSPEND):
        if susp_trans == "RESUMING":
            return True
        if susp_trans == "SUSPENDING" and mutant != "M39_SUSPENDING_DROP_DEFERRED_CFG":
            return True
    return False


def can_reset_queue_status(status: int) -> bool:
    return (
        not bool(status & STATUS_SUSPEND)
        and not bool(status & STATUS_FAILED)
        and not bool(status & STATUS_NEEDS_RESET)
    )


def can_write_config_space(status: int, mutant: Optional[str] = None) -> bool:
    susp_ok = True if mutant == "M35_SUSPEND_ALLOW_CONFIG_WRITE" else (not bool(status & STATUS_SUSPEND))
    return (
        bool(status & STATUS_FEATURES_OK)
        and susp_ok
        and not bool(status & STATUS_FAILED)
        and not bool(status & STATUS_NEEDS_RESET)
    )


def valid_range(ram: List[Tuple[int, int]], addr: int, length: int) -> bool:
    if length == 0:
        return True
    end = addr + length
    if end > U64_MOD:
        return False
    for r_addr, r_len in ram:
        if r_len > 0 and r_addr + r_len <= U64_MOD and r_addr <= addr and end <= r_addr + r_len:
            return True
    return False


def disjoint(a0: int, l0: int, a1: int, l1: int) -> bool:
    if l0 == 0 or l1 == 0:
        return True
    return (a0 + l0 <= a1) or (a1 + l1 <= a0)


def layout_wf(
    size: int, desc: int, drv: int, dev: int, features: int, ram: List[Tuple[int, int]], mutant: Optional[str]
) -> bool:
    if mutant == "M12_SKIP_LAYOUT_WF_ON_ENABLE":
        return True
    if size == 0 or size > MAX_QUEUE_SIZE:
        return False
    if has_bit(features, F_RING_PACKED):
        if desc % 16 != 0 or drv % 4 != 0 or dev % 4 != 0:
            return False
        d_len, a_len, u_len = 16 * size, 4, 4
    else:
        if not is_pow2(size):
            return False
        if desc % 16 != 0 or drv % 2 != 0 or dev % 4 != 0:
            return False
        d_len, a_len, u_len = 16 * size, 6 + 2 * size, 6 + 8 * size
    if not (valid_range(ram, desc, d_len) and valid_range(ram, drv, a_len) and valid_range(ram, dev, u_len)):
        return False
    return (
        disjoint(desc, d_len, drv, a_len)
        and disjoint(desc, d_len, dev, u_len)
        and disjoint(drv, a_len, dev, u_len)
    )


@dataclass
class QueueSlot:
    max_size: int
    size: int
    desc_lo: int = 0
    desc_hi: int = 0
    drv_lo: int = 0
    drv_hi: int = 0
    dev_lo: int = 0
    dev_hi: int = 0
    enabled: bool = False
    resetting: bool = False
    msix: int = VIRTIO_MSI_NO_VECTOR
    notify_off: int = 0
    notif_data: int = 0

    @property
    def desc_addr(self) -> int:
        return (self.desc_lo % U32_MOD) + (self.desc_hi % U32_MOD) * U32_MOD

    @property
    def drv_addr(self) -> int:
        return (self.drv_lo % U32_MOD) + (self.drv_hi % U32_MOD) * U32_MOD

    @property
    def dev_addr(self) -> int:
        return (self.dev_lo % U32_MOD) + (self.dev_hi % U32_MOD) * U32_MOD

    def can_mutate(self, status: int, features: int) -> bool:
        return (
            self.max_size > 0
            and not self.enabled
            and not self.resetting
            and bool(status & STATUS_FEATURES_OK)
            and not bool(status & STATUS_SUSPEND)
            and not bool(status & STATUS_FAILED)
            and not bool(status & STATUS_NEEDS_RESET)
            and (not bool(status & STATUS_DRIVER_OK) or has_bit(features, F_RING_RESET))
        )

    def size_valid(self, features: int, sz: int) -> bool:
        return (
            0 < sz <= self.max_size <= MAX_QUEUE_SIZE
            and (has_bit(features, F_RING_PACKED) or is_pow2(sz))
        )


def parse_int(tok: str, limit: int) -> int:
    s = tok.strip()
    if not s or any(c.isspace() for c in s):
        raise ValueError("PARSE")
    if s.startswith(("0x", "0X")):
        if len(s) <= 2 or not all(c in "0123456789abcdefABCDEF" for c in s[2:]):
            raise ValueError("PARSE")
        val = int(s[2:], 16)
    else:
        if not s.isdigit():
            raise ValueError("PARSE")
        val = int(s, 10)
    if val >= limit:
        raise ValueError("RANGE")
    return val


def parse_ram(raw: str) -> List[Tuple[int, int]]:
    s = raw.strip()
    if not s or s in ("-", "NONE"):
        return []
    out = []
    for item in s.split(";"):
        parts = item.strip().split(",")
        if len(parts) != 2:
            raise ValueError("PARSE")
        out.append((parse_int(parts[0], U64_MOD), parse_int(parts[1], U64_MOD)))
    return out


def parse_max_sizes(raw: str) -> List[int]:
    s = raw.strip()
    if not s or s in ("-", "NONE"):
        return []
    return [parse_int(t, MAX_QUEUE_SIZE + 1) for t in s.split(",")]


@dataclass
class BridgedActiveQueue:
    is_packed: bool
    size: int
    desc_addr: int
    drv_addr: int
    dev_addr: int
    event_idx: bool
    in_order: bool
    next_avail: int = 0
    next_used: int = 0
    last_checked_used: int = 0
    completed_since_check: int = 0
    in_flight: List[Tuple[int, int]] = field(default_factory=list)  # (head_idx, writable_cap)
    avail_idx: int = 0
    avail_wrap: bool = True
    used_idx: int = 0
    used_wrap: bool = True
    needs_reset: bool = False


def mk_bridged_active_queue(q: QueueSlot, driver_feats: int) -> BridgedActiveQueue:
    return BridgedActiveQueue(
        is_packed=has_bit(driver_feats, F_RING_PACKED),
        size=q.size,
        desc_addr=q.desc_addr,
        drv_addr=q.drv_addr,
        dev_addr=q.dev_addr,
        event_idx=has_bit(driver_feats, F_EVENT_IDX),
        in_order=has_bit(driver_feats, F_IN_ORDER),
    )


def bridged_cfg_matches(aq: BridgedActiveQueue, q: QueueSlot, driver_feats: int) -> bool:
    return (
        aq.is_packed == has_bit(driver_feats, F_RING_PACKED)
        and aq.size == q.size
        and aq.desc_addr == q.desc_addr
        and aq.drv_addr == q.drv_addr
        and aq.dev_addr == q.dev_addr
        and aq.event_idx == has_bit(driver_feats, F_EVENT_IDX)
        and aq.in_order == has_bit(driver_feats, F_IN_ORDER)
    )


def bridged_suspend_drain_ready(active_queues: dict, lookup_slot) -> bool:
    for qi, aq in active_queues.items():
        q = lookup_slot(qi)
        if q is not None and not (q.max_size > 0 and q.enabled and not q.resetting):
            continue
        if not (len(aq.in_flight) == 0 and aq.completed_since_check == 0):
            return False
    return True


def fmt_transport_kick_outcome(base_tag: str, k_out: Optional[str]) -> str:
    if k_out is None:
        return base_tag
    if k_out == "B_BLOCKED_NOT_LIVE":
        return f"{base_tag}:KBLOCKED_NOT_LIVE"
    if k_out == "B_BLOCKED_DISABLED":
        return f"{base_tag}:KBLOCKED_DISABLED"
    if k_out == "B_INVALID":
        return f"{base_tag}:KINVALID"
    if k_out.startswith(("B_SPLIT_FAULT_", "B_PACKED_FAULT_")):
        cfg_flag = k_out.rsplit("_C", 1)[1]
        return f"{base_tag}:KFAULT:C{cfg_flag}"
    return base_tag


def eval_bridged_step_ref(
    sp: List[str],
    status: int,
    susp_trans: str,
    lookup_slot,
    active_queues: dict,
    ram: List[Tuple[int, int]],
    deliver_used_irq,
    will_deliver_used_irq,
    signal_needs_reset,
    will_deliver_cfg_irq,
    mutant: Optional[str],
) -> str:
    tag = sp[0]
    if len(sp) < 3:
        raise ValueError("PARSE")
    qi = parse_int(sp[1], U64_MOD)
    sub = sp[2]
    is_raw_reset = (tag == "BS" and sub == "R" and len(sp) == 3) or (tag == "BP" and sub == "R" and len(sp) == 3)
    # Validate syntax eagerly even when blocked
    if tag == "BS":
        if sub == "R" and len(sp) == 3:
            pass
        elif sub == "K" and len(sp) == 4:
            av = parse_int(sp[3], U16_MOD)
        elif sub == "P" and len(sp) == 8:
            av = parse_int(sp[3], U16_MOD)
            head = parse_int(sp[4], U16_MOD)
            d_addr = parse_int(sp[5], U64_MOD)
            d_len = parse_int(sp[6], U32_MOD)
            d_fl = parse_int(sp[7], U16_MOD)
        elif sub == "C" and len(sp) == 5:
            head = parse_int(sp[3], U16_MOD)
            wr = parse_int(sp[4], U32_MOD)
        elif sub == "N" and len(sp) == 5:
            fl = parse_int(sp[3], U16_MOD)
            ue = parse_int(sp[4], U16_MOD)
        else:
            raise ValueError("PARSE")
    elif tag == "BP":
        if sub == "R" and len(sp) == 3:
            pass
        elif sub == "K" and len(sp) == 5:
            noff = parse_int(sp[3], U16_MOD)
            nw_s = sp[4].strip()
            if nw_s not in ("0", "1"):
                raise ValueError("RANGE" if nw_s.isdigit() else "PARSE")
            nwrap = nw_s == "1"
        else:
            raise ValueError("PARSE")
    else:
        raise ValueError("PARSE")

    live = is_device_live(status, mutant)
    is_drain_op = sub in ("C", "N")
    status_ok = live or (is_suspending_drain(status, susp_trans) and is_drain_op)
    q = lookup_slot(qi)
    if q is None:
        if is_raw_reset and mutant != "M31_BRIDGE_ALLOW_RAW_RESET":
            return "B_INVALID"
        return "B_BLOCKED_NOT_LIVE" if not status_ok else "B_INVALID"
    can_step = status_ok and q.max_size > 0 and q.enabled and (not q.resetting) and (
        True if mutant == "M31_BRIDGE_ALLOW_RAW_RESET" else (not is_raw_reset)
    )
    if not can_step:
        if is_raw_reset:
            return "B_INVALID"
        if not status_ok:
            return "B_BLOCKED_NOT_LIVE"
        return "B_BLOCKED_DISABLED"
    aq: Optional[BridgedActiveQueue] = active_queues.get(qi)
    if aq is None:
        return "B_INVALID"

    if tag == "BS" and not aq.is_packed:
        if sub == "R":
            aq.next_avail = aq.next_used = aq.last_checked_used = aq.completed_since_check = 0
            aq.in_flight = []
            aq.needs_reset = False
            return "B_SPLIT_RESET_U0_F0_C0"
        if aq.needs_reset:
            return "B_SPLIT_HALTED_U0_F0_C0"
        out_tag = ""
        used_sent = False
        if sub == "K":
            pending = (av - aq.next_avail) % U16_MOD
            if pending > aq.size:
                aq.needs_reset = True
                out_tag = "FAULT"
            else:
                out_tag = "SPURIOUS"
        elif sub == "P":
            pending = (av - aq.next_avail) % U16_MOD
            if pending > aq.size or head >= aq.size or len(aq.in_flight) >= aq.size or any(h == head for h, _ in aq.in_flight):
                aq.needs_reset = True
                out_tag = "FAULT"
            elif pending == 0:
                out_tag = "SPURIOUS"
            elif d_len == 0 or (d_fl & 0xFFFD) != 0 or not valid_range(ram, d_addr, d_len):
                aq.needs_reset = True
                out_tag = "FAULT"
            else:
                ring_disj = (
                    disjoint(d_addr, d_len, aq.desc_addr, 16 * aq.size)
                    and disjoint(d_addr, d_len, aq.drv_addr, 6 + 2 * aq.size)
                    and disjoint(d_addr, d_len, aq.dev_addr, 6 + 8 * aq.size)
                )
                if not ring_disj:
                    aq.needs_reset = True
                    out_tag = "FAULT"
                else:
                    wcap = d_len if (d_fl & 2) else 0
                    aq.next_avail = (aq.next_avail + 1) % U16_MOD
                    aq.in_flight.append((head, wcap))
                    out_tag = "POPPED"
        elif sub == "C":
            match = next(((i, r) for i, r in enumerate(aq.in_flight) if r[0] == head), None)
            if match is None or (aq.in_order and match[0] != 0) or wr > match[1][1] or wr >= U32_MOD:
                aq.needs_reset = True
                out_tag = "FAULT"
            else:
                aq.in_flight.pop(match[0])
                aq.next_used = (aq.next_used + 1) % U16_MOD
                aq.completed_since_check += 1
                out_tag = "COMPLETED"
        elif sub == "N":
            if fl not in (0, 1):
                aq.needs_reset = True
                out_tag = "FAULT"
            else:
                if aq.completed_since_check == 0:
                    sent = False
                elif aq.event_idx:
                    sent = (aq.completed_since_check >= U16_MOD) or (
                        ((aq.next_used - ue - 1) % U16_MOD) < ((aq.next_used - aq.last_checked_used) % U16_MOD)
                    )
                else:
                    sent = (fl & 1) == 0
                aq.last_checked_used = aq.next_used
                aq.completed_since_check = 0
                if sent:
                    deliver_used_irq(qi)
                    used_sent = will_deliver_used_irq(q)
                out_tag = f"NOTIFY_{int(sent)}"
        do_fault = aq.needs_reset and not bool(status & STATUS_NEEDS_RESET) and mutant != "M32_BRIDGE_SKIP_FAULT_PROPAGATION"
        cfg_sent = False
        if do_fault:
            cfg_sent = bool(status & STATUS_DRIVER_OK) and will_deliver_cfg_irq()
            signal_needs_reset()
        return f"B_SPLIT_{out_tag}_U{int(used_sent)}_F{int(do_fault)}_C{int(cfg_sent)}"

    if tag == "BP" and aq.is_packed:
        if sub == "R":
            aq.avail_idx = aq.used_idx = 0
            aq.avail_wrap = aq.used_wrap = True
            aq.needs_reset = False
            return "B_PACKED_RESET_U0_F0_C0"
        if aq.needs_reset:
            return "B_PACKED_HALTED_U0_F0_C0"
        out_tag = ""
        if sub == "K":
            if noff >= aq.size:
                aq.needs_reset = True
                out_tag = "FAULT"
            else:
                if nwrap == aq.used_wrap:
                    ok_reach = noff >= aq.used_idx
                else:
                    ok_reach = noff <= aq.used_idx
                if not ok_reach:
                    aq.needs_reset = True
                    out_tag = "FAULT"
                else:
                    out_tag = "SPURIOUS"
        do_fault = aq.needs_reset and not bool(status & STATUS_NEEDS_RESET) and mutant != "M32_BRIDGE_SKIP_FAULT_PROPAGATION"
        cfg_sent = False
        if do_fault:
            cfg_sent = bool(status & STATUS_DRIVER_OK) and will_deliver_cfg_irq()
            signal_needs_reset()
        return f"B_PACKED_{out_tag}_U0_F{int(do_fault)}_C{int(cfg_sent)}"

    return "B_INVALID"


def eval_transport_line(line: str, mutant: Optional[str] = None) -> str:
    parts = line.strip().split("|")
    op = parts[0].strip()
    args = parts[1:]
    try:
        if op == "TRANSPORT_LIFECYCLE":
            if len(args) not in (3, 4):
                return "ERR|PARSE"
            kind = args[0].strip()
            if kind not in ("pci", "mmio"):
                return "ERR|PARSE"
            offered = parse_int(args[1], FEATURE_MASK_LIMIT)
            steps_raw = args[2].strip()
            sriov_cap = True
            if len(args) == 4:
                s4 = args[3].strip()
                if s4 == "0":
                    sriov_cap = False
                elif s4 == "1":
                    sriov_cap = True
                elif s4.isdigit():
                    return "ERR|RANGE"
                else:
                    return "ERR|PARSE"
            steps = [] if steps_raw in ("", "-", "NONE") else steps_raw.split(";")
            status = 0
            driver_feats = 0
            locked = False
            cfg_pend = False
            susp_trans = "NONE"
            def_cfg = False
            outs: List[str] = []
            for st_tok in steps:
                sp = st_tok.strip().split(":")
                if sp[0] == "WS" and len(sp) == 2:
                    v = parse_int(sp[1], U32_MOD)
                    acc = features_acceptable(kind, offered, driver_feats, mutant, sriov_cap=sriov_cap)
                    susp_neg = locked and has_bit(driver_feats, F_SUSPEND)
                    tag, nxt, err = validate_status(status, v, acc, mutant, suspend_negotiated=susp_neg)
                    if tag == "RESET":
                        status = 0
                        if mutant != "M10_INCOMPLETE_RESET_KEEPS_FEATURES":
                            driver_feats = 0
                            locked = False
                            cfg_pend = False
                            susp_trans = "NONE"
                            def_cfg = False
                        outs.append("OK")
                    elif tag == "ADV":
                        assert nxt is not None
                        status = nxt
                        if status & STATUS_FEATURES_OK:
                            locked = True
                        susp_trans = "NONE"
                        outs.append("OK")
                    elif tag == "SUSP_REQ":
                        assert nxt is not None
                        status = nxt
                        susp_trans = "SUSPENDING"
                        outs.append("OK")
                    elif tag == "RES_REQ":
                        assert nxt is not None
                        status = nxt
                        susp_trans = "RESUMING"
                        outs.append("OK")
                    elif tag == "FAILED":
                        assert nxt is not None
                        status = nxt
                        susp_trans = "NONE"
                        def_cfg = False
                        outs.append("OK")
                    elif tag == "FOK_REJ":
                        outs.append("FOK_REJ")
                    else:
                        outs.append(f"E:{err}")
                elif sp[0] == "WF" and len(sp) == 3:
                    w = parse_int(sp[1], 4)
                    v = parse_int(sp[2], U32_MOD)
                    can_w = (
                        bool(status & STATUS_DRIVER)
                        and not bool(status & STATUS_FEATURES_OK)
                        and not bool(status & STATUS_DRIVER_OK)
                        and not bool(status & STATUS_SUSPEND)
                        and not bool(status & STATUS_FAILED)
                        and not bool(status & STATUS_NEEDS_RESET)
                    )
                    if mutant != "M11_ALLOW_FEATURE_WRITE_AFTER_LOCK" and (not can_w or locked):
                        outs.append("E:FEAT_WRITE_DISALLOWED")
                    else:
                        driver_feats = write_feature_word(driver_feats, w, v)
                        outs.append("OK")
                elif sp == ["NR"]:
                    if (status & STATUS_DRIVER_OK) and mutant != "M23_NEEDS_RESET_NO_CFG_NOTIFY":
                        cfg_pend = True
                    status |= STATUS_NEEDS_RESET
                    susp_trans = "NONE"
                    def_cfg = False
                    outs.append("OK")
                elif sp == ["ACK"]:
                    cfg_pend = False
                    outs.append("OK")
                elif sp == ["DC"]:
                    if is_device_live(status, mutant):
                        cfg_pend = True
                    elif is_cfg_change_deferred(status, susp_trans, mutant):
                        if mutant == "M36_SUSPEND_SEND_CFG_IRQ_IMMEDIATELY":
                            cfg_pend = True
                        else:
                            def_cfg = True
                    outs.append("OK")
                elif sp[0] == "CS" and len(sp) == 2:
                    bs = sp[1].strip()
                    if bs not in ("0", "1"):
                        return "ERR|RANGE" if bs.isdigit() else "ERR|PARSE"
                    ok_b = bs == "1"
                    if susp_trans == "SUSPENDING" and status == STATUS_SUSPENDING:
                        if ok_b:
                            status = STATUS_SUSPENDED
                            susp_trans = "NONE"
                        else:
                            status |= STATUS_NEEDS_RESET
                            susp_trans = "NONE"
                            def_cfg = False
                            cfg_pend = True
                        outs.append("OK")
                    else:
                        outs.append("E:SUSPEND_NOT_PENDING")
                elif sp[0] == "CR" and len(sp) == 2:
                    bs = sp[1].strip()
                    if bs not in ("0", "1"):
                        return "ERR|RANGE" if bs.isdigit() else "ERR|PARSE"
                    ok_b = bs == "1"
                    if susp_trans == "RESUMING" and status == STATUS_SUSPENDING:
                        if ok_b:
                            status = 15
                            susp_trans = "NONE"
                            if def_cfg and mutant != "M37_RESUME_DROP_DEFERRED_CFG_IRQ":
                                cfg_pend = True
                            def_cfg = False
                        else:
                            status |= STATUS_NEEDS_RESET
                            susp_trans = "NONE"
                            def_cfg = False
                            cfg_pend = True
                        outs.append("OK")
                    else:
                        outs.append("E:SUSPEND_NOT_PENDING")
                else:
                    return "ERR|PARSE"
            out_s = ",".join(outs) if outs else "-"
            return f"RES|{status}|{hex(driver_feats)}|{int(locked)}|{int(cfg_pend)}|{out_s}"

        if op == "TRANSPORT_PCI_TRACE":
            if len(args) not in (6, 7):
                return "ERR|PARSE"
            offered = parse_int(args[0], FEATURE_MASK_LIMIT)
            max_sizes = parse_max_sizes(args[1])
            ram = parse_ram(args[2])
            if args[3].strip() == "0":
                msix_en = False
            elif args[3].strip() == "1":
                msix_en = True
            elif args[3].strip().isdigit():
                return "ERR|RANGE"
            else:
                return "ERR|PARSE"
            msix_cnt = parse_int(args[4], 0x801)
            steps_raw = args[5].strip()
            sriov_cap, admin_idx, admin_num, notify_mult = True, 0, 0, 4
            if len(args) == 7:
                ep = args[6].strip().split(":")
                if len(ep) != 4:
                    return "ERR|PARSE"
                if ep[0] == "0":
                    sriov_cap = False
                elif ep[0] == "1":
                    sriov_cap = True
                elif ep[0].isdigit():
                    return "ERR|RANGE"
                else:
                    return "ERR|PARSE"
                admin_idx = parse_int(ep[1], U16_MOD)
                admin_num = parse_int(ep[2], U16_MOD)
                notify_mult = parse_int(ep[3], U32_MOD)
            steps = [] if steps_raw in ("", "-", "NONE") else steps_raw.split(";")
            has_bridged = any(s.strip().split(":", 1)[0] in ("BS", "BP") for s in steps)

            def mk_queues() -> List[QueueSlot]:
                return [
                    QueueSlot(max_size=m, size=m, notify_off=i, notif_data=i)
                    for i, m in enumerate(max_sizes)
                ]

            def mk_admin_queues() -> List[QueueSlot]:
                return [
                    QueueSlot(
                        max_size=ADMIN_QUEUE_MAX_SIZE,
                        size=ADMIN_QUEUE_MAX_SIZE,
                        notify_off=admin_idx + j,
                        notif_data=admin_idx + j,
                    )
                    for j in range(admin_num)
                ]

            def map_msix(val: int) -> int:
                v = val % U16_MOD
                if v == VIRTIO_MSI_NO_VECTOR:
                    return VIRTIO_MSI_NO_VECTOR
                if v < msix_cnt and v < 0x800:
                    return v
                return VIRTIO_MSI_NO_VECTOR

            status = 0
            df_sel = 0
            gf_sel = 0
            driver_feats = 0
            locked = False
            cfg_msix = VIRTIO_MSI_NO_VECTOR
            isr = 0
            cfg_bytes = [0] * 64
            cfg_gen = 0
            pending_cfg: Optional[Tuple[List[int], int]] = None
            q_sel = 0
            queues = mk_queues()
            admin_queues = mk_admin_queues()
            active_queues: dict = {}
            activated = False
            susp_trans = "NONE"
            def_cfg = False
            msix_log: List[int] = []
            outs = []

            def pci_admin_vq_active() -> bool:
                return (
                    has_bit(driver_feats, F_ADMIN_VQ)
                    and locked
                    and (len(queues) <= admin_idx)
                    and (admin_idx + admin_num <= U16_MOD)
                )

            def lookup_pci_q(qi: int) -> Optional[QueueSlot]:
                if 0 <= qi < len(queues):
                    return queues[qi]
                if pci_admin_vq_active() and admin_idx <= qi < admin_idx + admin_num:
                    return admin_queues[qi - admin_idx]
                return None

            def all_pci_q_slots() -> List[Tuple[int, QueueSlot]]:
                slots = list(enumerate(queues))
                if pci_admin_vq_active():
                    slots.extend((admin_idx + j, q) for j, q in enumerate(admin_queues))
                return slots

            def lookup_pci_notify_token(vq_tok: int) -> Optional[Tuple[int, QueueSlot]]:
                tok = vq_tok % U16_MOD
                if not has_bit(driver_feats, F_NOTIF_CONFIG_DATA):
                    q = lookup_pci_q(tok)
                    return (tok, q) if (q is not None and q.max_size > 0) else None
                matches = [
                    (qi, q)
                    for qi, q in all_pci_q_slots()
                    if q.max_size > 0 and (q.notif_data % U16_MOD) == tok
                ]
                return matches[0] if len(matches) == 1 else None

            def deliver_cfg_irq() -> None:
                nonlocal isr
                if msix_en:
                    if cfg_msix != VIRTIO_MSI_NO_VECTOR:
                        msix_log.append(cfg_msix)
                else:
                    isr |= PCI_ISR_CFG

            def signal_pci_needs_reset() -> None:
                nonlocal status, susp_trans, def_cfg, pending_cfg
                was_ok = bool(status & STATUS_DRIVER_OK)
                status |= STATUS_NEEDS_RESET
                susp_trans = "NONE"
                def_cfg = False
                pending_cfg = None
                if was_ok:
                    deliver_cfg_irq()

            def deliver_q_irq(qi: int) -> None:
                nonlocal isr
                if msix_en:
                    q = lookup_pci_q(qi)
                    if q is not None and q.msix != VIRTIO_MSI_NO_VECTOR:
                        msix_log.append(q.msix)
                else:
                    isr |= PCI_ISR_QUEUE

            def write_addr(field_name: str, v: int) -> None:
                q = lookup_pci_q(q_sel)
                if q is None:
                    outs.append("E:BAD_QSEL")
                    return
                if q.enabled and mutant != "M13_ALLOW_POST_ENABLE_ADDR_WRITE":
                    outs.append("E:Q_ALREADY_ENABLED")
                    return
                if not q.can_mutate(status, driver_feats) and not (
                    q.enabled and mutant == "M13_ALLOW_POST_ENABLE_ADDR_WRITE"
                ):
                    outs.append("E:QCFG_DISALLOWED")
                    return
                val32 = v % U32_MOD
                if mutant == "M15_CORRUPT_HI_ADDR_SPLIT_WRITE" and field_name == "desc_hi":
                    val32 = 0
                setattr(q, field_name, val32)
                outs.append("OK")

            for st_tok in steps:
                sp = st_tok.strip().split(":")
                tag = sp[0]
                if tag == "RC" and len(sp) == 3:
                    off = parse_int(sp[1], U64_MOD)
                    w = parse_int(sp[2], U64_MOD)
                    sel_q = lookup_pci_q(q_sel)
                    table = {
                        (0x00, 4): df_sel,
                        (0x04, 4): feature_word(offered, df_sel),
                        (0x08, 4): gf_sel,
                        (0x0C, 4): feature_word(driver_feats, gf_sel),
                        (0x10, 2): cfg_msix,
                        (0x12, 2): len(queues),
                        (0x14, 1): status,
                        (0x15, 1): cfg_gen % 256,
                        (0x16, 2): q_sel,
                        (0x18, 2): sel_q.size if sel_q else 0,
                        (0x1A, 2): sel_q.msix if sel_q else VIRTIO_MSI_NO_VECTOR,
                        (0x1C, 2): (1 if sel_q.enabled else 0) if sel_q else 0,
                        (0x1E, 2): sel_q.notify_off if sel_q else 0,
                        (0x20, 4): sel_q.desc_lo if sel_q else 0,
                        (0x24, 4): sel_q.desc_hi if sel_q else 0,
                        (0x28, 4): sel_q.drv_lo if sel_q else 0,
                        (0x2C, 4): sel_q.drv_hi if sel_q else 0,
                        (0x30, 4): sel_q.dev_lo if sel_q else 0,
                        (0x34, 4): sel_q.dev_hi if sel_q else 0,
                    }
                    if (off, w) in table:
                        outs.append(f"R:{table[(off, w)]}")
                    elif (off, w) == (0x38, 2) and has_bit(driver_feats, F_NOTIF_CONFIG_DATA) and locked:
                        outs.append(f"R:{sel_q.notif_data if sel_q else 0}")
                    elif (off, w) == (0x3A, 2) and has_bit(driver_feats, F_RING_RESET) and locked:
                        outs.append(f"R:{(1 if sel_q.resetting else 0) if sel_q else 0}")
                    elif (off, w) == (0x3C, 2) and has_bit(driver_feats, F_ADMIN_VQ) and locked:
                        outs.append(f"R:{admin_idx % U16_MOD}")
                    elif (off, w) == (0x3E, 2) and has_bit(driver_feats, F_ADMIN_VQ) and locked:
                        outs.append(f"R:{admin_num % U16_MOD}")
                    else:
                        outs.append("E:INVALID_ACCESS")
                elif tag == "WC" and len(sp) == 4:
                    off = parse_int(sp[1], U64_MOD)
                    w = parse_int(sp[2], U64_MOD)
                    v = parse_int(sp[3], U64_MOD)
                    if (off, w) in ((0x04, 4), (0x12, 2), (0x15, 1), (0x1E, 2), (0x38, 2), (0x3C, 2), (0x3E, 2)):
                        outs.append("E:READ_ONLY")
                    elif (off, w) == (0x00, 4):
                        if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            df_sel = v % U32_MOD
                            outs.append("OK")
                    elif (off, w) == (0x08, 4):
                        if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            gf_sel = v % U32_MOD
                            outs.append("OK")
                    elif (off, w) == (0x0C, 4):
                        can_w = (
                            bool(status & STATUS_DRIVER)
                            and not bool(status & STATUS_FEATURES_OK)
                            and not bool(status & STATUS_DRIVER_OK)
                            and not bool(status & STATUS_SUSPEND)
                            and not bool(status & STATUS_FAILED)
                            and not bool(status & STATUS_NEEDS_RESET)
                        )
                        if not can_w or locked:
                            outs.append("E:FEAT_WRITE_DISALLOWED")
                        else:
                            driver_feats = write_feature_word(driver_feats, gf_sel, v)
                            outs.append("OK")
                    elif (off, w) == (0x10, 2):
                        if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            cfg_msix = map_msix(v)
                            outs.append("OK")
                    elif (off, w) == (0x14, 1):
                        acc = features_acceptable("pci", offered, driver_feats, mutant, sriov_cap=sriov_cap)
                        susp_neg = locked and has_bit(driver_feats, F_SUSPEND)
                        stag, nxt, err = validate_status(status, v, acc, mutant, suspend_negotiated=susp_neg)
                        if stag == "RESET":
                            status = 0
                            df_sel = 0
                            gf_sel = 0
                            driver_feats = 0
                            locked = False
                            if mutant != "M19_PCI_RESET_KEEPS_MSIX":
                                cfg_msix = VIRTIO_MSI_NO_VECTOR
                            isr = 0
                            q_sel = 0
                            queues = mk_queues()
                            admin_queues = mk_admin_queues()
                            active_queues = {}
                            activated = False
                            susp_trans = "NONE"
                            def_cfg = False
                            pending_cfg = None
                            msix_log = []
                            outs.append("OK")
                        elif stag == "ADV":
                            assert nxt is not None
                            status = nxt
                            if status & STATUS_FEATURES_OK:
                                locked = True
                            if status & STATUS_DRIVER_OK:
                                activated = True
                            susp_trans = "NONE"
                            outs.append("OK")
                        elif stag == "SUSP_REQ":
                            assert nxt is not None
                            status = nxt
                            susp_trans = "SUSPENDING"
                            outs.append("OK")
                        elif stag == "RES_REQ":
                            assert nxt is not None
                            status = nxt
                            susp_trans = "RESUMING"
                            outs.append("OK")
                        elif stag == "FAILED":
                            assert nxt is not None
                            status = nxt
                            susp_trans = "NONE"
                            def_cfg = False
                            pending_cfg = None
                            outs.append("OK")
                        elif stag == "FOK_REJ":
                            outs.append("FOK_REJ")
                        else:
                            outs.append(f"E:{err}")
                    elif (off, w) == (0x16, 2):
                        if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            q_sel = v % U16_MOD
                            outs.append("OK")
                    elif (off, w) == (0x18, 2):
                        q = lookup_pci_q(q_sel)
                        if q is None:
                            outs.append("E:BAD_QSEL")
                        else:
                            if q.enabled and mutant != "M14_ALLOW_POST_ENABLE_RESIZE":
                                outs.append("E:Q_ALREADY_ENABLED")
                            elif not q.can_mutate(status, driver_feats) and not (
                                q.enabled and mutant == "M14_ALLOW_POST_ENABLE_RESIZE"
                            ):
                                outs.append("E:QCFG_DISALLOWED")
                            elif not q.size_valid(driver_feats, v):
                                outs.append("E:BAD_QSIZE")
                            else:
                                q.size = v
                                outs.append("OK")
                    elif (off, w) == (0x1A, 2):
                        if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            q = lookup_pci_q(q_sel)
                            if q is None or q.max_size == 0:
                                outs.append("E:BAD_QSEL")
                            else:
                                q.msix = map_msix(v)
                                outs.append("OK")
                    elif (off, w) == (0x1C, 2):
                        if v == 0:
                            if mutant == "M16_PCI_ALLOW_QUEUE_ENABLE_ZERO":
                                q = lookup_pci_q(q_sel)
                                if q is not None:
                                    q.enabled = False
                                outs.append("OK")
                            else:
                                outs.append("E:QENABLE_ZERO_FORBIDDEN")
                        elif v != 1:
                            outs.append("E:BAD_QENABLE_VAL")
                        else:
                            q = lookup_pci_q(q_sel)
                            if q is None:
                                outs.append("E:BAD_QSEL")
                            elif q.enabled:
                                outs.append("E:Q_ALREADY_ENABLED")
                            elif not q.can_mutate(status, driver_feats):
                                outs.append("E:QCFG_DISALLOWED")
                            elif not (
                                q.size_valid(driver_feats, q.size)
                                and layout_wf(
                                    q.size, q.desc_addr, q.drv_addr, q.dev_addr, driver_feats, ram, mutant
                                )
                            ):
                                outs.append("E:BAD_QLAYOUT")
                            else:
                                q.enabled = True
                                q.resetting = False
                                active_queues[q_sel] = mk_bridged_active_queue(q, driver_feats)
                                outs.append("OK")
                    elif (off, w) == (0x20, 4):
                        write_addr("desc_lo", v)
                    elif (off, w) == (0x24, 4):
                        write_addr("desc_hi", v)
                    elif (off, w) == (0x28, 4):
                        write_addr("drv_lo", v)
                    elif (off, w) == (0x2C, 4):
                        write_addr("drv_hi", v)
                    elif (off, w) == (0x30, 4):
                        write_addr("dev_lo", v)
                    elif (off, w) == (0x34, 4):
                        write_addr("dev_hi", v)
                    elif (off, w) == (0x3A, 2):
                        if mutant != "M17_ALLOW_QUEUE_RESET_WITHOUT_FEATURE" and (
                            not has_bit(driver_feats, F_RING_RESET) or not locked
                        ):
                            outs.append("E:RING_RESET_UNNEGOTIATED")
                        elif v != 1:
                            outs.append("E:BAD_QRESET_VAL")
                        elif (not can_reset_queue_status(status)) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                            outs.append("E:QCFG_DISALLOWED")
                        else:
                            q = lookup_pci_q(q_sel)
                            if q is None or q.max_size == 0:
                                outs.append("E:BAD_QSEL")
                            else:
                                q.resetting = True
                                outs.append("OK")
                    else:
                        outs.append("E:INVALID_ACCESS")
                elif tag == "ISR" and len(sp) == 1:
                    outs.append(f"R:{isr}")
                    if mutant != "M18_PCI_ISR_READ_NO_CLEAR":
                        isr = 0
                elif tag == "N" and len(sp) == 3:
                    w = parse_int(sp[1], U64_MOD)
                    rv = parse_int(sp[2], U32_MOD)
                    live = is_device_live(status, mutant)
                    if not live:
                        outs.append("E:NOTIFY_BEFORE_DRIVER_OK")
                    else:
                        nd = has_bit(driver_feats, F_NOTIFICATION_DATA)
                        exp_w = 4 if nd else 2
                        if w != exp_w:
                            outs.append("E:NOTIFY_WIDTH_MISMATCH")
                        elif (not nd) and (rv >> 16) != 0:
                            outs.append("E:NOTIFY_INACTIVE_Q")
                        else:
                            vq = rv % U16_MOD
                            resolved = lookup_pci_notify_token(vq)
                            if resolved is not None and resolved[1].enabled and not resolved[1].resetting:
                                q_idx, _ = resolved
                                if has_bridged:
                                    aq = active_queues.get(q_idx)
                                    if aq is None:
                                        k_out: Optional[str] = "B_INVALID"
                                    elif not aq.is_packed:
                                        av_idx = ((rv >> 16) % U16_MOD) if nd else aq.next_avail
                                        k_out = eval_bridged_step_ref(
                                            ["BS", str(q_idx), "K", str(av_idx)],
                                            status,
                                            susp_trans,
                                            lookup_pci_q,
                                            active_queues,
                                            ram,
                                            deliver_q_irq,
                                            lambda qslot: (not msix_en) or (qslot.msix != VIRTIO_MSI_NO_VECTOR),
                                            signal_pci_needs_reset,
                                            lambda: (not msix_en) or (cfg_msix != VIRTIO_MSI_NO_VECTOR),
                                            mutant,
                                        )
                                    else:
                                        noff = ((rv >> 16) & 0x7FFF) if nd else aq.used_idx
                                        nwrap = ("1" if ((rv >> 31) & 1) else "0") if nd else ("1" if aq.used_wrap else "0")
                                        k_out = eval_bridged_step_ref(
                                            ["BP", str(q_idx), "K", str(noff), nwrap],
                                            status,
                                            susp_trans,
                                            lookup_pci_q,
                                            active_queues,
                                            ram,
                                            deliver_q_irq,
                                            lambda qslot: (not msix_en) or (qslot.msix != VIRTIO_MSI_NO_VECTOR),
                                            signal_pci_needs_reset,
                                            lambda: (not msix_en) or (cfg_msix != VIRTIO_MSI_NO_VECTOR),
                                            mutant,
                                        )
                                    outs.append(fmt_transport_kick_outcome("OK", k_out))
                                else:
                                    outs.append("OK")
                            else:
                                outs.append("E:NOTIFY_INACTIVE_Q")
                elif tag == "NB" and len(sp) == 4:
                    bar_off = parse_int(sp[1], U32_MOD)
                    w = parse_int(sp[2], U64_MOD)
                    rv = parse_int(sp[3], U32_MOD)
                    nd = has_bit(driver_feats, F_NOTIFICATION_DATA)
                    exp_w = 4 if nd else 2
                    tok = rv % U16_MOD
                    if w != exp_w or (not nd and (rv >> 16) != 0) or bar_off + w > 4096:
                        outs.append("E:BAD_NOTIFY_BAR")
                    elif not has_bit(driver_feats, F_NOTIF_CONFIG_DATA):
                        q = lookup_pci_q(tok)
                        if q is not None and q.max_size > 0 and bar_off == q.notify_off * notify_mult:
                            outs.append(f"NB:{tok}")
                        else:
                            outs.append("E:BAD_NOTIFY_BAR")
                    else:
                        matches = [
                            qi
                            for qi, q in all_pci_q_slots()
                            if q.max_size > 0
                            and (q.notif_data % U16_MOD) == tok
                            and bar_off == q.notify_off * notify_mult
                        ]
                        outs.append(f"NB:{matches[0]}" if len(matches) == 1 else "E:BAD_NOTIFY_BAR")
                elif tag == "RDC" and len(sp) == 3:
                    off = parse_int(sp[1], U64_MOD)
                    w = parse_int(sp[2], U64_MOD)
                    if status & STATUS_FAILED:
                        outs.append("E:CFG_DISALLOWED")
                    elif w not in (1, 2, 4) or (off % w != 0) or off + w > len(cfg_bytes):
                        outs.append("E:CFG_OOB")
                    else:
                        val = sum(cfg_bytes[off + i] << (8 * i) for i in range(w))
                        outs.append(f"R:{val}")
                elif tag == "WDC" and len(sp) == 4:
                    off = parse_int(sp[1], U64_MOD)
                    w = parse_int(sp[2], U64_MOD)
                    v = parse_int(sp[3], U64_MOD)
                    if not can_write_config_space(status, mutant):
                        outs.append("E:CFG_DISALLOWED")
                    elif w not in (1, 2, 4) or (off % w != 0) or off + w > len(cfg_bytes):
                        outs.append("E:CFG_OOB")
                    else:
                        for i in range(w):
                            cfg_bytes[off + i] = (v >> (8 * i)) & 0xFF
                        outs.append("OK")
                elif tag == "SU" and len(sp) == 2:
                    qi = parse_int(sp[1], U64_MOD)
                    live = is_device_live(status, mutant) or is_suspending_drain(status, susp_trans)
                    q = lookup_pci_q(qi)
                    if not live:
                        outs.append("E:NOTIFY_BEFORE_DRIVER_OK")
                    elif q is not None and q.enabled and not q.resetting:
                        deliver_q_irq(qi)
                        outs.append("OK")
                    else:
                        outs.append("E:NOTIFY_INACTIVE_Q")
                elif tag == "UC" and len(sp) == 3:
                    off = parse_int(sp[1], U64_MOD)
                    hs = sp[2].strip()
                    bs = [] if hs in ("", "-", "NONE") else list(bytes.fromhex(hs))
                    if is_cfg_change_deferred(status, susp_trans, mutant):
                        base_bytes, base_gen = pending_cfg if pending_cfg is not None else (list(cfg_bytes), cfg_gen)
                        if off + len(bs) > len(base_bytes):
                            outs.append("E:CFG_OOB")
                        else:
                            new_bytes = list(base_bytes)
                            for i, b in enumerate(bs):
                                new_bytes[off + i] = b
                            new_gen = base_gen + (0 if mutant == "M24_CONFIG_UPDATE_NO_GEN_BUMP" else 1)
                            if mutant == "M36_SUSPEND_SEND_CFG_IRQ_IMMEDIATELY":
                                cfg_bytes = new_bytes
                                cfg_gen = new_gen
                                deliver_cfg_irq()
                            else:
                                pending_cfg = (new_bytes, new_gen)
                                def_cfg = True
                            outs.append("OK")
                    else:
                        if off + len(bs) > len(cfg_bytes):
                            outs.append("E:CFG_OOB")
                        else:
                            for i, b in enumerate(bs):
                                cfg_bytes[off + i] = b
                            if mutant != "M24_CONFIG_UPDATE_NO_GEN_BUMP":
                                cfg_gen += 1
                            if is_device_live(status, mutant):
                                deliver_cfg_irq()
                            outs.append("OK")
                elif tag == "NR" and len(sp) == 1:
                    was_ok = bool(status & STATUS_DRIVER_OK)
                    status |= STATUS_NEEDS_RESET
                    susp_trans = "NONE"
                    def_cfg = False
                    pending_cfg = None
                    if was_ok:
                        deliver_cfg_irq()
                    outs.append("OK")
                elif tag == "CQR" and len(sp) == 2:
                    qi = parse_int(sp[1], U64_MOD)
                    if (not can_reset_queue_status(status)) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                        outs.append("E:QCFG_DISALLOWED")
                    else:
                        q = lookup_pci_q(qi)
                        if q is not None and q.resetting:
                            q.size = q.max_size
                            q.desc_lo = q.desc_hi = q.drv_lo = q.drv_hi = q.dev_lo = q.dev_hi = 0
                            q.enabled = False
                            q.resetting = False
                            active_queues.pop(qi, None)
                            outs.append("OK")
                        else:
                            outs.append("E:BAD_QSEL")
                elif tag == "CS" and len(sp) == 2:
                    bs = sp[1].strip()
                    if bs not in ("0", "1"):
                        return "ERR|RANGE" if bs.isdigit() else "ERR|PARSE"
                    ok_b = bs == "1"
                    if susp_trans == "SUSPENDING" and status == STATUS_SUSPENDING:
                        if ok_b:
                            if (
                                has_bridged
                                and (not bridged_suspend_drain_ready(active_queues, lookup_pci_q))
                                and mutant != "M38_SUSPEND_SKIP_DRAIN_CHECK"
                            ):
                                outs.append("E:SUSPEND_DRAIN_INCOMPLETE")
                            else:
                                status = STATUS_SUSPENDED
                                susp_trans = "NONE"
                                outs.append("OK")
                        else:
                            status |= STATUS_NEEDS_RESET
                            susp_trans = "NONE"
                            def_cfg = False
                            pending_cfg = None
                            deliver_cfg_irq()
                            outs.append("OK")
                    else:
                        outs.append("E:SUSPEND_NOT_PENDING")
                elif tag == "CR" and len(sp) == 2:
                    bs = sp[1].strip()
                    if bs not in ("0", "1"):
                        return "ERR|RANGE" if bs.isdigit() else "ERR|PARSE"
                    ok_b = bs == "1"
                    if susp_trans == "RESUMING" and status == STATUS_SUSPENDING:
                        if ok_b:
                            status = 15
                            if pending_cfg is not None:
                                cfg_bytes, cfg_gen = pending_cfg
                                pending_cfg = None
                            susp_trans = "NONE"
                            if def_cfg and mutant != "M37_RESUME_DROP_DEFERRED_CFG_IRQ":
                                deliver_cfg_irq()
                            def_cfg = False
                        else:
                            status |= STATUS_NEEDS_RESET
                            susp_trans = "NONE"
                            def_cfg = False
                            pending_cfg = None
                            deliver_cfg_irq()
                        outs.append("OK")
                    else:
                        outs.append("E:SUSPEND_NOT_PENDING")
                elif tag in ("BS", "BP"):
                    outs.append(
                        eval_bridged_step_ref(
                            sp,
                            status,
                            susp_trans,
                            lookup_pci_q,
                            active_queues,
                            ram,
                            deliver_q_irq,
                            lambda qslot: (not msix_en) or (qslot.msix != VIRTIO_MSI_NO_VECTOR),
                            signal_pci_needs_reset,
                            lambda: (not msix_en) or (cfg_msix != VIRTIO_MSI_NO_VECTOR),
                            mutant,
                        )
                    )
                else:
                    return "ERR|PARSE"
            q_str = (
                ",".join(
                    f"{q.size}:{int(q.enabled)}:{int(q.resetting)}:{hex(q.desc_addr)}:{hex(q.drv_addr)}:{hex(q.dev_addr)}:{q.msix}"
                    for q in queues
                )
                if queues
                else "-"
            )
            msix_s = ",".join(str(x) for x in msix_log) if msix_log else "-"
            out_s = ",".join(outs) if outs else "-"
            return f"RES|{status}|{hex(driver_feats)}|{int(locked)}|{int(activated)}|{isr}|{cfg_gen % 256}|{cfg_msix}|{q_str}|{msix_s}|{out_s}"

        if op == "TRANSPORT_MMIO_TRACE":
            if len(args) not in (4, 5):
                return "ERR|PARSE"
            offered = parse_int(args[0], FEATURE_MASK_LIMIT)
            max_sizes = parse_max_sizes(args[1])
            ram = parse_ram(args[2])
            steps_raw = args[3].strip()
            dev_id = 1
            shm_regions: List[Tuple[int, int]] = []
            if len(args) == 5:
                ep = args[4].strip().split("@")
                if len(ep) == 1:
                    dev_id = parse_int(ep[0], U32_MOD)
                elif len(ep) == 2:
                    dev_id = parse_int(ep[0], U32_MOD)
                    shm_regions = parse_ram(ep[1])
                else:
                    return "ERR|PARSE"
            steps = [] if steps_raw in ("", "-", "NONE") else steps_raw.split(";")
            has_bridged = any(s.strip().split(":", 1)[0] in ("BS", "BP") for s in steps)

            def mk_queues() -> List[QueueSlot]:
                return [
                    QueueSlot(max_size=m, size=0, notify_off=i, notif_data=i)
                    for i, m in enumerate(max_sizes)
                ]

            status = 0
            df_sel = 0
            df_sel_w = False
            gf_sel = 0
            gf_sel_w = False
            driver_feats = 0
            locked = False
            int_st = 0
            cfg_bytes = [0] * 64
            cfg_gen = 0
            pending_cfg: Optional[Tuple[List[int], int]] = None
            q_sel = 0
            shm_sel = 0
            queues = mk_queues()
            active_queues = {}
            activated = False
            susp_trans = "NONE"
            def_cfg = False
            outs = []

            def lookup_mmio_q(qi: int) -> Optional[QueueSlot]:
                return queues[qi] if 0 <= qi < len(queues) else None

            def deliver_mmio_used_irq(_qi: int) -> None:
                nonlocal int_st
                int_st |= MMIO_INT_USED

            def signal_mmio_needs_reset() -> None:
                nonlocal status, int_st, susp_trans, def_cfg, pending_cfg
                if status & STATUS_DRIVER_OK:
                    int_st |= MMIO_INT_CFG
                status |= STATUS_NEEDS_RESET
                susp_trans = "NONE"
                def_cfg = False
                pending_cfg = None

            def write_addr(field_name: str, w32: int) -> None:
                if q_sel >= len(queues):
                    outs.append("E:BAD_QSEL")
                    return
                q = queues[q_sel]
                if q.enabled:
                    outs.append("E:Q_ALREADY_READY")
                    return
                if not q.can_mutate(status, driver_feats):
                    outs.append("E:QCFG_DISALLOWED")
                    return
                setattr(q, field_name, w32)
                active_queues.pop(q_sel, None)
                outs.append("OK")

            for st_tok in steps:
                sp = st_tok.strip().split(":")
                tag = sp[0]
                if tag == "R" and len(sp) == 3:
                    off = parse_int(sp[1], U64_MOD)
                    w = parse_int(sp[2], U64_MOD)
                    if dev_id == 0:
                        if off in (0x000, 0x004, 0x008):
                            if w != 4:
                                outs.append("E:BAD_WIDTH_OR_ALIGN")
                            elif off == 0x000:
                                outs.append(f"R:{MMIO_MAGIC}")
                            elif off == 0x004:
                                outs.append(f"R:{MMIO_VER}")
                            else:
                                outs.append("R:0")
                        else:
                            outs.append("E:PLACEHOLDER_DEVICE")
                    elif off >= 0x100:
                        if status & STATUS_FAILED:
                            outs.append("E:CFG_DISALLOWED")
                        elif w not in (1, 2, 4) or ((off - 0x100) % w != 0) or (off - 0x100) + w > len(cfg_bytes):
                            outs.append("E:CFG_OOB")
                        else:
                            val = sum(cfg_bytes[(off - 0x100) + i] << (8 * i) for i in range(w))
                            outs.append(f"R:{val}")
                    elif w != 4 or off % 4 != 0:
                        outs.append("E:BAD_WIDTH_OR_ALIGN")
                    else:
                        sel_q = queues[q_sel] if q_sel < len(queues) else None
                        if off == 0x000:
                            outs.append(f"R:{MMIO_MAGIC}")
                        elif off == 0x004:
                            outs.append(f"R:{MMIO_VER}")
                        elif off == 0x008:
                            outs.append(f"R:{dev_id}")
                        elif off == 0x00C:
                            outs.append("R:0")
                        elif off == 0x010:
                            outs.append(f"R:{feature_word(offered, df_sel)}")
                        elif off == 0x034:
                            outs.append(f"R:{sel_q.max_size if sel_q else 0}")
                        elif off == 0x044:
                            outs.append(f"R:{(1 if sel_q.enabled else 0) if sel_q else 0}")
                        elif off == 0x060:
                            outs.append(f"R:{int_st}")
                        elif off == 0x070:
                            outs.append(f"R:{status}")
                        elif off in (0x0B0, 0x0B4, 0x0B8, 0x0BC):
                            if shm_sel >= len(shm_regions):
                                sentinel = 0 if mutant == "M27_MMIO_SHM_WRONG_SENTINEL" else 0xFFFFFFFF
                                outs.append(f"R:{sentinel}")
                            else:
                                s_base, s_len = shm_regions[shm_sel]
                                if off == 0x0B0:
                                    outs.append(f"R:{s_len % U32_MOD}")
                                elif off == 0x0B4:
                                    outs.append(f"R:{(s_len >> 32) % U32_MOD}")
                                elif off == 0x0B8:
                                    outs.append(f"R:{s_base % U32_MOD}")
                                else:
                                    outs.append(f"R:{(s_base >> 32) % U32_MOD}")
                        elif off == 0x0C0:
                            if has_bit(driver_feats, F_RING_RESET) and locked:
                                outs.append(f"R:{(1 if sel_q.resetting else 0) if sel_q else 0}")
                            else:
                                outs.append("E:RING_RESET_UNNEGOTIATED")
                        elif off == 0x0FC:
                            outs.append(f"R:{cfg_gen % U32_MOD}")
                        elif off in (
                            0x014, 0x020, 0x024, 0x030, 0x038, 0x050, 0x064,
                            0x080, 0x084, 0x090, 0x094, 0x0A0, 0x0A4, 0x0AC,
                        ):
                            outs.append("E:READ_WRITE_ONLY")
                        else:
                            outs.append("E:UNKNOWN_REG")
                elif tag == "W" and len(sp) == 4:
                    off = parse_int(sp[1], U64_MOD)
                    w = parse_int(sp[2], U64_MOD)
                    v = parse_int(sp[3], U64_MOD)
                    if dev_id == 0 and mutant != "M26_MMIO_PLACEHOLDER_ALLOW_WRITE":
                        outs.append("E:PLACEHOLDER_DEVICE")
                    elif off >= 0x100:
                        if not can_write_config_space(status, mutant):
                            outs.append("E:CFG_DISALLOWED")
                        elif w not in (1, 2, 4) or ((off - 0x100) % w != 0) or (off - 0x100) + w > len(cfg_bytes):
                            outs.append("E:CFG_OOB")
                        else:
                            for i in range(w):
                                cfg_bytes[(off - 0x100) + i] = (v >> (8 * i)) & 0xFF
                            outs.append("OK")
                    elif w != 4 or off % 4 != 0:
                        outs.append("E:BAD_WIDTH_OR_ALIGN")
                    else:
                        w32 = v % U32_MOD
                        if off in (
                            0x000, 0x004, 0x008, 0x00C, 0x010, 0x034, 0x060,
                            0x0B0, 0x0B4, 0x0B8, 0x0BC, 0x0FC,
                        ):
                            outs.append("E:WRITE_READ_ONLY")
                        elif off == 0x014:
                            if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                                outs.append("E:CFG_DISALLOWED")
                            else:
                                df_sel = w32
                                df_sel_w = True
                                outs.append("OK")
                        elif off == 0x020:
                            can_w = (
                                bool(status & STATUS_DRIVER)
                                and not bool(status & STATUS_FEATURES_OK)
                                and not bool(status & STATUS_DRIVER_OK)
                                and not bool(status & STATUS_SUSPEND)
                                and not bool(status & STATUS_FAILED)
                                and not bool(status & STATUS_NEEDS_RESET)
                            )
                            if not can_w or locked:
                                outs.append("E:FEAT_WRITE_DISALLOWED")
                            else:
                                driver_feats = write_feature_word(driver_feats, gf_sel, w32)
                                outs.append("OK")
                        elif off == 0x024:
                            if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                                outs.append("E:CFG_DISALLOWED")
                            else:
                                gf_sel = w32
                                gf_sel_w = True
                                outs.append("OK")
                        elif off == 0x030:
                            if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                                outs.append("E:CFG_DISALLOWED")
                            else:
                                q_sel = (w32 & 0xFFFF) if mutant == "M21_MMIO_TRUNCATE_QUEUE_SEL" else w32
                                outs.append("OK")
                        elif off == 0x038:
                            if q_sel >= len(queues):
                                outs.append("E:BAD_QSEL")
                            else:
                                q = queues[q_sel]
                                sz = (w32 & 0xFFFF) if mutant == "M20_MMIO_TRUNCATE_QUEUE_SIZE" else w32
                                if q.enabled:
                                    outs.append("E:Q_ALREADY_READY")
                                elif not q.can_mutate(status, driver_feats):
                                    outs.append("E:QCFG_DISALLOWED")
                                elif not q.size_valid(driver_feats, sz):
                                    outs.append("E:BAD_QSIZE")
                                else:
                                    q.size = sz
                                    active_queues.pop(q_sel, None)
                                    outs.append("OK")
                        elif off == 0x044:
                            if q_sel >= len(queues):
                                outs.append("E:BAD_QSEL")
                            else:
                                q = queues[q_sel]
                                if w32 == 0:
                                    if (
                                        q.max_size == 0
                                        or q.resetting
                                        or not bool(status & STATUS_FEATURES_OK)
                                        or bool(status & STATUS_SUSPEND)
                                        or bool(status & STATUS_FAILED)
                                        or bool(status & STATUS_NEEDS_RESET)
                                    ):
                                        outs.append("E:QCFG_DISALLOWED")
                                    else:
                                        q.enabled = False
                                        outs.append("OK")
                                elif w32 == 1:
                                    if q.enabled:
                                        outs.append("E:Q_ALREADY_READY")
                                    elif not q.can_mutate(status, driver_feats):
                                        outs.append("E:QCFG_DISALLOWED")
                                    elif not (
                                        q.size_valid(driver_feats, q.size)
                                        and layout_wf(
                                            q.size, q.desc_addr, q.drv_addr, q.dev_addr, driver_feats, ram, mutant
                                        )
                                    ):
                                        outs.append("E:BAD_QLAYOUT")
                                    else:
                                        q.enabled = True
                                        q.resetting = False
                                        ex = active_queues.get(q_sel)
                                        if ex is None or not bridged_cfg_matches(ex, q, driver_feats):
                                            active_queues[q_sel] = mk_bridged_active_queue(q, driver_feats)
                                        outs.append("OK")
                                else:
                                    outs.append("E:BAD_QREADY_VAL")
                        elif off == 0x050:
                            live = is_device_live(status, mutant)
                            if not live:
                                outs.append("E:NOTIFY_BEFORE_DRIVER_OK")
                            else:
                                nd = has_bit(driver_feats, F_NOTIFICATION_DATA)
                                vq = (w32 % U16_MOD) if nd else w32
                                if (
                                    (nd or (w32 >> 16) == 0)
                                    and vq < len(queues)
                                    and queues[vq].max_size > 0
                                    and queues[vq].enabled
                                    and not queues[vq].resetting
                                ):
                                    if has_bridged:
                                        aq = active_queues.get(vq)
                                        if aq is None:
                                            k_out_m: Optional[str] = "B_INVALID"
                                        elif not aq.is_packed:
                                            av_idx = ((w32 >> 16) % U16_MOD) if nd else aq.next_avail
                                            k_out_m = eval_bridged_step_ref(
                                                ["BS", str(vq), "K", str(av_idx)],
                                                status,
                                                susp_trans,
                                                lookup_mmio_q,
                                                active_queues,
                                                ram,
                                                deliver_mmio_used_irq,
                                                lambda _qslot: True,
                                                signal_mmio_needs_reset,
                                                lambda: True,
                                                mutant,
                                            )
                                        else:
                                            noff = ((w32 >> 16) & 0x7FFF) if nd else aq.used_idx
                                            nwrap = (
                                                ("1" if ((w32 >> 31) & 1) else "0")
                                                if nd
                                                else ("1" if aq.used_wrap else "0")
                                            )
                                            k_out_m = eval_bridged_step_ref(
                                                ["BP", str(vq), "K", str(noff), nwrap],
                                                status,
                                                susp_trans,
                                                lookup_mmio_q,
                                                active_queues,
                                                ram,
                                                deliver_mmio_used_irq,
                                                lambda _qslot: True,
                                                signal_mmio_needs_reset,
                                                lambda: True,
                                                mutant,
                                            )
                                        outs.append(fmt_transport_kick_outcome("OK", k_out_m))
                                    else:
                                        outs.append("OK")
                                else:
                                    outs.append("E:NOTIFY_INACTIVE_Q")
                        elif off == 0x064:
                            if mutant != "M22_MMIO_INT_ACK_ALLOW_UNDEF" and (w32 & MMIO_INT_KNOWN) != w32:
                                outs.append("E:BAD_INT_ACK")
                            else:
                                int_st = int_st & (MMIO_INT_KNOWN ^ (w32 & MMIO_INT_KNOWN))
                                outs.append("OK")
                        elif off == 0x070:
                            st_val = (w32 & 0xFF) if mutant == "M20B_MMIO_TRUNCATE_STATUS" else w32
                            acc = features_acceptable("mmio", offered, driver_feats, mutant)
                            susp_neg = locked and has_bit(driver_feats, F_SUSPEND)
                            stag, nxt, err = validate_status(status, st_val, acc, mutant, suspend_negotiated=susp_neg)
                            if stag == "RESET":
                                status = 0
                                df_sel = 0
                                df_sel_w = False
                                gf_sel = 0
                                gf_sel_w = False
                                driver_feats = 0
                                locked = False
                                int_st = 0
                                q_sel = 0
                                shm_sel = 0
                                queues = mk_queues()
                                active_queues = {}
                                activated = False
                                susp_trans = "NONE"
                                def_cfg = False
                                pending_cfg = None
                                outs.append("OK")
                            elif stag == "ADV":
                                assert nxt is not None
                                status = nxt
                                if status & STATUS_FEATURES_OK:
                                    locked = True
                                if status & STATUS_DRIVER_OK:
                                    activated = True
                                susp_trans = "NONE"
                                outs.append("OK")
                            elif stag == "SUSP_REQ":
                                assert nxt is not None
                                status = nxt
                                susp_trans = "SUSPENDING"
                                outs.append("OK")
                            elif stag == "RES_REQ":
                                assert nxt is not None
                                status = nxt
                                susp_trans = "RESUMING"
                                outs.append("OK")
                            elif stag == "FAILED":
                                assert nxt is not None
                                status = nxt
                                susp_trans = "NONE"
                                def_cfg = False
                                pending_cfg = None
                                outs.append("OK")
                            elif stag == "FOK_REJ":
                                outs.append("FOK_REJ")
                            else:
                                outs.append(f"E:{err}")
                        elif off == 0x080:
                            write_addr("desc_lo", w32)
                        elif off == 0x084:
                            write_addr("desc_hi", w32)
                        elif off == 0x090:
                            write_addr("drv_lo", w32)
                        elif off == 0x094:
                            write_addr("drv_hi", w32)
                        elif off == 0x0A0:
                            write_addr("dev_lo", w32)
                        elif off == 0x0A4:
                            write_addr("dev_hi", w32)
                        elif off == 0x0AC:
                            if bool(status & STATUS_SUSPEND) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                                outs.append("E:CFG_DISALLOWED")
                            else:
                                shm_sel = w32
                                outs.append("OK")
                        elif off == 0x0C0:
                            if not has_bit(driver_feats, F_RING_RESET) or not locked:
                                outs.append("E:RING_RESET_UNNEGOTIATED")
                            elif w32 != 1:
                                outs.append("E:BAD_QRESET_VAL")
                            elif (not can_reset_queue_status(status)) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                                outs.append("E:QCFG_DISALLOWED")
                            elif q_sel >= len(queues) or queues[q_sel].max_size == 0:
                                outs.append("E:BAD_QSEL")
                            else:
                                queues[q_sel].resetting = True
                                outs.append("OK")
                        else:
                            outs.append("E:UNKNOWN_REG")
                elif tag == "SU" and len(sp) == 2:
                    qi = parse_int(sp[1], U64_MOD)
                    live = is_device_live(status, mutant) or is_suspending_drain(status, susp_trans)
                    if not live:
                        outs.append("E:NOTIFY_BEFORE_DRIVER_OK")
                    elif qi < len(queues) and queues[qi].enabled and not queues[qi].resetting:
                        int_st |= MMIO_INT_USED
                        outs.append("OK")
                    else:
                        outs.append("E:NOTIFY_INACTIVE_Q")
                elif tag == "UC" and len(sp) == 3:
                    off = parse_int(sp[1], U64_MOD)
                    hs = sp[2].strip()
                    bs = [] if hs in ("", "-", "NONE") else list(bytes.fromhex(hs))
                    if dev_id == 0:
                        outs.append("E:PLACEHOLDER_DEVICE")
                    elif is_cfg_change_deferred(status, susp_trans, mutant):
                        base_bytes, base_gen = pending_cfg if pending_cfg is not None else (list(cfg_bytes), cfg_gen)
                        if off + len(bs) > len(base_bytes):
                            outs.append("E:CFG_OOB")
                        else:
                            new_bytes = list(base_bytes)
                            for i, b in enumerate(bs):
                                new_bytes[off + i] = b
                            new_gen = base_gen + (0 if mutant == "M24_CONFIG_UPDATE_NO_GEN_BUMP" else 1)
                            if mutant == "M36_SUSPEND_SEND_CFG_IRQ_IMMEDIATELY":
                                cfg_bytes = new_bytes
                                cfg_gen = new_gen
                                int_st |= MMIO_INT_CFG
                            else:
                                pending_cfg = (new_bytes, new_gen)
                                def_cfg = True
                            outs.append("OK")
                    else:
                        if off + len(bs) > len(cfg_bytes):
                            outs.append("E:CFG_OOB")
                        else:
                            for i, b in enumerate(bs):
                                cfg_bytes[off + i] = b
                            if mutant != "M24_CONFIG_UPDATE_NO_GEN_BUMP":
                                cfg_gen += 1
                            if is_device_live(status, mutant):
                                int_st |= MMIO_INT_CFG
                            outs.append("OK")
                elif tag == "NR" and len(sp) == 1:
                    if status & STATUS_DRIVER_OK:
                        int_st |= MMIO_INT_CFG
                    status |= STATUS_NEEDS_RESET
                    susp_trans = "NONE"
                    def_cfg = False
                    pending_cfg = None
                    outs.append("OK")
                elif tag == "CQR" and len(sp) == 2:
                    qi = parse_int(sp[1], U64_MOD)
                    if (not can_reset_queue_status(status)) and mutant != "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET":
                        outs.append("E:QCFG_DISALLOWED")
                    elif qi < len(queues) and queues[qi].resetting:
                        q = queues[qi]
                        q.size = 0
                        q.desc_lo = q.desc_hi = q.drv_lo = q.drv_hi = q.dev_lo = q.dev_hi = 0
                        q.enabled = False
                        q.resetting = False
                        active_queues.pop(qi, None)
                        outs.append("OK")
                    else:
                        outs.append("E:BAD_QSEL")
                elif tag == "CS" and len(sp) == 2:
                    bs = sp[1].strip()
                    if bs not in ("0", "1"):
                        return "ERR|RANGE" if bs.isdigit() else "ERR|PARSE"
                    ok_b = bs == "1"
                    if susp_trans == "SUSPENDING" and status == STATUS_SUSPENDING:
                        if ok_b:
                            if (
                                has_bridged
                                and (not bridged_suspend_drain_ready(active_queues, lookup_mmio_q))
                                and mutant != "M38_SUSPEND_SKIP_DRAIN_CHECK"
                            ):
                                outs.append("E:SUSPEND_DRAIN_INCOMPLETE")
                            else:
                                status = STATUS_SUSPENDED
                                susp_trans = "NONE"
                                outs.append("OK")
                        else:
                            status |= STATUS_NEEDS_RESET
                            int_st |= MMIO_INT_CFG
                            susp_trans = "NONE"
                            def_cfg = False
                            pending_cfg = None
                            outs.append("OK")
                    else:
                        outs.append("E:SUSPEND_NOT_PENDING")
                elif tag == "CR" and len(sp) == 2:
                    bs = sp[1].strip()
                    if bs not in ("0", "1"):
                        return "ERR|RANGE" if bs.isdigit() else "ERR|PARSE"
                    ok_b = bs == "1"
                    if susp_trans == "RESUMING" and status == STATUS_SUSPENDING:
                        if ok_b:
                            status = 15
                            if pending_cfg is not None:
                                cfg_bytes, cfg_gen = pending_cfg
                                pending_cfg = None
                            if def_cfg and mutant != "M37_RESUME_DROP_DEFERRED_CFG_IRQ":
                                int_st |= MMIO_INT_CFG
                            susp_trans = "NONE"
                            def_cfg = False
                        else:
                            status |= STATUS_NEEDS_RESET
                            int_st |= MMIO_INT_CFG
                            susp_trans = "NONE"
                            def_cfg = False
                            pending_cfg = None
                        outs.append("OK")
                    else:
                        outs.append("E:SUSPEND_NOT_PENDING")
                elif tag == "PROBE" and len(sp) == 4:
                    mag = parse_int(sp[1], U32_MOD)
                    ver = parse_int(sp[2], U32_MOD)
                    did = parse_int(sp[3], U32_MOD)
                    if mag != MMIO_MAGIC:
                        outs.append("PROBE_BAD_MAGIC")
                    elif ver != MMIO_VER:
                        outs.append("PROBE_BAD_VERSION")
                    elif did == 0:
                        outs.append("PROBE_PLACEHOLDER")
                    else:
                        outs.append(f"PROBE_OK:{did}")
                elif tag == "DCHK" and len(sp) == 4:
                    rw = sp[1].strip()
                    if rw not in ("R", "W"):
                        return "ERR|PARSE"
                    is_w = rw == "W"
                    off = parse_int(sp[2], U64_MOD)
                    w = parse_int(sp[3], U64_MOD)
                    if dev_id == 0:
                        ok = (not is_w) and (off in (0x000, 0x004, 0x008)) and w == 4
                    elif off >= 0x100:
                        ok = (w in (1, 2, 4)) and (off % w == 0) and ((off - 0x100) + w <= len(cfg_bytes)) and (
                            can_write_config_space(status, mutant)
                            if is_w
                            else (not bool(status & STATUS_FAILED))
                        )
                    elif w != 4 or off % 4 != 0:
                        ok = False
                    else:
                        sel_ok = (df_sel_w if (not is_w and off == 0x010) else True) and (
                            gf_sel_w if (is_w and off == 0x020) else True
                        )
                        if is_w:
                            if off in (0x070, 0x064):
                                dir_ok = True
                            elif bool(status & STATUS_SUSPEND):
                                dir_ok = False
                            elif off == 0x0C0:
                                dir_ok = (
                                    can_reset_queue_status(status)
                                    and has_bit(driver_feats, F_RING_RESET)
                                    and locked
                                )
                            else:
                                dir_ok = off in (
                                    0x014, 0x020, 0x024, 0x030, 0x038, 0x044, 0x050,
                                    0x080, 0x084, 0x090, 0x094, 0x0A0, 0x0A4, 0x0AC,
                                )
                        else:
                            if off == 0x0C0:
                                dir_ok = has_bit(driver_feats, F_RING_RESET) and locked
                            else:
                                dir_ok = off in (
                                    0x000, 0x004, 0x008, 0x00C, 0x010, 0x034, 0x044, 0x060,
                                    0x070, 0x0B0, 0x0B4, 0x0B8, 0x0BC, 0x0FC,
                                )
                        ok = dir_ok and sel_ok
                    outs.append(f"DCHK:{1 if ok else 0}")
                elif tag in ("BS", "BP"):
                    outs.append(
                        eval_bridged_step_ref(
                            sp,
                            status,
                            susp_trans,
                            lookup_mmio_q,
                            active_queues,
                            ram,
                            deliver_mmio_used_irq,
                            lambda _qslot: True,
                            signal_mmio_needs_reset,
                            lambda: True,
                            mutant,
                        )
                    )
                else:
                    return "ERR|PARSE"
            q_str = (
                ",".join(
                    f"{q.size}:{int(q.enabled)}:{int(q.resetting)}:{hex(q.desc_addr)}:{hex(q.drv_addr)}:{hex(q.dev_addr)}"
                    for q in queues
                )
                if queues
                else "-"
            )
            out_s = ",".join(outs) if outs else "-"
            return f"RES|{status}|{hex(driver_feats)}|{int(locked)}|{int(activated)}|{int_st}|{cfg_gen % U32_MOD}|{q_sel}|{q_str}|{out_s}"

        if op == "TRANSPORT_FEATURE_NEGOTIATE":
            if len(args) != 5:
                return "ERR|PARSE"
            kind = args[0].strip()
            if kind not in ("pci", "mmio"):
                return "ERR|PARSE"
            sr_s = args[1].strip()
            if sr_s == "0":
                sriov_cap = False
            elif sr_s == "1":
                sriov_cap = True
            elif sr_s.isdigit():
                return "ERR|RANGE"
            else:
                return "ERR|PARSE"
            deps_s = args[2].strip()
            deps: List[Tuple[int, int]] = []
            if deps_s not in ("", "-", "NONE"):
                for item in deps_s.split(";"):
                    dp = item.strip().split(":")
                    if len(dp) != 2:
                        return "ERR|PARSE"
                    deps.append((parse_int(dp[0], 128), parse_int(dp[1], 128)))
            offered = parse_int(args[3], 1 << 160)
            accepted = parse_int(args[4], 1 << 160)
            allowed = allowed_features_mask(kind, mutant, sriov_cap=sriov_cap)
            dev_ok = has_bit(offered, F_VERSION_1) and ((offered & allowed) == offered) and deps_satisfied(offered, deps)
            ver_ok = True if mutant == "M04_SKIP_VERSION_1_CHECK" else has_bit(accepted, F_VERSION_1)
            sub_ok = True if mutant == "M05_ALLOW_UNOFFERED_FEATURE" else ((accepted & offered) == accepted)
            drv_ok = ver_ok and sub_ok and ((accepted & allowed) == accepted) and deps_satisfied(accepted, deps)
            both_ok = dev_ok and drv_ok
            vq_s = ":".join(
                str(int(has_bit(accepted, b))) for b in (F_INDIRECT, F_EVENT_IDX, F_RING_PACKED, F_IN_ORDER)
            )
            tr_s = ":".join(
                str(int(has_bit(accepted, b)))
                for b in (F_NOTIFICATION_DATA, F_NOTIF_CONFIG_DATA, F_RING_RESET, F_ADMIN_VQ)
            )
            return f"RES|{int(dev_ok)}|{int(drv_ok)}|{int(both_ok)}|{vq_s}|{tr_s}"

        if op == "TRANSPORT_NOTIFY_DECODE":
            if len(args) != 8:
                return "ERR|PARSE"
            kind = args[0].strip()
            if kind not in ("pci", "mmio"):
                return "ERR|PARSE"
            bools = []
            for bs in args[1:4]:
                t = bs.strip()
                if t == "0":
                    bools.append(False)
                elif t == "1":
                    bools.append(True)
                elif t.isdigit():
                    return "ERR|RANGE"
                else:
                    return "ERR|PARSE"
            nd, ncd, pk = bools
            vq_idx = parse_int(args[4], U16_MOD)
            q_cfg = parse_int(args[5], U16_MOD)
            wb = parse_int(args[6], 256)
            raw = parse_int(args[7], U32_MOD)
            exp_w = (4 if nd else 2) if kind == "pci" else 4
            if kind == "mmio" and ncd and mutant != "M28_NOTIFY_ALLOW_MMIO_NOTIF_CFG":
                return "RES|ERR|NOTIF_CFG_DATA_UNSUPPORTED_ON_MMIO"
            if wb != exp_w:
                return f"RES|ERR|INVALID_WIDTH:{wb}"
            if (not nd) and (raw >> 16) != 0:
                return "RES|ERR|HIGH_BITS_NONZERO"
            exp_tok = (q_cfg if ncd else vq_idx) % U16_MOD
            act_tok = raw % U16_MOD
            if act_tok != exp_tok:
                return f"RES|ERR|TOKEN_MISMATCH:{exp_tok}:{act_tok}"
            if not nd:
                return f"RES|OK|VQ_ONLY|{act_tok}"
            if not pk:
                return f"RES|OK|SPLIT_DATA|{act_tok}|{(raw >> 16) % U16_MOD}"
            return f"RES|OK|PACKED_DATA|{act_tok}|{(raw >> 16) & 0x7FFF}|{(raw >> 31) & 1}"

        if op == "TRANSPORT_CONFIG_TRACE":
            if len(args) != 3:
                return "ERR|PARSE"
            kind = args[0].strip()
            if kind not in ("pci", "mmio"):
                return "ERR|PARSE"
            init_h = args[1].strip()
            if init_h in ("", "-", "NONE"):
                cbytes: List[int] = []
            else:
                if len(init_h) % 2 != 0:
                    return "ERR|PARSE"
                try:
                    cbytes = list(bytes.fromhex(init_h))
                except ValueError:
                    return "ERR|PARSE"
            cgen = 0
            steps_raw = args[2].strip()
            steps = [] if steps_raw in ("", "-", "NONE") else steps_raw.split(";")
            outs = []

            def exp_gen(g: int) -> int:
                if kind == "pci" and mutant != "M29_CONFIG_PCI_NO_256_WRAP":
                    return g % 256
                return g % U32_MOD

            def rd_le(bs: List[int], off: int, w: int) -> Optional[int]:
                if w not in (1, 2, 4) or off % w != 0 or off + w > len(bs):
                    return None
                return sum(bs[off + i] << (8 * i) for i in range(w))

            for st_tok in steps:
                sp = st_tok.strip().split(":")
                tag = sp[0]
                if tag == "R" and len(sp) == 3:
                    v = rd_le(cbytes, parse_int(sp[1], U64_MOD), parse_int(sp[2], U64_MOD))
                    outs.append(f"R:{v}" if v is not None else "E:CFG_OOB")
                elif tag == "W" and len(sp) == 4:
                    off, w, val = parse_int(sp[1], U64_MOD), parse_int(sp[2], U64_MOD), parse_int(sp[3], U64_MOD)
                    if w not in (1, 2, 4) or off % w != 0 or off + w > len(cbytes):
                        outs.append("E:CFG_OOB")
                    else:
                        for i in range(w):
                            cbytes[off + i] = (val >> (8 * i)) & 0xFF
                        outs.append("OK")
                elif tag == "UC" and len(sp) == 3:
                    off = parse_int(sp[1], U64_MOD)
                    hs = sp[2].strip()
                    nbs = [] if hs in ("", "-", "NONE") else list(bytes.fromhex(hs))
                    if off + len(nbs) > len(cbytes):
                        outs.append("E:CFG_OOB")
                    else:
                        for i, b in enumerate(nbs):
                            cbytes[off + i] = b
                        cgen += 1
                        outs.append(f"UC:{exp_gen(cgen)}")
                elif tag == "BUMP" and len(sp) == 2:
                    cnt = parse_int(sp[1], 1_000_001)
                    cgen += cnt
                    outs.append(f"GEN:{exp_gen(cgen)}")
                elif tag == "GEN" and len(sp) == 1:
                    outs.append(f"GEN:{exp_gen(cgen)}")
                elif tag == "SNAP64" and len(sp) == 4:
                    off = parse_int(sp[1], U64_MOD)
                    fuel = parse_int(sp[2], 65)
                    ms = sp[3].strip()
                    muts: List[Tuple[int, int, List[int]]] = []
                    if ms not in ("", "-", "NONE"):
                        for it in ms.split(","):
                            eq = it.strip().split("=")
                            if len(eq) != 2:
                                return "ERR|PARSE"
                            st_i = parse_int(eq[0], 1025)
                            at = eq[1].split("@")
                            if len(at) != 2:
                                return "ERR|PARSE"
                            moff = parse_int(at[0], U64_MOD)
                            mbs = [] if at[1].strip() in ("", "-", "NONE") else list(bytes.fromhex(at[1].strip()))
                            muts.append((st_i, moff, mbs))

                    def state_at(t: int) -> Tuple[List[int], int]:
                        bs = list(cbytes)
                        g = cgen
                        for st_i, moff, mbs in muts:
                            if st_i <= t and moff + len(mbs) <= len(bs):
                                for i, b in enumerate(mbs):
                                    bs[moff + i] = b
                                g += 1
                        return bs, g

                    t0 = 0
                    snap_res = "SNAP_FAIL"
                    for _ in range(fuel):
                        _, g_before = state_at(t0)
                        bs1, _ = state_at(t0 + 1)
                        bs2, _ = state_at(t0 + 2)
                        lo = rd_le(bs1, off, 4)
                        hi = rd_le(bs2, off + 4, 4)
                        if lo is None or hi is None:
                            break
                        t_after = t0 + 3
                        _, g_after = state_at(t_after)
                        if exp_gen(g_before) == exp_gen(g_after) or mutant == "M30_CONFIG_SNAP64_ACCEPT_TORN":
                            val64 = (lo % U32_MOD) + (hi % U32_MOD) * U32_MOD
                            snap_res = f"SNAP_OK:{hex(val64)}:{t0}:{t_after}"
                            break
                        t0 = t_after + 1
                    outs.append(snap_res)
                else:
                    return "ERR|PARSE"
            hb = bytes(cbytes).hex() if cbytes else "-"
            out_s = ",".join(outs) if outs else "-"
            return f"RES|{cgen}|{exp_gen(cgen)}|{hb}|{out_s}"

        return "ERR|UNKNOWN_CMD"
    except ValueError as e:
        return f"ERR|{e}"


def run_oracle_lines(lines: List[str]) -> List[str]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    cmd = [str(ORACLE_BIN)] if ORACLE_BIN.is_file() else ["lake", "exe", "lean_virtio_oracle"]
    proc = subprocess.run(
        cmd,
        cwd=str(SPEC_ROOT),
        env=env,
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    return [ln for ln in proc.stdout.splitlines() if ln.strip()]


ALL_MUTANTS = [
    "M01_SKIP_UNDEF_STATUS_BITS",
    "M02_ALLOW_DRIVER_NEEDS_RESET",
    "M03_ALLOW_CLEAR_STATUS_BIT",
    "M04_SKIP_VERSION_1_CHECK",
    "M05_ALLOW_UNOFFERED_FEATURE",
    "M06_MMIO_ALLOWS_PCI_ONLY_FEATURES",
    "M07_ALLOW_PROGRESS_AFTER_FAILED",
    "M08_ALLOW_PROGRESS_AFTER_NEEDS_RESET",
    "M09_ALLOW_SKIP_DRIVER_STEP",
    "M10_INCOMPLETE_RESET_KEEPS_FEATURES",
    "M11_ALLOW_FEATURE_WRITE_AFTER_LOCK",
    "M12_SKIP_LAYOUT_WF_ON_ENABLE",
    "M13_ALLOW_POST_ENABLE_ADDR_WRITE",
    "M14_ALLOW_POST_ENABLE_RESIZE",
    "M15_CORRUPT_HI_ADDR_SPLIT_WRITE",
    "M16_PCI_ALLOW_QUEUE_ENABLE_ZERO",
    "M17_ALLOW_QUEUE_RESET_WITHOUT_FEATURE",
    "M18_PCI_ISR_READ_NO_CLEAR",
    "M19_PCI_RESET_KEEPS_MSIX",
    "M20_MMIO_TRUNCATE_QUEUE_SIZE",
    "M20B_MMIO_TRUNCATE_STATUS",
    "M21_MMIO_TRUNCATE_QUEUE_SEL",
    "M22_MMIO_INT_ACK_ALLOW_UNDEF",
    "M23_NEEDS_RESET_NO_CFG_NOTIFY",
    "M24_CONFIG_UPDATE_NO_GEN_BUMP",
    "M25_PCI_SRIOV_IGNORE_CAP",
    "M26_MMIO_PLACEHOLDER_ALLOW_WRITE",
    "M27_MMIO_SHM_WRONG_SENTINEL",
    "M28_NOTIFY_ALLOW_MMIO_NOTIF_CFG",
    "M29_CONFIG_PCI_NO_256_WRAP",
    "M30_CONFIG_SNAP64_ACCEPT_TORN",
    "M31_BRIDGE_ALLOW_RAW_RESET",
    "M32_BRIDGE_SKIP_FAULT_PROPAGATION",
    "M33_ALLOW_SUSPEND_WITHOUT_FEATURE",
    "M34_SUSPEND_REMAINS_LIVE",
    "M35_SUSPEND_ALLOW_CONFIG_WRITE",
    "M36_SUSPEND_SEND_CFG_IRQ_IMMEDIATELY",
    "M37_RESUME_DROP_DEFERRED_CFG_IRQ",
    "M38_SUSPEND_SKIP_DRAIN_CHECK",
    "M39_SUSPENDING_DROP_DEFERRED_CFG",
    "M40_SUSPEND_ALLOW_SELECTOR_AND_QRESET",
]


EXTRA_SCENARIOS = [
    # High 64-bit split address assembly (non-zero high 32-bit word!)
    "TRANSPORT_PCI_TRACE|0x100000000|16|0x100000000,0x1000000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x18:2:8;WC:0x24:4:1;WC:0x20:4:0x1000;WC:0x2C:4:1;WC:0x28:4:0x2000;WC:0x34:4:1;WC:0x30:4:0x3000;WC:0x1C:2:1",
    # Same high 64-bit split address in reverse (Lo then Hi)
    "TRANSPORT_PCI_TRACE|0x100000000|16|0x100000000,0x1000000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1",
    # PCI queue_reset rejected without VIRTIO_F_RING_RESET
    "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x3A:2:1",
    # Undefined status bit on PCI (bit 5 = 32; bit 4 = 16 is SUSPEND in VIRTIO 1.4)
    "TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1;WS:33",
    # Pre-DRIVER_OK SUSPEND bit (bit 4 = 16) rejected as BAD_TRANS (§3.4.2)
    "TRANSPORT_LIFECYCLE|pci|0x80100000000|WS:1;WS:17",
    # DEVICE_NEEDS_RESET before DRIVER_OK does NOT set configChangePending
    "TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1;WS:3;NR",
    # DEVICE_NEEDS_RESET under DRIVER_OK sets configChangePending = 1
    "TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1;WS:3;WF:1:1;WS:11;WS:15;NR",
    # PCI notification with VIRTIO_F_NOTIFICATION_DATA (4-byte required; 2-byte rejected)
    "TRANSPORT_PCI_TRACE|0x4100000000|16|0,0x1000000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x41;WC:0x14:1:11;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;N:4:0;WC:0x14:1:15;N:2:0;N:4:0x80010000",
    # PCI read-only registers reject writes; invalid access widths rejected
    "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|WC:0x04:4:1;WC:0x12:2:1;WC:0x15:1:1;WC:0x1E:2:1;WC:0x14:4:1;RC:0x14:2",
    # PCI MSI-X out-of-range vector returns VIRTIO_MSI_NO_VECTOR
    "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|1|2|WC:0x10:2:5;RC:0x10:2;WC:0x10:2:1;RC:0x10:2;WC:0x1A:2:9;RC:0x1A:2",
    # PCI config space read allowed before FEATURES_OK, write rejected until FEATURES_OK
    "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|RDC:0:4;WDC:0:4:0x11223344;WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WDC:0:4:0x11223344;RDC:0:4",
    # MMIO Packed non-power-of-two queue activation + QueueReset lifecycle
    "TRANSPORT_MMIO_TRACE|0x10500000000|100|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x105;W:0x70:4:11;W:0x38:4:12;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x2010;W:0x44:4:1;W:0x70:4:15;W:0x50:4:0;W:0xC0:4:1;R:0xC0:4;W:0x50:4:0;CQR:0;R:0xC0:4",
    # MMIO overlapping rings rejected by Phase 1a layoutWF
    "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x1010;W:0xA0:4:0x3000;W:0x44:4:1",
    # MMIO QueueReady invalid values (2, 0x10001) rejected without truncation
    "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;W:0x44:4:2;W:0x44:4:0x10001",
    # MMIO split-ring non-power-of-two size rejected
    "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;W:0x38:4:12",
]


class TestTransportOracle(unittest.TestCase):
    def test_schema_opcodes_complete(self) -> None:
        src = SCHEMA_LEAN.read_text(encoding="utf-8")
        tags = set(re.findall(r'"(TRANSPORT_[A-Z0-9_]+)"', src))
        self.assertEqual(
            tags,
            {
                "TRANSPORT_LIFECYCLE",
                "TRANSPORT_PCI_TRACE",
                "TRANSPORT_MMIO_TRACE",
                "TRANSPORT_FEATURE_NEGOTIATE",
                "TRANSPORT_NOTIFY_DECODE",
                "TRANSPORT_CONFIG_TRACE",
            },
        )
        self.assertIn("theorem fromWireTag?_wireTag", src)

    def test_static_vectors_match_lean_oracle(self) -> None:
        doc = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        cmds = [v["command"] for v in doc["vectors"]]
        expected = [v["expected"] for v in doc["vectors"]]
        actual = run_oracle_lines(cmds)
        for v, got, exp in zip(doc["vectors"], actual, expected):
            self.assertEqual(got, exp, f"Vector {v['id']} mismatch")

    def test_ffi_shared_library_parity_all_6_opcodes(self) -> None:
        if not FFI_SO.is_file():
            self.skipTest(f"liblean_virtio_ffi.so not built at {FFI_SO}")
        lib = ctypes.CDLL(str(FFI_SO))
        lib.lv_runtime_init.restype = ctypes.c_int
        lib.lv_abi_version.restype = ctypes.c_uint32
        lib.lv_so_dispatch_line.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t]
        lib.lv_so_dispatch_line.restype = ctypes.c_int
        self.assertEqual(lib.lv_runtime_init(), 0)
        self.assertEqual(lib.lv_abi_version(), 2)

        doc = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        cmds = [v["command"] for v in doc["vectors"]] + [
            "TRANSPORT_FEATURE_NEGOTIATE|pci|2|-|0x100000000|0x100000000",
            "TRANSPORT_NOTIFY_DECODE|pci|0|0|0|65536|0|2|0",
            "TRANSPORT_CONFIG_TRACE|pci|00|SNAP64:0:99:-",
        ]
        cli_out = run_oracle_lines(cmds)
        seen_ops = set()
        buf = ctypes.create_string_buffer(8192)
        for cmd, exp in zip(cmds, cli_out):
            seen_ops.add(cmd.split("|", 1)[0])
            n = lib.lv_so_dispatch_line(cmd.encode("utf-8"), buf, len(buf))
            self.assertGreaterEqual(n, 0, f"FFI dispatch failed on {cmd}")
            got = buf.value.decode("utf-8")
            self.assertEqual(got, exp, f"FFI vs CLI mismatch on {cmd}")
        self.assertEqual(
            seen_ops,
            {
                "TRANSPORT_LIFECYCLE",
                "TRANSPORT_PCI_TRACE",
                "TRANSPORT_MMIO_TRACE",
                "TRANSPORT_FEATURE_NEGOTIATE",
                "TRANSPORT_NOTIFY_DECODE",
                "TRANSPORT_CONFIG_TRACE",
            },
        )

    def test_python_reference_matches_lean_oracle(self) -> None:
        doc = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        all_cmds = [v["command"] for v in doc["vectors"]] + EXTRA_SCENARIOS
        lean_out = run_oracle_lines(all_cmds)
        self.assertEqual(len(lean_out), len(all_cmds))
        for cmd, got in zip(all_cmds, lean_out):
            ref = eval_transport_line(cmd, mutant=None)
            self.assertEqual(got, ref, f"Reference mismatch on:\n  {cmd}\n  lean={got}\n  ref ={ref}")

    def test_strict_parser_and_range_errors(self) -> None:
        bad = [
            ("TRANSPORT_LIFECYCLE|usb|0x100000000|NONE", "ERR|PARSE"),
            ("TRANSPORT_LIFECYCLE|pci|0x100000000|WF:4:1", "ERR|RANGE"),
            ("TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1 0", "ERR|PARSE"),
            ("TRANSPORT_LIFECYCLE|pci|0x100000000|WS:0x", "ERR|PARSE"),
            ("TRANSPORT_LIFECYCLE|pci|0x100000000|WS:0xZZ", "ERR|PARSE"),
            ("TRANSPORT_LIFECYCLE|pci|0x100000000|NONE|2", "ERR|RANGE"),
            ("TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000|2|0|NONE", "ERR|RANGE"),
            ("TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000|true|0|NONE", "ERR|PARSE"),
            ("TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000|0|2049|NONE", "ERR|RANGE"),
            ("TRANSPORT_PCI_TRACE|0x100000000|65536|0,0x1000|0|0|NONE", "ERR|RANGE"),
            ("TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000|BAD:0", "ERR|PARSE"),
            ("TRANSPORT_FEATURE_NEGOTIATE|pci|2|-|0x100000000|0x100000000", "ERR|RANGE"),
            ("TRANSPORT_FEATURE_NEGOTIATE|pci|0|128:0|0x100000000|0x100000000", "ERR|RANGE"),
            ("TRANSPORT_NOTIFY_DECODE|pci|0|0|0|65536|0|2|0", "ERR|RANGE"),
            ("TRANSPORT_NOTIFY_DECODE|pci|0|0|0|0|0|256|0", "ERR|RANGE"),
            ("TRANSPORT_CONFIG_TRACE|pci|0|GEN", "ERR|PARSE"),
            ("TRANSPORT_CONFIG_TRACE|pci|00|SNAP64:0:65:-", "ERR|RANGE"),
        ]
        actual = run_oracle_lines([c for c, _ in bad])
        for (cmd, exp), got in zip(bad, actual):
            self.assertEqual(got, exp, f"Negative parse check failed for {cmd}")

    def test_mutation_adequacy_100_percent_kill_score(self) -> None:
        doc = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        all_cmds = [v["command"] for v in doc["vectors"]] + EXTRA_SCENARIOS
        baseline = [eval_transport_line(cmd, mutant=None) for cmd in all_cmds]
        survivors: List[str] = []
        for mut in ALL_MUTANTS:
            killed = False
            for cmd, base in zip(all_cmds, baseline):
                if eval_transport_line(cmd, mutant=mut) != base:
                    killed = True
                    break
            if not killed:
                survivors.append(mut)
        self.assertEqual(
            survivors,
            [],
            f"Surviving transport mutants ({len(survivors)}/{len(ALL_MUTANTS)}): {survivors}",
        )

    def test_128bit_offered_admin_vq_and_bridged_kick_outcome(self) -> None:
        # 1. 128-bit offered feature mask (bit 64 + VIRTIO_F_VERSION_1) accepted cleanly
        #    without 64-bit truncation across TRANSPORT_LIFECYCLE, PCI, and MMIO.
        offered_128 = (1 << 64) | (1 << 32)
        cmds = [
            f"TRANSPORT_LIFECYCLE|pci|0x{offered_128:x}|WS:1;WS:3;WF:1:1;WF:2:1;WS:11;WS:15",
            f"TRANSPORT_PCI_TRACE|0x{offered_128:x}|8|0x100000000,0x100000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x08:4:2;WC:0x0C:4:1;WC:0x14:1:11",
            f"TRANSPORT_MMIO_TRACE|0x{offered_128:x}|8|0x100000000,0x100000|W:0x070:4:1;W:0x070:4:3;W:0x024:4:1;W:0x020:4:1;W:0x024:4:2;W:0x020:4:1;W:0x070:4:11",
            # 2. PCI Admin VQ (VIRTIO_F_ADMIN_VQ bit 41, adminIdx=1, adminNum=1) uses its
            #    independent adminQueueMaxSize=64 and is addressable, configurable, enableable,
            #    and notifiable via stepPci.
            "TRANSPORT_PCI_TRACE|0x20100000000|8|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x201;WC:0x14:1:11;"
            "WC:0x16:2:1;RC:0x18:2;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;"
            "WC:0x14:1:15;N:2:1|0:1:1:4",
            # 3. Queue with maxSize = 0 rejects staged address / MSI-X / queue_reset writes,
            #    and reading 0x38/0x3A/0x0C0 (including DCHK:R:0x0C0:4) before featuresLocked is rejected.
            "TRANSPORT_PCI_TRACE|0x10100000000|0|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x101;RC:0x38:2;RC:0x3A:2;WC:0x14:1:11;"
            "WC:0x1A:2:0;WC:0x20:4:0x1000;WC:0x3A:2:1",
            "TRANSPORT_MMIO_TRACE|0x10100000000|0|0x100000000,0x100000|"
            "W:0x070:4:1;W:0x070:4:3;W:0x024:4:1;W:0x020:4:0x101;R:0x0C0:4;DCHK:R:0x0C0:4;W:0x070:4:11;DCHK:R:0x0C0:4;W:0x0C0:4:1",
            # 4. Bridged PCI trace with Packed + VIRTIO_F_NOTIFICATION_DATA surfaces kick faults
            #    (offset=8 >= queueSize=8 -> KFAULT) rather than silently discarding kOut.
            "TRANSPORT_PCI_TRACE|0x4500000000|8|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x45;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;"
            "WC:0x14:1:15;N:4:0x80000;BP:0:R",
            # 5. PCI Admin VQ with regular queue 0 unimplemented ([0, 16]) still gets maxSize=64
            #    and supports bridged Split queue ops on adminIdx=2.
            "TRANSPORT_PCI_TRACE|0x20100000000|0,16|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x201;WC:0x14:1:11;"
            "WC:0x16:2:2;RC:0x18:2;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;"
            "WC:0x14:1:15;BS:2:P:1:0:0x100005000:64:2;BS:2:C:0:8;BS:2:N:0:0;ISR|0:2:1:4",
            # 6. §3.4.2 deferred pendingConfigSpace stays frozen while suspended and publishes atomically on CR:1.
            "TRANSPORT_PCI_TRACE|0x80100000000|8|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;WC:0x14:1:15;"
            "WC:0x14:1:31;CS:1;UC:0:deadbeef;RDC:0:4;RC:0x15:1;ISR;WC:0x14:1:31;CR:1;RDC:0:4;RC:0x15:1;ISR",
            # 7. MMIO QueueReady=0 paused queue with in-flight work does not deadlock CS:1 (bridgedSuspendDrainReadyFor).
            "TRANSPORT_MMIO_TRACE|0x80100000000|8|0x100000000,0x100000|"
            "W:0x070:4:1;W:0x070:4:3;W:0x024:4:1;W:0x020:4:0x801;W:0x070:4:11;"
            "W:0x038:4:8;W:0x080:4:0x1000;W:0x084:4:1;W:0x090:4:0x2000;W:0x094:4:1;W:0x0A0:4:0x3000;W:0x0A4:4:1;W:0x044:4:1;"
            "W:0x070:4:15;BS:0:P:1:0:0x100005000:64:2;W:0x044:4:0;W:0x070:4:31;CS:1",
        ]
        out = run_oracle_lines(cmds)
        self.assertEqual(len(out), len(cmds))
        # Every command must match the Python reference evaluator bit-for-bit.
        for cmd, got in zip(cmds, out):
            ref = eval_transport_line(cmd, mutant=None)
            self.assertEqual(got, ref, f"Reference mismatch on:\n  {cmd}\n  lean={got}\n  ref ={ref}")
        # 128-bit offered accepted and locked with bit 64 + bit 32 intact
        self.assertTrue(out[0].startswith(f"RES|15|0x{offered_128:x}|1|0|"), out[0])
        self.assertTrue(out[1].startswith(f"RES|11|0x{offered_128:x}|1|0|"), out[1])
        self.assertTrue(out[2].startswith(f"RES|11|0x{offered_128:x}|1|0|"), out[2])
        # PCI Admin VQ trace succeeds through read size (64), enable, DRIVER_OK, and notify
        self.assertIn("R:64,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK", out[3], out[3])
        # Pre-FEATURES_OK reads of 0x38/0x3A/0x0C0 (incl. DCHK) and maxSize=0 writes rejected
        self.assertIn("E:INVALID_ACCESS,E:INVALID_ACCESS,OK,E:BAD_QSEL,E:QCFG_DISALLOWED,E:BAD_QSEL", out[4], out[4])
        self.assertIn("E:RING_RESET_UNNEGOTIATED,DCHK:0,OK,DCHK:1,E:BAD_QSEL", out[5], out[5])
        # Bridged notify kick fault surfaces :KFAULT rather than being silently dropped
        self.assertIn("OK:KFAULT:C1", out[6], out[6])
        # Bridged Admin VQ completes pop/complete/notify cleanly
        self.assertIn("R:64,OK,OK,OK,OK,OK,OK,OK,OK,OK,B_SPLIT_POPPED_U0_F0_C0,B_SPLIT_COMPLETED_U0_F0_C0,B_SPLIT_NOTIFY_1_U1_F0_C0,R:1", out[7], out[7])
        # Suspended config-space update stays hidden until resume
        self.assertIn("OK,R:0,R:0,R:0,OK,OK,R:4022250974,R:1,R:2", out[8], out[8])
        # Paused MMIO queue allows CS:1 -> STATUS_SUSPENDED (27)
        self.assertTrue(out[9].startswith("RES|27|"), out[9])


if __name__ == "__main__":
    unittest.main()
