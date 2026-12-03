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
Cross-Validated §5.4 Entropy Device Suite and Reference-Evaluator Mutation
Adequacy Suite for Phase 3 (`LeanVirtio.Device.*` & `Oracle.Device.*`).

Verifies:
1. All 3 commands in `Oracle/Device/Schema.lean` (`DEVICE_ENTROPY_CONFIG`,
   `DEVICE_ENTROPY_REQUEST`, `DEVICE_ENTROPY_TRACE`) and `fromWireTag?_wireTag`.
2. All 38 static vectors in `vectors/device_entropy.json` match `lean_virtio_oracle`
   and use `"lean_decls"` (plural).
3. Bit-for-bit parity between the compiled `lean_virtio_oracle` CLI binary and
   the C shared library `liblean_virtio_ffi.so` across all 3 device opcodes
   (while verifying `lv_abi_version() == 2` and `lv_clause_count() == 64`).
4. An independent Python reference evaluator matches `lean_virtio_oracle`
   bit-for-bit across all 38 static vectors + extra corner-case scenarios.
5. Strict fail-closed `ERR|PARSE` and `ERR|RANGE` rejection across all 3 opcodes.
6. 28 single-fault semantic mutants applied to the Python reference evaluator
   achieve a 100% mutation kill score (0 surviving mutants), proving every
   modeled OASIS VIRTIO 1.4 §5.4 Entropy rule is actively exercised.
"""

from __future__ import annotations

import ctypes
import json
import os
import re
import subprocess
import unittest
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Tuple

TESTS_DIR = Path(__file__).resolve().parent
SPEC_ROOT = TESTS_DIR.parent
SPEC_DIR = SPEC_ROOT / "spec"
TRACE_DIR = SPEC_ROOT / "trace"
ORACLE_BIN = SPEC_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"
_FFI_ENV = os.environ.get("LEAN_VIRTIO_FFI_SO", "")
FFI_SO = Path(_FFI_ENV) if _FFI_ENV else (SPEC_ROOT / ".lake" / "build" / "lib" / "liblean_virtio_ffi.so")
SCHEMA_LEAN = SPEC_DIR / "Oracle" / "Device" / "Schema.lean"
VECTORS_JSON = TRACE_DIR / "vectors" / "device_entropy.json"

U16_MOD = 1 << 16
U32_MOD = 1 << 32
U64_MOD = 1 << 64
MAX_QUEUE_SIZE = 32768
VIRTIO_MSI_NO_VECTOR = 0xFFFF

ENTROPY_DEVICE_ID = 4
ENTROPY_NUM_QUEUES = 1
ENTROPY_REQUESTQ = 0
ENTROPY_CFG_SIZE = 0

STATUS_ACK = 1
STATUS_DRIVER = 2
STATUS_DRIVER_OK = 4
STATUS_FEATURES_OK = 8
STATUS_SUSPEND = 16
STATUS_NEEDS_RESET = 64
STATUS_FAILED = 128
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

DESC_F_NEXT = 1
DESC_F_WRITE = 2
DESC_F_INDIRECT = 4
DESC_F_AVAIL = 1 << 7
DESC_F_USED = 1 << 15
AVAIL_F_NO_INTERRUPT = 1

MMIO_MAGIC = 0x74726976
MMIO_VER = 2
MMIO_INT_USED = 1
MMIO_INT_CFG = 2
MMIO_INT_KNOWN = 3
PCI_ISR_QUEUE = 1
PCI_ISR_CFG = 2

FNV1A_OFFSET = 0xCBF29CE484222325
FNV1A_PRIME = 0x100000001B3


def is_pow2(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def has_bit(mask: int, idx: int) -> bool:
    return ((mask >> idx) & 1) != 0


def b2s(flag: bool) -> str:
    return "1" if flag else "0"


def fmt_hex(n: int) -> str:
    return hex(n)


def parse_nat_or_hex(tok: str) -> int:
    s = tok.strip()
    if s.startswith(("0x", "0X")):
        return int(s[2:], 16)
    return int(s, 10)


def parse_hex_bytes(tok: str) -> bytes:
    s = tok.strip()
    if not s or s in ("-", "NONE"):
        return b""
    return bytes.fromhex(s)


def parse_ranges(raw: str) -> List[Tuple[int, int]]:
    s = raw.strip()
    if not s or s in ("-", "NONE"):
        return []
    out: List[Tuple[int, int]] = []
    for item in s.split(";"):
        a_s, l_s = item.strip().split(",")
        out.append((parse_nat_or_hex(a_s), parse_nat_or_hex(l_s)))
    return out


def fnv1a64(bs: bytes) -> int:
    h = FNV1A_OFFSET
    for b in bs:
        h = ((h ^ b) * FNV1A_PRIME) & (U64_MOD - 1)
    return h


def init_mem_byte(addr: int) -> int:
    return ((addr * 131) + 0x5A) & 0xFF


def flat_addrs(ranges: List[Tuple[int, int]]) -> List[int]:
    out: List[int] = []
    for a, length in ranges:
        out.extend(range(a, a + length))
    return out


def transport_reserved_mask(kind: str, sriov_cap: bool, mutant: Optional[str] = None) -> int:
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
    eff_sriov = True if mutant == "M09_PCI_IGNORE_SRIOV_CAP" else sriov_cap
    pci_only = (
        ((1 << F_SR_IOV) if eff_sriov else 0)
        | (1 << F_NOTIF_CONFIG_DATA)
        | (1 << F_ADMIN_VQ)
    )
    mask = common | (pci_only if (kind == "pci" or mutant == "M08_MMIO_ALLOW_PCI_ONLY_FEAT") else 0)
    if mutant == "M04_ALLOW_DEVICE_BIT_0":
        mask |= 1 << 0
    if mutant == "M05_ALLOW_DEVICE_BIT_23":
        mask |= 1 << 23
    if mutant == "M06_ALLOW_DEVICE_BIT_50":
        mask |= 1 << 50
    if mutant == "M07_ALLOW_RESERVED_BIT_128":
        mask |= 1 << 128
    return mask


def transport_allowed_mask(kind: str, sriov_cap: bool) -> int:
    dev_low = (1 << 24) - 1
    dev_high = ((1 << 78) - 1) << 50
    return dev_low | transport_reserved_mask(kind, sriov_cap, None) | dev_high


def entropy_offered_ok(kind: str, offered: int, sriov_cap: bool, mutant: Optional[str]) -> bool:
    allowed = transport_reserved_mask(kind, sriov_cap, mutant)
    ver_ok = True if mutant == "M11_ACCEPT_MISSING_VERSION_1" else has_bit(offered, F_VERSION_1)
    return ver_ok and ((offered & allowed) == offered)


def entropy_accepted_ok(
    kind: str, offered: int, accepted: int, sriov_cap: bool, mutant: Optional[str]
) -> bool:
    allowed = transport_reserved_mask(kind, sriov_cap, mutant)
    ver_ok = True if mutant == "M11_ACCEPT_MISSING_VERSION_1" else has_bit(accepted, F_VERSION_1)
    sub_ok = True if mutant == "M10_ACCEPT_UNOFFERED_FEAT" else ((accepted & offered) == accepted)
    return ver_ok and sub_ok and ((accepted & allowed) == accepted)


def eval_entropy_config(args: List[str], mutant: Optional[str]) -> str:
    kind, sriov_s, off_s, acc_s, steps_s = args
    sriov = sriov_s.strip() == "1"
    offered = parse_nat_or_hex(off_s)
    accepted = parse_nat_or_hex(acc_s)
    dev_id = 0 if mutant == "M01_WRONG_DEVICE_ID" else ENTROPY_DEVICE_ID
    num_q = 2 if mutant == "M02_WRONG_NUM_QUEUES" else ENTROPY_NUM_QUEUES
    cfg_size = 4 if mutant == "M03_NONZERO_CFG_SPACE" else ENTROPY_CFG_SIZE
    dev_ok = entropy_offered_ok(kind, offered, sriov, mutant)
    drv_ok = entropy_accepted_ok(kind, offered, accepted, sriov, mutant)
    both_ok = dev_ok and drv_ok

    cfg_bytes = bytearray(cfg_size)
    tags: List[str] = []
    clean = steps_s.strip()
    if clean and clean not in ("-", "NONE"):
        for item in clean.split(";"):
            sp = item.strip().split(":")
            if sp[0] == "R":
                off, w = parse_nat_or_hex(sp[1]), parse_nat_or_hex(sp[2])
                if w in (1, 2, 4) and off % w == 0 and off + w <= len(cfg_bytes):
                    v = int.from_bytes(cfg_bytes[off : off + w], "little")
                    tags.append(f"R:{v}")
                else:
                    tags.append("E:CFG_OOB")
            elif sp[0] == "W":
                off, w, val = (
                    parse_nat_or_hex(sp[1]),
                    parse_nat_or_hex(sp[2]),
                    parse_nat_or_hex(sp[3]),
                )
                if w in (1, 2, 4) and off % w == 0 and off + w <= len(cfg_bytes):
                    cfg_bytes[off : off + w] = (val & ((1 << (8 * w)) - 1)).to_bytes(w, "little")
                    tags.append("OK")
                else:
                    tags.append("E:CFG_OOB")
    tags_s = ",".join(tags) if tags else "-"
    return f"RES|{dev_id}|{num_q}|{cfg_size}|{b2s(dev_ok)}|{b2s(drv_ok)}|{b2s(both_ok)}|{tags_s}"


def check_entropy_request_and_response(
    readable: List[Tuple[int, int]],
    writable: List[Tuple[int, int]],
    payload_len: int,
    rep_used_len: int,
    mutant: Optional[str],
) -> Tuple[bool, bool, str]:
    r_bytes = sum(l for _, l in readable)
    w_cap = sum(l for _, l in writable)

    if mutant == "M12_ALLOW_READABLE_DESC":
        readable_bad = False
    elif mutant == "M13_IGNORE_ZERO_LEN_READABLE":
        readable_bad = r_bytes != 0
    else:
        readable_bad = len(readable) > 0

    w_ok = True if mutant == "M14_ALLOW_ZERO_WRITABLE_CAP" else (w_cap > 0)
    drv_ok = (not readable_bad) and w_ok

    at_least_one = True if mutant == "M15_ALLOW_EMPTY_ENTROPY" else (payload_len >= 1)
    within_cap = True if mutant == "M17_ALLOW_USED_LEN_GT_CAP" else (payload_len <= w_cap)
    fits_u32 = True if mutant == "M18_ALLOW_USED_LEN_OVERFLOW32" else (payload_len < U32_MOD)
    exact_len = (
        True if mutant == "M19_ALLOW_USED_LEN_NE_WRITTEN" else (rep_used_len == payload_len)
    )
    if mutant == "M16_ALLOW_ZERO_USED_LEN" and rep_used_len == 0 and payload_len > 0:
        exact_len = True
    dev_ok = at_least_one and within_cap and fits_u32 and exact_len

    if readable_bad:
        err = "READABLE_FORBIDDEN"
    elif (not w_ok) and w_cap == 0:
        err = "ZERO_WRITABLE_CAP"
    elif (mutant != "M15_ALLOW_EMPTY_ENTROPY") and payload_len == 0:
        err = "EMPTY_ENTROPY"
    elif (mutant != "M16_ALLOW_ZERO_USED_LEN") and rep_used_len == 0:
        err = "ZERO_USED_LEN"
    elif (mutant != "M17_ALLOW_USED_LEN_GT_CAP") and (rep_used_len > w_cap or payload_len > w_cap):
        err = "USED_LEN_GT_CAP"
    elif (mutant != "M18_ALLOW_USED_LEN_OVERFLOW32") and (
        rep_used_len >= U32_MOD or payload_len >= U32_MOD
    ):
        err = "USED_LEN_OVERFLOW32"
    elif (mutant != "M19_ALLOW_USED_LEN_NE_WRITTEN") and (rep_used_len != payload_len):
        err = "USED_LEN_NE_WRITTEN"
    else:
        err = "OK"

    if mutant == "M16_ALLOW_ZERO_USED_LEN" and err == "OK" and rep_used_len == 0:
        dev_ok = True
    if mutant == "M17_ALLOW_USED_LEN_GT_CAP" and rep_used_len > w_cap:
        dev_ok = True
    if mutant == "M18_ALLOW_USED_LEN_OVERFLOW32" and rep_used_len >= U32_MOD:
        dev_ok = True

    return drv_ok, dev_ok, err


def eval_entropy_request(args: List[str], mutant: Optional[str]) -> str:
    do_exec = len(args) == 5 and args[4].strip() == "exec"
    readable = parse_ranges(args[0])
    writable = parse_ranges(args[1])
    payload = parse_hex_bytes(args[2])
    rep_used_len = parse_nat_or_hex(args[3])
    w_cap = sum(l for _, l in writable)

    drv_ok, dev_ok, err = check_entropy_request_and_response(
        readable, writable, len(payload), rep_used_len, mutant
    )
    both_ok = drv_ok and dev_ok
    bytes_written = len(payload) if both_ok else 0

    if not do_exec:
        return f"RES|{b2s(drv_ok)}|{b2s(dev_ok)}|{b2s(both_ok)}|{w_cap}|{bytes_written}|{err}"

    mem: Dict[int, int] = {}
    w_addrs = flat_addrs(writable)
    r_addrs = flat_addrs(readable)
    should_write = both_ok or (mutant == "M20_MUTATE_MEM_ON_REJECT")
    if should_write:
        for addr, byte_val in zip(w_addrs, payload):
            mem[addr] = byte_val
        received = bytes(mem.get(a, init_mem_byte(a)) for a in w_addrs[:rep_used_len]) if both_ok else b""
    else:
        received = b""

    written_addrs_set = set(w_addrs[:bytes_written])
    w_addrs_set = set(w_addrs)
    tail_addrs = w_addrs[bytes_written:]
    ro_unchanged = all(
        (a in written_addrs_set) or (mem.get(a, init_mem_byte(a)) == init_mem_byte(a))
        for a in r_addrs
    )
    sentinels = [0, 0xFFFF_FFF0]
    for a, length in writable:
        if a > 0:
            sentinels.append(a - 1)
        sentinels.append(a + length)
    out_unchanged = all(
        (a in written_addrs_set) or (mem.get(a, init_mem_byte(a)) == init_mem_byte(a))
        for a in tail_addrs
    ) and all(
        (a in w_addrs_set) or (mem.get(a, init_mem_byte(a)) == init_mem_byte(a))
        for a in sentinels
    )
    recv_hex = received.hex() if received else "-"
    return (
        f"RES|{b2s(drv_ok)}|{b2s(dev_ok)}|{b2s(both_ok)}|{w_cap}|{bytes_written}|{err}"
        f"|{fnv1a64(received)}|{b2s(ro_unchanged)}|{b2s(out_unchanged)}|{recv_hex}"
    )


# ---------------- Minimal Bridged PCI/MMIO Entropy Trace Reference ----------------


def range_in_ram(ram: List[Tuple[int, int]], addr: int, length: int) -> bool:
    if length == 0:
        return True
    if addr + length > U64_MOD:
        return False
    return any(r_a <= addr and addr + length <= r_a + r_l for r_a, r_l in ram)


def ranges_overlap(a1: int, l1: int, a2: int, l2: int) -> bool:
    if l1 == 0 or l2 == 0:
        return False
    return a1 < a2 + l2 and a2 < a1 + l1


def layout_wf(
    is_packed: bool, size: int, desc: int, drv: int, dev: int, ram: List[Tuple[int, int]]
) -> bool:
    if size == 0 or size > MAX_QUEUE_SIZE:
        return False
    if not is_packed and not is_pow2(size):
        return False
    if desc % 16 != 0:
        return False
    if is_packed:
        if drv % 4 != 0 or dev % 4 != 0:
            return False
        d_len, drv_len, dev_len = 16 * size, 4, 4
    else:
        if drv % 2 != 0 or dev % 4 != 0:
            return False
        d_len, drv_len, dev_len = 16 * size, 6 + 2 * size, 6 + 8 * size
    if not (
        range_in_ram(ram, desc, d_len)
        and range_in_ram(ram, drv, drv_len)
        and range_in_ram(ram, dev, dev_len)
    ):
        return False
    if (
        ranges_overlap(desc, d_len, drv, drv_len)
        or ranges_overlap(desc, d_len, dev, dev_len)
        or ranges_overlap(drv, drv_len, dev, dev_len)
    ):
        return False
    return True


def write_feat_word(mask: int, sel: int, val: int) -> int:
    if sel >= 4:
        return mask
    sh = sel * 32
    lo = mask % (1 << sh)
    hi = (mask >> (sh + 32)) << (sh + 32)
    return lo + ((val % U32_MOD) << sh) + hi


def read_feat_word(mask: int, sel: int) -> int:
    if sel >= 4:
        return 0
    return (mask >> (sel * 32)) % U32_MOD


def need_event(ev: int, new_i: int, old_i: int) -> bool:
    return ((new_i - ev - 1) & 0xFFFF) < ((new_i - old_i) & 0xFFFF)


def packed_adv(idx: int, wrap: bool, delta: int, size: int) -> Tuple[int, bool]:
    tot = idx + delta
    flips = tot // size
    return tot % size, (wrap if flips % 2 == 0 else not wrap)


def packed_dist(size: int, old_i: int, old_w: bool, new_i: int, new_w: bool) -> int:
    if old_w == new_w:
        return new_i - old_i if new_i >= old_i else 2 * size - (old_i - new_i)
    return size - old_i + new_i


@dataclass
class QSlot:
    size: int = 0
    enabled: bool = False
    resetting: bool = False
    desc: int = 0
    drv: int = 0
    dev: int = 0
    msix: int = VIRTIO_MSI_NO_VECTOR


@dataclass
class InFlight:
    req_id: int
    readable: List[Tuple[int, int]]
    writable: List[Tuple[int, int]]
    num_slots: int = 1


@dataclass
class ActiveQ:
    is_packed: bool
    size: int
    event_idx: bool
    indirect: bool
    in_order: bool
    next_avail: int = 0
    next_used: int = 0
    last_checked_used: int = 0
    completed_since_check: int = 0
    avail_idx: int = 0
    avail_wrap: bool = True
    used_idx: int = 0
    used_wrap: bool = True
    last_checked_pidx: int = 0
    last_checked_pwrap: bool = True
    in_flight: List[InFlight] = field(default_factory=list)
    needs_reset: bool = False


def walk_split_chain(
    aq: ActiveQ,
    ram: List[Tuple[int, int]],
    head: int,
    direct: Dict[int, Tuple[int, int, int, int]],
    ind: Dict[int, Tuple[int, int, int, int]],
) -> Tuple[Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]], bool]:
    if head >= aq.size:
        return None, True
    first = direct.get(head)
    if first is None:
        return None, True
    addr, length, flags, nxt = first
    if flags & DESC_F_INDIRECT:
        if (not aq.indirect) or (flags & DESC_F_NEXT) or (flags & DESC_F_WRITE):
            return None, True
        if length == 0 or (length % 16) != 0 or not range_in_ram(ram, addr, length):
            return None, True
        n_ind = length // 16
        cur, seen_write, total, readable, writable = 0, False, 0, [], []
        for _ in range(n_ind + 1):
            if cur >= n_ind or cur not in ind:
                return None, True
            ia, il, ifl, inxt = ind[cur]
            if ifl & DESC_F_INDIRECT:
                return None, True
            if not range_in_ram(ram, ia, il):
                return None, True
            is_w = (ifl & DESC_F_WRITE) != 0
            if seen_write and not is_w:
                return None, True
            if is_w:
                seen_write = True
                writable.append((ia, il))
            else:
                readable.append((ia, il))
            total += il
            if total >= U32_MOD:
                return None, True
            if not (ifl & DESC_F_NEXT):
                return (readable, writable), False
            cur = inxt
        return None, True

    cur, seen_write, total, readable, writable = head, False, 0, [], []
    for _ in range(aq.size + 1):
        if cur >= aq.size or cur not in direct:
            return None, True
        da, dl, dfl, dnxt = direct[cur]
        if dfl & DESC_F_INDIRECT:
            return None, True
        if not range_in_ram(ram, da, dl):
            return None, True
        is_w = (dfl & DESC_F_WRITE) != 0
        if seen_write and not is_w:
            return None, True
        if is_w:
            seen_write = True
            writable.append((da, dl))
        else:
            readable.append((da, dl))
        total += dl
        if total >= U32_MOD:
            return None, True
        if not (dfl & DESC_F_NEXT):
            return (readable, writable), False
        cur = dnxt
    return None, True


def walk_packed_chain(
    aq: ActiveQ,
    ram: List[Tuple[int, int]],
    direct: Dict[int, Tuple[int, int, int, int]],
    ind: Dict[int, Tuple[int, int, int, int]],
) -> Tuple[str, Optional[Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], int]]]:
    cur_i, cur_w = aq.avail_idx, aq.avail_wrap
    first = direct.get(cur_i)
    if first is None:
        return "IDLE", None
    da, dl, bid, dfl = first
    avail_b = (dfl & DESC_F_AVAIL) != 0
    used_b = (dfl & DESC_F_USED) != 0
    if not (avail_b == cur_w and used_b != cur_w):
        return "IDLE", None

    if dfl & DESC_F_INDIRECT:
        if (not aq.indirect) or (dfl & DESC_F_NEXT) or (dfl & DESC_F_WRITE):
            return "FAULT", None
        if dl == 0 or (dl % 16) != 0 or not range_in_ram(ram, da, dl):
            return "FAULT", None
        n_ind = dl // 16
        seen_write, total, readable, writable = False, 0, [], []
        for idx in range(n_ind):
            if idx not in ind:
                return "FAULT", None
            ia, il, _ibid, ifl = ind[idx]
            if (ifl & DESC_F_INDIRECT) or (ifl & DESC_F_NEXT):
                return "FAULT", None
            if not range_in_ram(ram, ia, il):
                return "FAULT", None
            is_w = (ifl & DESC_F_WRITE) != 0
            if seen_write and not is_w:
                return "FAULT", None
            if is_w:
                seen_write = True
                writable.append((ia, il))
            else:
                readable.append((ia, il))
            total += il
            if total >= U32_MOD:
                return "FAULT", None
        return "OK", (bid, readable, writable, 1)

    seen_write, total, readable, writable, count = False, 0, [], [], 0
    for _ in range(aq.size):
        entry = direct.get(cur_i)
        if entry is None:
            return "FAULT", None
        ea, el, ebid, efl = entry
        if efl & DESC_F_INDIRECT:
            return "FAULT", None
        ab, ub = (efl & DESC_F_AVAIL) != 0, (efl & DESC_F_USED) != 0
        if not (ab == cur_w and ub != cur_w):
            return "FAULT", None
        if not range_in_ram(ram, ea, el):
            return "FAULT", None
        is_w = (efl & DESC_F_WRITE) != 0
        if seen_write and not is_w:
            return "FAULT", None
        if is_w:
            seen_write = True
            writable.append((ea, el))
        else:
            readable.append((ea, el))
        total += el
        if total >= U32_MOD:
            return "FAULT", None
        count += 1
        cur_i, cur_w = packed_adv(cur_i, cur_w, 1, aq.size)
        if not (efl & DESC_F_NEXT):
            return "OK", (ebid, readable, writable, count)
    return "FAULT", None


def parse_split_descs(raw: str) -> Dict[int, Tuple[int, int, int, int]]:
    s = raw.strip()
    if not s or s in ("-", "NONE"):
        return {}
    out: Dict[int, Tuple[int, int, int, int]] = {}
    for ent in s.split("+"):
        idx_s, a_s, l_s, f_s, n_s = ent.strip().split(",")
        out[parse_nat_or_hex(idx_s)] = (
            parse_nat_or_hex(a_s),
            parse_nat_or_hex(l_s),
            parse_nat_or_hex(f_s),
            parse_nat_or_hex(n_s),
        )
    return out


def parse_packed_descs(raw: str) -> Dict[int, Tuple[int, int, int, int]]:
    s = raw.strip()
    if not s or s in ("-", "NONE"):
        return {}
    out: Dict[int, Tuple[int, int, int, int]] = {}
    for ent in s.split("+"):
        idx_s, a_s, l_s, id_s, f_s = ent.strip().split(",")
        out[parse_nat_or_hex(idx_s)] = (
            parse_nat_or_hex(a_s),
            parse_nat_or_hex(l_s),
            parse_nat_or_hex(id_s),
            parse_nat_or_hex(f_s),
        )
    return out


def eval_entropy_trace(args: List[str], mutant: Optional[str]) -> str:
    kind = args[0].strip()
    offered = parse_nat_or_hex(args[1])
    q_max = parse_nat_or_hex(args[2])
    ram = parse_ranges(args[3])
    steps_raw = args[4].strip()
    ext = args[5].strip() if len(args) > 5 else None

    msix_en, msix_cnt, sriov_cap, vendor_id = False, 0, False, 0
    max_chunk: Optional[int] = None
    if ext is not None:
        parts = ext.split(":")
        if kind == "pci":
            msix_en = parts[0] == "1"
            msix_cnt = parse_nat_or_hex(parts[1])
            sriov_cap = parts[2] == "1"
            if len(parts) == 4 and parts[3] not in ("-", "NONE"):
                max_chunk = parse_nat_or_hex(parts[3])
        else:
            vendor_id = parse_nat_or_hex(parts[0])
            if len(parts) == 2 and parts[1] not in ("-", "NONE"):
                max_chunk = parse_nat_or_hex(parts[1])

    status = 0
    drv_feats = 0
    feats_locked = False
    activated = False
    df_sel = 0
    gf_sel = 0
    q_sel = 0
    isr = 0
    cfg_gen = 0
    cfg_vec = VIRTIO_MSI_NO_VECTOR
    slot = QSlot(size=q_max if kind == "pci" else 0)
    aq: Optional[ActiveQ] = None
    total_bytes = 0
    suspend_transition = "none"  # "none" | "suspending" | "resuming"
    deferred_cfg = False

    def is_live() -> bool:
        return (
            (status & STATUS_DRIVER_OK) != 0
            and (status & STATUS_SUSPEND) == 0
            and (status & STATUS_NEEDS_RESET) == 0
            and (status & STATUS_FAILED) == 0
        )

    def can_drain() -> bool:
        return is_live() or (
            suspend_transition == "suspending"
            and (status & STATUS_DRIVER_OK) != 0
            and (status & STATUS_SUSPEND) != 0
            and (status & (STATUS_NEEDS_RESET | STATUS_FAILED)) == 0
        )

    def can_cfg_q() -> bool:
        if (status & STATUS_FEATURES_OK) == 0:
            return False
        if (status & (STATUS_SUSPEND | STATUS_NEEDS_RESET | STATUS_FAILED)) != 0:
            return False
        if (status & STATUS_DRIVER_OK) != 0:
            return has_bit(drv_feats, F_RING_RESET)
        return True

    def can_reset_q_status() -> bool:
        return (status & (STATUS_SUSPEND | STATUS_NEEDS_RESET | STATUS_FAILED)) == 0

    def deliver_used_irq() -> bool:
        nonlocal isr
        if kind == "pci":
            if msix_en:
                return slot.msix != VIRTIO_MSI_NO_VECTOR and slot.msix < msix_cnt
            isr |= PCI_ISR_QUEUE
            return True
        isr |= MMIO_INT_USED
        return True

    def latch_fault() -> bool:
        nonlocal status, isr, suspend_transition, deferred_cfg
        if mutant == "M24_TRACE_SKIP_FAULT_NEEDS_RESET":
            return False
        if aq is not None:
            aq.needs_reset = True
        suspend_transition = "none"
        deferred_cfg = False
        do_fault = (status & STATUS_NEEDS_RESET) == 0
        cfg_irq = False
        if do_fault:
            was_ok = (status & STATUS_DRIVER_OK) != 0
            status |= STATUS_NEEDS_RESET
            if was_ok:
                if kind == "pci":
                    if msix_en:
                        cfg_irq = cfg_vec != VIRTIO_MSI_NO_VECTOR and cfg_vec < msix_cnt
                    else:
                        isr |= PCI_ISR_CFG
                        cfg_irq = True
                else:
                    isr |= MMIO_INT_CFG
                    cfg_irq = True
        return cfg_irq

    def full_reset() -> None:
        nonlocal status, drv_feats, feats_locked, activated, df_sel, gf_sel, q_sel
        nonlocal isr, cfg_vec, slot, aq, total_bytes, suspend_transition, deferred_cfg
        status = 0
        drv_feats = 0
        feats_locked = False
        activated = False
        df_sel = 0
        gf_sel = 0
        q_sel = 0
        isr = 0
        cfg_vec = VIRTIO_MSI_NO_VECTOR
        slot = QSlot(size=q_max if kind == "pci" else 0)
        suspend_transition = "none"
        deferred_cfg = False
        if mutant != "M21_TRACE_SKIP_RESET_WIPE":
            aq = None
            total_bytes = 0

    def status_step(new_s: int) -> str:
        nonlocal status, feats_locked, activated, suspend_transition
        if new_s == 0:
            full_reset()
            return "OK"
        if new_s >= 256 or (new_s & STATUS_KNOWN_MASK) != new_s:
            return "E:UNDEF_BITS"
        if not (status & STATUS_NEEDS_RESET) and (new_s & STATUS_NEEDS_RESET):
            return "E:DRIVER_WROTE_NEEDS_RESET"
        if (new_s & status) != status:
            return "E:CLEARED_BITS"
        if status & STATUS_FAILED:
            return "E:AFTER_FAILED"
        if new_s & STATUS_FAILED:
            if new_s == (status | STATUS_FAILED):
                status = new_s
                suspend_transition = "none"
                return "OK"
            return "E:BAD_TRANS"
        if status & STATUS_NEEDS_RESET:
            return "E:AFTER_NEEDS_RESET"
        if status == 0 and new_s == 1:
            status = 1
            return "OK"
        if status == 1 and new_s == 3:
            status = 3
            return "OK"
        if status == 3 and new_s == 11:
            allowed = (
                transport_allowed_mask(kind, sriov_cap)
                if mutant == "M27_TRACE_ALLOW_DEV_FEAT_FOK"
                else transport_reserved_mask(kind, sriov_cap, None)
            )
            off_ok = has_bit(offered, F_VERSION_1) and ((offered & allowed) == offered)
            acc_ok = (
                has_bit(drv_feats, F_VERSION_1)
                and ((drv_feats & offered) == drv_feats)
                and ((drv_feats & allowed) == drv_feats)
            )
            if off_ok and acc_ok:
                status = 11
                feats_locked = True
                return "OK"
            return "FOK_REJ"
        if status == 11 and new_s == 15:
            status = 15
            activated = True
            return "OK"
        if status == 15 and new_s == (15 | STATUS_SUSPEND):
            if not has_bit(drv_feats, F_SUSPEND):
                return "E:SUSPEND_UNNEGOTIATED"
            status = new_s
            suspend_transition = "suspending"
            return "OK"
        if status == (11 | STATUS_SUSPEND) and new_s == (15 | STATUS_SUSPEND):
            if not has_bit(drv_feats, F_SUSPEND):
                return "E:SUSPEND_UNNEGOTIATED"
            status = new_s
            suspend_transition = "resuming"
            return "OK"
        return "E:BAD_TRANS"

    def ensure_active_q() -> None:
        nonlocal aq
        if aq is None:
            aq = ActiveQ(
                is_packed=has_bit(drv_feats, F_RING_PACKED),
                size=slot.size,
                event_idx=has_bit(drv_feats, F_EVENT_IDX),
                indirect=has_bit(drv_feats, F_INDIRECT),
                in_order=has_bit(drv_feats, F_IN_ORDER),
            )

    def do_pop_split(q_idx: int, av_idx: int, head: int, d_map, i_map) -> Tuple[str, Optional[int]]:
        if not is_live():
            return "D_BLOCKED_NOT_LIVE", None
        if q_idx != ENTROPY_REQUESTQ:
            if mutant == "M25_TRACE_ALLOW_QUEUE_1" and q_idx == 1:
                return f"D_POP_S:{head}:16", head
            return "D_INVALID", None
        if not slot.enabled or slot.resetting:
            return "D_BLOCKED_DISABLED", None
        if aq is None or aq.is_packed:
            return "D_INVALID", None
        if aq.needs_reset:
            return "D_BLOCKED_NOT_LIVE", None
        if av_idx == aq.next_avail:
            return "D_IDLE", None
        res, fault = walk_split_chain(aq, ram, head, d_map, i_map)
        if fault or res is None:
            return f"D_QFAULT:C{b2s(latch_fault())}", None
        readable, writable = res
        aq.next_avail = (aq.next_avail + 1) & 0xFFFF
        aq.in_flight.append(InFlight(head, readable, writable))
        return f"D_POP_S:{head}:{sum(l for _, l in writable)}", head

    def do_pop_packed(q_idx: int, d_map, i_map) -> Tuple[str, Optional[int]]:
        if not is_live():
            return "D_BLOCKED_NOT_LIVE", None
        if q_idx != ENTROPY_REQUESTQ:
            return "D_INVALID", None
        if not slot.enabled or slot.resetting:
            return "D_BLOCKED_DISABLED", None
        if aq is None or not aq.is_packed:
            return "D_INVALID", None
        if aq.needs_reset:
            return "D_BLOCKED_NOT_LIVE", None
        st_kind, res = walk_packed_chain(aq, ram, d_map, i_map)
        if st_kind == "IDLE":
            return "D_IDLE", None
        if st_kind == "FAULT" or res is None:
            return f"D_QFAULT:C{b2s(latch_fault())}", None
        bid, readable, writable, nslots = res
        aq.avail_idx, aq.avail_wrap = packed_adv(aq.avail_idx, aq.avail_wrap, nslots, aq.size)
        aq.in_flight.append(InFlight(bid, readable, writable, nslots))
        return f"D_POP_P:{bid}:{sum(l for _, l in writable)}", bid

    def do_complete_entropy(q_idx: int, is_packed_op: bool, req_id: int) -> Tuple[str, Optional[Tuple]]:
        nonlocal total_bytes
        if not can_drain():
            return "D_BLOCKED_NOT_LIVE", None
        if q_idx != ENTROPY_REQUESTQ:
            return "D_INVALID", None
        if not slot.enabled or slot.resetting:
            return "D_BLOCKED_DISABLED", None
        if aq is None or aq.is_packed != is_packed_op:
            return "D_INVALID", None
        req = next((r for r in aq.in_flight if r.req_id == req_id), None)
        if req is None:
            return f"D_QFAULT:C{b2s(latch_fault())}", None
        if aq.in_order and aq.in_flight[0].req_id != req_id:
            return f"D_QFAULT:C{b2s(latch_fault())}", None
        if len(req.readable) > 0:
            return f"D_DFAULT:READABLE_FORBIDDEN:C{b2s(latch_fault())}", None
        w_cap = sum(l for _, l in req.writable)
        if w_cap == 0:
            return f"D_DFAULT:ZERO_WRITABLE_CAP:C{b2s(latch_fault())}", None
        eff_chunk = None if mutant == "M26_TRACE_IGNORE_MAX_CHUNK" else max_chunk
        n = min(w_cap, eff_chunk) if eff_chunk is not None else w_cap
        n = min(n, U32_MOD - 1)
        if n == 0:
            return f"D_DFAULT:EMPTY_ENTROPY:C{b2s(latch_fault())}", None
        aq.in_flight.remove(req)
        total_bytes += n
        if not is_packed_op:
            aq.next_used = (aq.next_used + 1) & 0xFFFF
            aq.completed_since_check += 1
            return f"D_COMP_S:{req_id}:{n}", (req_id, n)
        u_i, u_w = aq.used_idx, aq.used_wrap
        aq.used_idx, aq.used_wrap = packed_adv(u_i, u_w, req.num_slots, aq.size)
        aq.completed_since_check += req.num_slots
        return f"D_COMP_P:{req_id}:{n}:{u_i}.{b2s(u_w)}", (req_id, n, u_i, u_w)

    def do_notify_split(q_idx: int, av_fl: int, used_ev: int) -> Tuple[str, bool]:
        if not can_drain():
            return "D_BLOCKED_NOT_LIVE", False
        if q_idx != ENTROPY_REQUESTQ:
            return "D_INVALID", False
        if not slot.enabled or slot.resetting:
            return "D_BLOCKED_DISABLED", False
        if aq is None or aq.is_packed:
            return "D_INVALID", False
        if aq.completed_since_check == 0:
            sent = False
        elif aq.event_idx:
            sent = need_event(used_ev, aq.next_used, aq.last_checked_used)
        else:
            sent = (av_fl & AVAIL_F_NO_INTERRUPT) == 0
        aq.last_checked_used = aq.next_used
        aq.completed_since_check = 0
        irq = deliver_used_irq() if sent else False
        return f"D_NOTIFY:{b2s(sent)}:{b2s(irq)}", irq

    def do_notify_packed(q_idx: int, mode: int, ev_i: int, ev_w: bool) -> Tuple[str, bool]:
        if not can_drain():
            return "D_BLOCKED_NOT_LIVE", False
        if q_idx != ENTROPY_REQUESTQ:
            return "D_INVALID", False
        if not slot.enabled or slot.resetting:
            return "D_BLOCKED_DISABLED", False
        if aq is None or not aq.is_packed:
            return "D_INVALID", False
        if aq.completed_since_check == 0:
            sent = False
        elif mode == 0:
            sent = True
        elif mode == 1:
            sent = False
        elif mode == 2 and aq.event_idx:
            if ev_i >= aq.size:
                return f"D_QFAULT:C{b2s(latch_fault())}", False
            d_ev = packed_dist(aq.size, aq.last_checked_pidx, aq.last_checked_pwrap, ev_i, ev_w)
            sent = d_ev < aq.completed_since_check
        else:
            sent = True
        aq.last_checked_pidx, aq.last_checked_pwrap = aq.used_idx, aq.used_wrap
        aq.completed_since_check = 0
        irq = deliver_used_irq() if sent else False
        return f"D_NOTIFY:{b2s(sent)}:{b2s(irq)}", irq

    def do_efill(req_id: int, payload: bytes, rep_len: int) -> str:
        nonlocal total_bytes
        if not can_drain():
            return "EF_BLOCKED_NOT_LIVE"
        if not slot.enabled or slot.resetting:
            return "EF_BLOCKED_DISABLED"
        if aq is None:
            return "EF_INVALID"
        req = next((r for r in aq.in_flight if r.req_id == req_id), None)
        if req is None:
            return f"EF_QFAULT:C{b2s(latch_fault())}"
        if (
            mutant != "M23_TRACE_ALLOW_OOO_IN_ORDER"
            and aq.in_order
            and aq.in_flight[0].req_id != req_id
        ):
            return f"EF_QFAULT:C{b2s(latch_fault())}"
        drv_ok, dev_ok, err = check_entropy_request_and_response(
            req.readable, req.writable, len(payload), rep_len, None
        )
        if not (drv_ok and dev_ok):
            return f"EF_FAULT:{err}:C{b2s(latch_fault())}"
        aq.in_flight.remove(req)
        total_bytes += rep_len
        if not aq.is_packed:
            aq.next_used = (aq.next_used + 1) & 0xFFFF
            aq.completed_since_check += 1
            return f"EF_COMP_S:{req_id}:{rep_len}"
        u_i, u_w = aq.used_idx, aq.used_wrap
        aq.used_idx, aq.used_wrap = packed_adv(u_i, u_w, req.num_slots, aq.size)
        aq.completed_since_check += req.num_slots
        return f"EF_COMP_P:{req_id}:{rep_len}:{u_i}.{b2s(u_w)}"

    outs: List[str] = []
    if steps_raw and steps_raw not in ("-", "NONE"):
        for item in steps_raw.split(";"):
            sp = item.strip().split(":")
            op = sp[0]
            if op == "EPOP_S":
                q = parse_nat_or_hex(sp[1])
                av, hd = parse_nat_or_hex(sp[2]), parse_nat_or_hex(sp[3])
                a, l, fl = parse_nat_or_hex(sp[4]), parse_nat_or_hex(sp[5]), parse_nat_or_hex(sp[6])
                tag, _ = do_pop_split(q, av, hd, {hd: (a, l, fl, 0)}, {})
                outs.append(tag)
            elif op == "EPOP_SM":
                q = parse_nat_or_hex(sp[1])
                av, hd = parse_nat_or_hex(sp[2]), parse_nat_or_hex(sp[3])
                tag, _ = do_pop_split(
                    q, av, hd, parse_split_descs(sp[4]), parse_split_descs(sp[5])
                )
                outs.append(tag)
            elif op == "EPOP_P":
                q = parse_nat_or_hex(sp[1])
                idx, a, l = parse_nat_or_hex(sp[2]), parse_nat_or_hex(sp[3]), parse_nat_or_hex(sp[4])
                bid, fl = parse_nat_or_hex(sp[5]), parse_nat_or_hex(sp[6])
                tag, _ = do_pop_packed(q, {idx: (a, l, bid, fl)}, {})
                outs.append(tag)
            elif op == "EPOP_PM":
                q = parse_nat_or_hex(sp[1])
                tag, _ = do_pop_packed(q, parse_packed_descs(sp[2]), parse_packed_descs(sp[3]))
                outs.append(tag)
            elif op == "ECOMP_S":
                tag, _ = do_complete_entropy(parse_nat_or_hex(sp[1]), False, parse_nat_or_hex(sp[2]))
                outs.append(tag)
            elif op == "ECOMP_P":
                tag, _ = do_complete_entropy(parse_nat_or_hex(sp[1]), True, parse_nat_or_hex(sp[2]))
                outs.append(tag)
            elif op == "ENOTIFY_S":
                tag, _ = do_notify_split(
                    parse_nat_or_hex(sp[1]), parse_nat_or_hex(sp[2]), parse_nat_or_hex(sp[3])
                )
                outs.append(tag)
            elif op == "ENOTIFY_P":
                tag, _ = do_notify_packed(
                    parse_nat_or_hex(sp[1]),
                    int(sp[2]),
                    parse_nat_or_hex(sp[3]),
                    sp[4] == "1",
                )
                outs.append(tag)
            elif op == "ESERVE_S":
                q = parse_nat_or_hex(sp[1])
                av, hd = parse_nat_or_hex(sp[2]), parse_nat_or_hex(sp[3])
                a, l, fl = parse_nat_or_hex(sp[4]), parse_nat_or_hex(sp[5]), parse_nat_or_hex(sp[6])
                av_fl, ue = parse_nat_or_hex(sp[7]), parse_nat_or_hex(sp[8])
                ptag, popped_hd = do_pop_split(q, av, hd, {hd: (a, l, fl, 0)}, {})
                if popped_hd is None:
                    outs.append(ptag)
                else:
                    ctag, comp = do_complete_entropy(q, False, popped_hd)
                    if comp is None:
                        outs.append(ctag)
                    else:
                        ntag, irq = do_notify_split(q, av_fl, ue)
                        if ntag.startswith("D_QFAULT"):
                            outs.append(ntag)
                        else:
                            outs.append(f"D_SERVE_S:{comp[0]}:{comp[1]}:{b2s(irq)}")
            elif op == "ESERVE_P":
                q = parse_nat_or_hex(sp[1])
                idx, a, l = parse_nat_or_hex(sp[2]), parse_nat_or_hex(sp[3]), parse_nat_or_hex(sp[4])
                bid, fl = parse_nat_or_hex(sp[5]), parse_nat_or_hex(sp[6])
                mode, ev_i, ev_w = int(sp[7]), parse_nat_or_hex(sp[8]), sp[9] == "1"
                ptag, popped_bid = do_pop_packed(q, {idx: (a, l, bid, fl)}, {})
                if popped_bid is None:
                    outs.append(ptag)
                else:
                    ctag, comp = do_complete_entropy(q, True, popped_bid)
                    if comp is None:
                        outs.append(ctag)
                    else:
                        ntag, irq = do_notify_packed(q, mode, ev_i, ev_w)
                        if ntag.startswith("D_QFAULT"):
                            outs.append(ntag)
                        else:
                            outs.append(
                                f"D_SERVE_P:{comp[0]}:{comp[1]}:{comp[2]}.{b2s(comp[3])}:{b2s(irq)}"
                            )
            elif op == "EFILL":
                outs.append(
                    do_efill(
                        parse_nat_or_hex(sp[1]),
                        parse_hex_bytes(sp[2]),
                        parse_nat_or_hex(sp[3]),
                    )
                )
            elif op == "NR":
                latch_fault()
                outs.append("OK")
            elif op == "UC":
                off = parse_nat_or_hex(sp[1])
                bs = parse_hex_bytes(sp[2])
                if mutant == "M28_TRACE_ALLOW_EMPTY_UC" and off + len(bs) <= 0:
                    cfg_gen += 1
                    if is_live():
                        if kind == "pci":
                            if not msix_en:
                                isr |= PCI_ISR_CFG
                        else:
                            isr |= MMIO_INT_CFG
                    outs.append("OK")
                else:
                    outs.append("E:CFG_OOB")
            elif op == "CQR":
                q = parse_nat_or_hex(sp[1])
                if not can_reset_q_status():
                    outs.append("E:QCFG_DISALLOWED")
                elif q != 0 or not slot.resetting:
                    outs.append("E:BAD_QSEL")
                else:
                    slot = QSlot(size=q_max if kind == "pci" else 0, msix=slot.msix)
                    if mutant != "M22_TRACE_SKIP_RING_RESET_WIPE":
                        aq = None
                    outs.append("OK")
            elif op == "CS":
                ok_flag = sp[1] == "1"
                if suspend_transition != "suspending" or status != (15 | STATUS_SUSPEND):
                    outs.append("E:SUSPEND_NOT_PENDING")
                elif ok_flag:
                    if aq is not None and (len(aq.in_flight) > 0 or aq.completed_since_check > 0):
                        outs.append("E:SUSPEND_DRAIN_INCOMPLETE")
                    else:
                        status = (status & ~STATUS_DRIVER_OK) | STATUS_SUSPEND
                        suspend_transition = "none"
                        outs.append("OK")
                else:
                    suspend_transition = "none"
                    latch_fault()
                    outs.append("OK")
            elif op == "CR":
                ok_flag = sp[1] == "1"
                if suspend_transition != "resuming" or status != (15 | STATUS_SUSPEND):
                    outs.append("E:SUSPEND_NOT_PENDING")
                elif ok_flag:
                    status = (status & ~STATUS_SUSPEND) | STATUS_DRIVER_OK
                    suspend_transition = "none"
                    if deferred_cfg:
                        deferred_cfg = False
                        if kind == "pci":
                            if not msix_en:
                                isr |= PCI_ISR_CFG
                        else:
                            isr |= MMIO_INT_CFG
                    outs.append("OK")
                else:
                    suspend_transition = "none"
                    latch_fault()
                    outs.append("OK")
            elif kind == "pci":
                if op == "ISR":
                    v = isr
                    isr = 0
                    outs.append(f"R:{v}")
                elif op == "N":
                    w, raw_val = parse_nat_or_hex(sp[1]), parse_nat_or_hex(sp[2])
                    if not is_live():
                        outs.append("E:NOTIFY_BEFORE_DRIVER_OK")
                    else:
                        nd = has_bit(drv_feats, F_NOTIFICATION_DATA)
                        exp_w = 4 if nd else 2
                        if w != exp_w:
                            outs.append("E:NOTIFY_WIDTH_MISMATCH")
                        else:
                            vq_id = raw_val & 0xFFFF
                            if vq_id != 0 or not slot.enabled or slot.resetting:
                                outs.append("E:NOTIFY_INACTIVE_Q")
                            elif aq is None:
                                outs.append("OK:KINVALID")
                            elif not aq.is_packed:
                                if nd:
                                    av_i = (raw_val >> 16) & 0xFFFF
                                    pend = (av_i - aq.next_avail) & 0xFFFF
                                    if pend > aq.size:
                                        outs.append(f"OK:KFAULT:C{b2s(latch_fault())}")
                                    else:
                                        outs.append("OK")
                                else:
                                    outs.append("OK")
                            else:
                                if nd:
                                    noff = (raw_val >> 16) & 0x7FFF
                                    nwrap = ((raw_val >> 31) & 1) == 1
                                    if noff >= aq.size or (
                                        packed_dist(aq.size, aq.used_idx, aq.used_wrap, noff, nwrap)
                                        > aq.size
                                    ):
                                        outs.append(f"OK:KFAULT:C{b2s(latch_fault())}")
                                    else:
                                        outs.append("OK")
                                else:
                                    outs.append("OK")
                elif op in ("RDC", "WDC"):
                    if op == "WDC" and (
                        (status & STATUS_FEATURES_OK) == 0
                        or (status & (STATUS_SUSPEND | STATUS_FAILED | STATUS_NEEDS_RESET)) != 0
                    ):
                        outs.append("E:CFG_DISALLOWED")
                    else:
                        outs.append("E:CFG_OOB")
                elif op == "RC":
                    off, w = parse_nat_or_hex(sp[1]), parse_nat_or_hex(sp[2])
                    if off == 0x12 and w == 2:
                        outs.append(f"R:{ENTROPY_NUM_QUEUES}")
                    elif off == 0x14 and w == 1:
                        outs.append(f"R:{status}")
                    elif off == 0x18 and w == 2:
                        outs.append(f"R:{slot.size if q_sel == 0 else 0}")
                    elif off == 0x1C and w == 2:
                        outs.append(f"R:{1 if (q_sel == 0 and slot.enabled) else 0}")
                    elif off == 0x3A and w == 2:
                        if has_bit(drv_feats, F_RING_RESET) and feats_locked:
                            outs.append(f"R:{1 if (q_sel == 0 and slot.resetting) else 0}")
                        else:
                            outs.append("E:INVALID_ACCESS")
                    else:
                        outs.append("E:INVALID_ACCESS")
                elif op == "WC":
                    off, w, val = (
                        parse_nat_or_hex(sp[1]),
                        parse_nat_or_hex(sp[2]),
                        parse_nat_or_hex(sp[3]),
                    )
                    if off == 0x00 and w == 4:
                        if status & STATUS_SUSPEND:
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            df_sel = val % U32_MOD
                            outs.append("OK")
                    elif off == 0x08 and w == 4:
                        if status & STATUS_SUSPEND:
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            gf_sel = val % U32_MOD
                            outs.append("OK")
                    elif off == 0x0C and w == 4:
                        if feats_locked or (status & STATUS_DRIVER) == 0 or (status & STATUS_SUSPEND) != 0:
                            outs.append("E:FEAT_WRITE_DISALLOWED")
                        else:
                            drv_feats = write_feat_word(drv_feats, gf_sel, val)
                            outs.append("OK")
                    elif off == 0x10 and w == 2:
                        if status & STATUS_SUSPEND:
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            v16 = val % U16_MOD
                            cfg_vec = v16 if (msix_en and v16 < msix_cnt) else VIRTIO_MSI_NO_VECTOR
                            outs.append("OK")
                    elif off == 0x14 and w == 1:
                        outs.append(status_step(val))
                    elif off == 0x16 and w == 2:
                        if status & STATUS_SUSPEND:
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            q_sel = val % U16_MOD
                            outs.append("OK")
                    elif off == 0x18 and w == 2:
                        if q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        elif not can_cfg_q():
                            outs.append("E:QCFG_DISALLOWED")
                        elif slot.enabled:
                            outs.append("E:Q_ALREADY_ENABLED")
                        elif val == 0 or val > q_max or (
                            not has_bit(drv_feats, F_RING_PACKED) and not is_pow2(val)
                        ):
                            outs.append("E:BAD_QSIZE")
                        else:
                            slot.size = val
                            outs.append("OK")
                    elif off == 0x1A and w == 2:
                        v16 = val % U16_MOD
                        if status & STATUS_SUSPEND:
                            outs.append("E:CFG_DISALLOWED")
                        elif q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        else:
                            slot.msix = v16 if (msix_en and v16 < msix_cnt) else VIRTIO_MSI_NO_VECTOR
                            outs.append("OK")
                    elif off == 0x1C and w == 2:
                        if val == 0:
                            outs.append("E:QENABLE_ZERO_FORBIDDEN")
                        elif val != 1:
                            outs.append("E:BAD_QENABLE_VAL")
                        elif q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        elif slot.enabled:
                            outs.append("E:Q_ALREADY_ENABLED")
                        elif not can_cfg_q():
                            outs.append("E:QCFG_DISALLOWED")
                        elif not layout_wf(
                            has_bit(drv_feats, F_RING_PACKED),
                            slot.size,
                            slot.desc,
                            slot.drv,
                            slot.dev,
                            ram,
                        ):
                            outs.append("E:BAD_QLAYOUT")
                        else:
                            slot.enabled = True
                            ensure_active_q()
                            outs.append("OK")
                    elif off in (0x20, 0x24, 0x28, 0x2C, 0x30, 0x34) and w == 4:
                        if q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        elif not can_cfg_q():
                            outs.append("E:QCFG_DISALLOWED")
                        elif slot.enabled:
                            outs.append("E:Q_ALREADY_ENABLED")
                        else:
                            w32 = val % U32_MOD
                            if off == 0x20:
                                slot.desc = (slot.desc & ~0xFFFFFFFF) | w32
                            elif off == 0x24:
                                slot.desc = (slot.desc & 0xFFFFFFFF) | (w32 << 32)
                            elif off == 0x28:
                                slot.drv = (slot.drv & ~0xFFFFFFFF) | w32
                            elif off == 0x2C:
                                slot.drv = (slot.drv & 0xFFFFFFFF) | (w32 << 32)
                            elif off == 0x30:
                                slot.dev = (slot.dev & ~0xFFFFFFFF) | w32
                            else:
                                slot.dev = (slot.dev & 0xFFFFFFFF) | (w32 << 32)
                            outs.append("OK")
                    elif off == 0x3A and w == 2:
                        if not has_bit(drv_feats, F_RING_RESET) or not feats_locked:
                            outs.append("E:RING_RESET_UNNEGOTIATED")
                        elif val != 1:
                            outs.append("E:BAD_QRESET_VAL")
                        elif not can_reset_q_status():
                            outs.append("E:QCFG_DISALLOWED")
                        elif q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        else:
                            slot.resetting = True
                            slot.enabled = False
                            outs.append("OK")
                    else:
                        outs.append("E:INVALID_ACCESS")
            else:  # mmio
                if op == "R":
                    off, w = parse_nat_or_hex(sp[1]), parse_nat_or_hex(sp[2])
                    if off >= 0x100:
                        outs.append("E:CFG_OOB")
                    elif w != 4 or off % 4 != 0:
                        outs.append("E:BAD_WIDTH_OR_ALIGN")
                    elif off == 0x00:
                        outs.append(f"R:{MMIO_MAGIC}")
                    elif off == 0x04:
                        outs.append(f"R:{MMIO_VER}")
                    elif off == 0x08:
                        outs.append(f"R:{ENTROPY_DEVICE_ID}")
                    elif off == 0x0C:
                        outs.append(f"R:{vendor_id}")
                    elif off == 0x10:
                        outs.append(f"R:{read_feat_word(offered, df_sel)}")
                    elif off == 0x34:
                        outs.append(f"R:{q_max if q_sel == 0 else 0}")
                    elif off == 0x44:
                        outs.append(f"R:{1 if (q_sel == 0 and slot.enabled) else 0}")
                    elif off == 0x60:
                        outs.append(f"R:{isr}")
                    elif off == 0x70:
                        outs.append(f"R:{status}")
                    elif off == 0xC0:
                        if has_bit(drv_feats, F_RING_RESET) and feats_locked:
                            outs.append(f"R:{1 if (q_sel == 0 and slot.resetting) else 0}")
                        else:
                            outs.append("E:RING_RESET_UNNEGOTIATED")
                    elif off == 0xFC:
                        outs.append(f"R:{cfg_gen % U32_MOD}")
                    else:
                        outs.append("E:UNKNOWN_REG")
                elif op == "W":
                    off, w, val = (
                        parse_nat_or_hex(sp[1]),
                        parse_nat_or_hex(sp[2]),
                        parse_nat_or_hex(sp[3]),
                    )
                    if off >= 0x100:
                        if (
                            (status & STATUS_FEATURES_OK) == 0
                            or (status & (STATUS_SUSPEND | STATUS_FAILED | STATUS_NEEDS_RESET)) != 0
                        ):
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            outs.append("E:CFG_OOB")
                    elif w != 4 or off % 4 != 0:
                        outs.append("E:BAD_WIDTH_OR_ALIGN")
                    elif off == 0x14:
                        if status & STATUS_SUSPEND:
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            df_sel = val % U32_MOD
                            outs.append("OK")
                    elif off == 0x24:
                        if status & STATUS_SUSPEND:
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            gf_sel = val % U32_MOD
                            outs.append("OK")
                    elif off == 0x20:
                        if feats_locked or (status & STATUS_DRIVER) == 0 or (status & STATUS_SUSPEND) != 0:
                            outs.append("E:FEAT_WRITE_DISALLOWED")
                        else:
                            drv_feats = write_feat_word(drv_feats, gf_sel, val)
                            outs.append("OK")
                    elif off == 0x30:
                        if status & STATUS_SUSPEND:
                            outs.append("E:CFG_DISALLOWED")
                        else:
                            q_sel = val % U32_MOD
                            outs.append("OK")
                    elif off == 0x38:
                        v32 = val % U32_MOD
                        if q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        elif not can_cfg_q():
                            outs.append("E:QCFG_DISALLOWED")
                        elif slot.enabled:
                            outs.append("E:Q_ALREADY_READY")
                        elif v32 == 0 or v32 > q_max or (
                            not has_bit(drv_feats, F_RING_PACKED) and not is_pow2(v32)
                        ):
                            outs.append("E:BAD_QSIZE")
                        else:
                            slot.size = v32
                            outs.append("OK")
                    elif off == 0x44:
                        v32 = val % U32_MOD
                        if q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        elif v32 == 0:
                            if (
                                q_max == 0
                                or slot.resetting
                                or (status & STATUS_FEATURES_OK) == 0
                                or (status & (STATUS_SUSPEND | STATUS_FAILED | STATUS_NEEDS_RESET)) != 0
                            ):
                                outs.append("E:QCFG_DISALLOWED")
                            else:
                                slot.enabled = False
                                outs.append("OK")
                        elif v32 != 1:
                            outs.append("E:BAD_QREADY_VAL")
                        elif not can_cfg_q():
                            outs.append("E:QCFG_DISALLOWED")
                        elif slot.enabled:
                            outs.append("E:Q_ALREADY_READY")
                        elif not layout_wf(
                            has_bit(drv_feats, F_RING_PACKED),
                            slot.size,
                            slot.desc,
                            slot.drv,
                            slot.dev,
                            ram,
                        ):
                            outs.append("E:BAD_QLAYOUT")
                        else:
                            slot.enabled = True
                            ensure_active_q()
                            outs.append("OK")
                    elif off == 0x50:
                        v32 = val % U32_MOD
                        if not is_live():
                            outs.append("E:NOTIFY_BEFORE_DRIVER_OK")
                        else:
                            nd = has_bit(drv_feats, F_NOTIFICATION_DATA)
                            q_idx = (v32 & 0xFFFF) if nd else v32
                            if q_idx != 0 or not slot.enabled or slot.resetting:
                                outs.append("E:NOTIFY_INACTIVE_Q")
                            elif aq is None:
                                outs.append("OK:KINVALID")
                            elif not aq.is_packed:
                                if nd:
                                    av_i = (v32 >> 16) & 0xFFFF
                                    pend = (av_i - aq.next_avail) & 0xFFFF
                                    if pend > aq.size:
                                        outs.append(f"OK:KFAULT:C{b2s(latch_fault())}")
                                    else:
                                        outs.append("OK")
                                else:
                                    outs.append("OK")
                            else:
                                if nd:
                                    noff = (v32 >> 16) & 0x7FFF
                                    nwrap = ((v32 >> 31) & 1) == 1
                                    if noff >= aq.size or (
                                        packed_dist(aq.size, aq.used_idx, aq.used_wrap, noff, nwrap)
                                        > aq.size
                                    ):
                                        outs.append(f"OK:KFAULT:C{b2s(latch_fault())}")
                                    else:
                                        outs.append("OK")
                                else:
                                    outs.append("OK")
                    elif off == 0x64:
                        v32 = val % U32_MOD
                        if (v32 & ~MMIO_INT_KNOWN) != 0:
                            outs.append("E:BAD_INT_ACK")
                        else:
                            isr &= ~v32
                            outs.append("OK")
                    elif off == 0x70:
                        outs.append(status_step(val % U32_MOD))
                    elif off in (0x80, 0x84, 0x90, 0x94, 0xA0, 0xA4):
                        if q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        elif not can_cfg_q():
                            outs.append("E:QCFG_DISALLOWED")
                        elif slot.enabled:
                            outs.append("E:Q_ALREADY_READY")
                        else:
                            w32 = val % U32_MOD
                            if off == 0x80:
                                slot.desc = (slot.desc & ~0xFFFFFFFF) | w32
                            elif off == 0x84:
                                slot.desc = (slot.desc & 0xFFFFFFFF) | (w32 << 32)
                            elif off == 0x90:
                                slot.drv = (slot.drv & ~0xFFFFFFFF) | w32
                            elif off == 0x94:
                                slot.drv = (slot.drv & 0xFFFFFFFF) | (w32 << 32)
                            elif off == 0xA0:
                                slot.dev = (slot.dev & ~0xFFFFFFFF) | w32
                            else:
                                slot.dev = (slot.dev & 0xFFFFFFFF) | (w32 << 32)
                            outs.append("OK")
                    elif off == 0xC0:
                        v32 = val % U32_MOD
                        if not has_bit(drv_feats, F_RING_RESET) or not feats_locked:
                            outs.append("E:RING_RESET_UNNEGOTIATED")
                        elif v32 != 1:
                            outs.append("E:BAD_QRESET_VAL")
                        elif not can_reset_q_status():
                            outs.append("E:QCFG_DISALLOWED")
                        elif q_sel != 0:
                            outs.append("E:BAD_QSEL")
                        else:
                            slot.resetting = True
                            slot.enabled = False
                            outs.append("OK")
                    else:
                        outs.append("E:UNKNOWN_REG")

    in_flight = len(aq.in_flight) if aq is not None else 0
    exp_gen = (cfg_gen % 256) if kind == "pci" else (cfg_gen % U32_MOD)
    step_str = ",".join(outs) if outs else "-"
    return (
        f"RES|{status}|{fmt_hex(drv_feats)}|{b2s(feats_locked)}|{b2s(activated)}"
        f"|{isr}|{exp_gen}|{in_flight}|{total_bytes}|{step_str}"
    )


def eval_device_entropy_line(cmd: str, mutant: Optional[str] = None) -> str:
    parts = cmd.strip().split("|")
    op, args = parts[0], parts[1:]
    if op == "DEVICE_ENTROPY_CONFIG":
        return eval_entropy_config(args, mutant)
    if op == "DEVICE_ENTROPY_REQUEST":
        return eval_entropy_request(args, mutant)
    if op == "DEVICE_ENTROPY_TRACE":
        return eval_entropy_trace(args, mutant)
    raise ValueError(f"Unexpected opcode: {op}")


def run_oracle_lines(lines: List[str]) -> List[str]:
    if not ORACLE_BIN.is_file():
        raise FileNotFoundError(f"lean_virtio_oracle not built at {ORACLE_BIN}")
    proc = subprocess.run(
        [str(ORACLE_BIN)],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    return [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]


ALL_MUTANTS: List[str] = [
    "M01_WRONG_DEVICE_ID",
    "M02_WRONG_NUM_QUEUES",
    "M03_NONZERO_CFG_SPACE",
    "M04_ALLOW_DEVICE_BIT_0",
    "M05_ALLOW_DEVICE_BIT_23",
    "M06_ALLOW_DEVICE_BIT_50",
    "M07_ALLOW_RESERVED_BIT_128",
    "M08_MMIO_ALLOW_PCI_ONLY_FEAT",
    "M09_PCI_IGNORE_SRIOV_CAP",
    "M10_ACCEPT_UNOFFERED_FEAT",
    "M11_ACCEPT_MISSING_VERSION_1",
    "M12_ALLOW_READABLE_DESC",
    "M13_IGNORE_ZERO_LEN_READABLE",
    "M14_ALLOW_ZERO_WRITABLE_CAP",
    "M15_ALLOW_EMPTY_ENTROPY",
    "M16_ALLOW_ZERO_USED_LEN",
    "M17_ALLOW_USED_LEN_GT_CAP",
    "M18_ALLOW_USED_LEN_OVERFLOW32",
    "M19_ALLOW_USED_LEN_NE_WRITTEN",
    "M20_MUTATE_MEM_ON_REJECT",
    "M21_TRACE_SKIP_RESET_WIPE",
    "M22_TRACE_SKIP_RING_RESET_WIPE",
    "M23_TRACE_ALLOW_OOO_IN_ORDER",
    "M24_TRACE_SKIP_FAULT_NEEDS_RESET",
    "M25_TRACE_ALLOW_QUEUE_1",
    "M26_TRACE_IGNORE_MAX_CHUNK",
    "M27_TRACE_ALLOW_DEV_FEAT_FOK",
    "M28_TRACE_ALLOW_EMPTY_UC",
]

EXTRA_SCENARIOS: List[str] = [
    # Driver omitting VIRTIO_F_VERSION_1 fails entropyAcceptedFeaturesCheck
    "DEVICE_ENTROPY_CONFIG|pci|0|0x100000000|0x0|NONE",
    # Device omitting VIRTIO_F_VERSION_1 fails entropyOfferedFeaturesCheck
    "DEVICE_ENTROPY_CONFIG|mmio|0|0x0|0x0|NONE",
    # Upper high-range device-specific bit 127 rejected
    "DEVICE_ENTROPY_CONFIG|pci|0|0x80000000000000000000000100000000|0x100000000|NONE",
    # MMIO forbids PCI-only SR_IOV on both offer and accept
    "DEVICE_ENTROPY_CONFIG|mmio|1|0x2100000000|0x2100000000|NONE",
    # §3.4 Device Suspend + drain + CS/CR on PCI (negotiated VIRTIO_F_SUSPEND = bit 43 -> word1 0x801)
    (
        "DEVICE_ENTROPY_TRACE|pci|0x80100000000|8|0,0x1000000|"
        "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;"
        "WC:0x18:2:4;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x14:1:15;"
        "EPOP_S:0:1:0:0x4000:16:2;WC:0x14:1:31;CS:1;EPOP_S:0:2:1:0x4100:16:2;"
        "ECOMP_S:0:0;ENOTIFY_S:0:0:0;CS:1;WC:0x16:2:0;WC:0x14:1:31;CR:1"
    ),
    # §3.4 Device Suspend unnegotiated on MMIO -> E:SUSPEND_UNNEGOTIATED
    (
        "DEVICE_ENTROPY_TRACE|mmio|0x100000000|8|0,0x1000000|"
        "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;"
        "W:0x38:4:4;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;W:0x70:4:15;"
        "W:0x70:4:31;CS:1"
    ),
    # Overlapping writable descriptors execute deterministically in writeConsumerStream order
    "DEVICE_ENTROPY_REQUEST|-|0x20000,4;0x20002,4|010203040506|6|exec",
    # Rejected request with overlapping readable+writable leaves guest memory untouched
    "DEVICE_ENTROPY_REQUEST|0x20000,4|0x20000,4|deadbeef|4|exec",
    # Full 16-byte scatter-gather split across 4 ranges
    "DEVICE_ENTROPY_REQUEST|-|0x10000,3;0x20000,5;0x30000,4;0x40000,4|00112233445566778899aabbccddeeff|16|exec",
    # PCI Split EVENT_IDX suppression vs delivery across two consecutive completions
    "DEVICE_ENTROPY_TRACE|pci|0x120000000|16|0,0x1000000|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:0;WC:0x0C:4:0x20000000;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x14:1:15;EPOP_S:0:1:0:0x20000:8:2;ECOMP_S:0:0;ENOTIFY_S:0:0:5;EPOP_S:0:2:1:0x21000:8:2;ECOMP_S:0:1;ENOTIFY_S:0:0:1",
    # MMIO Packed non-pow2 with EVENT_IDX Desc suppression mode + Disable mode
    "DEVICE_ENTROPY_TRACE|mmio|0x520000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:0;W:0x20:4:0x20000000;W:0x24:4:1;W:0x20:4:5;W:0x70:4:11;W:0x38:4:5;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x2010;W:0x44:4:1;W:0x70:4:15;ESERVE_P:0:0:0x20000:8:1:0x82:1:0:1;ESERVE_P:0:1:0x21000:8:2:0x82:2:1:1",
    # MMIO Split zero-length writable descriptor triggers ZERO_WRITABLE_CAP device fault
    "DEVICE_ENTROPY_TRACE|mmio|0x100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;W:0x70:4:15;ESERVE_S:0:1:0:0x20000:0:2:0:0",
    # PCI Split maxChunk=0 triggers EMPTY_ENTROPY device fault + config IRQ
    "DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x1000000|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x14:1:15;ESERVE_S:0:1:0:0x20000:16:2:0:0|0:0:0:0",
    # MMIO vendorId propagation in extCfg + R:0x0C:4 readback
    "DEVICE_ENTROPY_TRACE|mmio|0x100000000|16|0,0x1000000|R:0x00:4;R:0x04:4;R:0x08:4;R:0x0C:4;R:0xFC:4|0x12345678:4",
    # PCI Split IN_ORDER FIFO completion succeeds cleanly (head 0 then head 1)
    "DEVICE_ENTROPY_TRACE|pci|0x900000000|16|0,0x1000000|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:9;WC:0x14:1:11;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x14:1:15;EPOP_S:0:1:0:0x20000:8:2;EPOP_S:0:2:1:0x21000:12:2;EFILL:0:aabb:2;EFILL:1:ccddeeff:4;ENOTIFY_S:0:0:0",
    # MMIO Packed IN_ORDER out-of-order EFILL faults and halts
    "DEVICE_ENTROPY_TRACE|mmio|0xd00000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0xd;W:0x70:4:11;W:0x38:4:5;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x2010;W:0x44:4:1;W:0x70:4:15;EPOP_P:0:0:0x20000:8:10:0x82;EPOP_P:0:1:0x21000:8:11:0x82;EFILL:11:deadbeef:4",
    # PCI non-truncating register bounds + non-empty UC OOB + NOTIFICATION_DATA doorbell kick fault
    "DEVICE_ENTROPY_TRACE|pci|0x14100000000|16|0,0x1000000|WC:0x14:1:256;WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x141;WC:0x14:1:11;WC:0x18:2:0x10008;WC:0x1C:2:0x10001;WC:0x3A:2:0x10001;UC:0:aa;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x14:1:15;N:2:0;N:4:0x00010000;N:4:0x00090000",
    # MMIO NOTIFICATION_DATA doorbell kick success & out-of-bounds avail jump fault + UC OOB + 128-bit feature parse
    "DEVICE_ENTROPY_TRACE|mmio|0x4100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x41;W:0x70:4:11;UC:0:deadbeef;W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;W:0x70:4:15;W:0x50:4:0x00020000;W:0x50:4:0x00090000",
    # 128-bit offered feature mask accepted by parseFeatureMaskM (bit 128 rejected at FEATURES_OK)
    "DEVICE_ENTROPY_TRACE|pci|0x100000000000000000000000100000000|16|0,0x1000000|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11",
    # PCI Entropy rejects offered device-specific bit 23 at FEATURES_OK even when driver accepts only VERSION_1
    "DEVICE_ENTROPY_TRACE|pci|0x100800000|16|0,0x1000000|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11",
    # MMIO Entropy rejects offered device-specific bit 127 at FEATURES_OK even when driver accepts only VERSION_1
    "DEVICE_ENTROPY_TRACE|mmio|0x80000000000000000000000100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11",
]


class TestDeviceEntropyOracle(unittest.TestCase):
    def test_schema_opcodes_complete(self) -> None:
        src = SCHEMA_LEAN.read_text(encoding="utf-8")
        tags = set(re.findall(r'"(DEVICE_[A-Z0-9_]+)"', src))
        self.assertTrue(
            {
                "DEVICE_ENTROPY_CONFIG",
                "DEVICE_ENTROPY_REQUEST",
                "DEVICE_ENTROPY_TRACE",
            }.issubset(tags)
        )
        self.assertIn("theorem fromWireTag?_wireTag", src)

    def test_static_vectors_schema_and_match_lean_oracle(self) -> None:
        doc = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        self.assertIn("lean_decls", doc)
        self.assertNotIn("lean_decl", doc)
        self.assertGreaterEqual(len(doc["vectors"]), 25)
        cmds = [v["command"] for v in doc["vectors"]]
        expected = [v["expected"] for v in doc["vectors"]]
        actual = run_oracle_lines(cmds)
        self.assertEqual(len(actual), len(cmds))
        for v, got, exp in zip(doc["vectors"], actual, expected):
            self.assertEqual(got, exp, f"Vector {v['id']} mismatch")

    def test_ffi_shared_library_parity_all_3_opcodes(self) -> None:
        if not FFI_SO.is_file():
            self.skipTest(f"liblean_virtio_ffi.so not built at {FFI_SO}")
        lib = ctypes.CDLL(str(FFI_SO))
        lib.lv_runtime_init.restype = ctypes.c_int
        lib.lv_abi_version.restype = ctypes.c_uint32
        lib.lv_clause_count.restype = ctypes.c_uint32
        lib.lv_so_dispatch_line.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t]
        lib.lv_so_dispatch_line.restype = ctypes.c_int
        self.assertEqual(lib.lv_runtime_init(), 0)
        self.assertEqual(lib.lv_abi_version(), 2)
        self.assertEqual(lib.lv_clause_count(), 64)

        doc = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        cmds = [v["command"] for v in doc["vectors"]] + EXTRA_SCENARIOS + [
            "DEVICE_ENTROPY_CONFIG|usb|0|0x100000000|0x100000000|NONE",
            "DEVICE_ENTROPY_REQUEST|-|0x20000,70000|aa|1|exec",
            "DEVICE_ENTROPY_TRACE|pci|0x100000000|0|0,0x10000|NONE",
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
                "DEVICE_ENTROPY_CONFIG",
                "DEVICE_ENTROPY_REQUEST",
                "DEVICE_ENTROPY_TRACE",
            },
        )

    def test_python_reference_matches_lean_oracle(self) -> None:
        doc = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        # Regression scenarios covering all 6 Entropy suspend / ring-reset / config-write edge cases
        regression_cmds = [
            # 1. Pre-DRIVER_OK SUSPEND write -> E:BAD_TRANS (not E:SUSPEND_UNNEGOTIATED)
            "DEVICE_ENTROPY_TRACE|pci|0x100000000|8|0,0x100000|WC:0x14:1:1;WC:0x14:1:0x11",
            # 2. NR during suspending/resuming clears suspend_transition and blocks CS/CR
            "DEVICE_ENTROPY_TRACE|pci|0x80100000000|8|0,0x100000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;WC:0x14:1:15;"
            "WC:0x14:1:31;NR;CS:1",
            "DEVICE_ENTROPY_TRACE|pci|0x80100000000|8|0,0x100000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;WC:0x14:1:15;"
            "WC:0x14:1:31;CS:1;WC:0x14:1:31;NR;CR:1",
            # 3. Config write during SUSPEND -> E:CFG_DISALLOWED (PCI WDC & MMIO W:0x100)
            "DEVICE_ENTROPY_TRACE|pci|0x80100000000|8|0,0x100000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;WC:0x14:1:15;"
            "WC:0x14:1:31;WDC:0:1:0",
            "DEVICE_ENTROPY_TRACE|mmio|0x80100000000|8|0,0x100000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x801;W:0x70:4:11;W:0x70:4:15;"
            "W:0x70:4:31;W:0x100:4:0",
            # 4. MMIO QueueReady = 0 blocked while suspended
            "DEVICE_ENTROPY_TRACE|mmio|0x80100000000|8|0,0x100000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x801;W:0x70:4:11;W:0x70:4:15;"
            "W:0x70:4:31;W:0x44:4:0",
            # 5. MMIO QueueReset write before FEATURES_OK -> E:RING_RESET_UNNEGOTIATED
            "DEVICE_ENTROPY_TRACE|mmio|0x10100000000|8|0,0x100000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x101;W:0xC0:4:1",
            # 6. PCI RC:0x3A:2 / MMIO R:0xC0:4 require VIRTIO_F_RING_RESET && feats_locked
            "DEVICE_ENTROPY_TRACE|pci|0x10100000000|8|0,0x100000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x101;RC:0x3A:2;WC:0x14:1:11;RC:0x3A:2",
            "DEVICE_ENTROPY_TRACE|mmio|0x10100000000|8|0,0x100000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x101;R:0xC0:4;W:0x70:4:11;R:0xC0:4",
        ]
        all_cmds = [v["command"] for v in doc["vectors"]] + EXTRA_SCENARIOS + regression_cmds
        lean_out = run_oracle_lines(all_cmds)
        self.assertEqual(len(lean_out), len(all_cmds))
        for cmd, got in zip(all_cmds, lean_out):
            ref = eval_device_entropy_line(cmd, mutant=None)
            self.assertEqual(
                got,
                ref,
                f"Reference mismatch on:\n  {cmd}\n  lean={got}\n  ref ={ref}",
            )

    def test_strict_parser_and_range_errors(self) -> None:
        bad = [
            ("DEVICE_ENTROPY_CONFIG|usb|0|0x100000000|0x100000000|NONE", "ERR|PARSE"),
            ("DEVICE_ENTROPY_CONFIG|pci|2|0x100000000|0x100000000|NONE", "ERR|RANGE"),
            ("DEVICE_ENTROPY_CONFIG|pci|true|0x100000000|0x100000000|NONE", "ERR|PARSE"),
            ("DEVICE_ENTROPY_CONFIG|pci|0|0xZZ|0x100000000|NONE", "ERR|PARSE"),
            ("DEVICE_ENTROPY_CONFIG|pci|0|0x100000000|0x100000000|R:0:256", "ERR|RANGE"),
            ("DEVICE_ENTROPY_CONFIG|pci|0|0x100000000|0x100000000|BAD:0:1", "ERR|PARSE"),
            ("DEVICE_ENTROPY_CONFIG|pci|0|0x100000000", "ERR|PARSE"),
            ("DEVICE_ENTROPY_REQUEST|-|0x20000,8|a|1", "ERR|PARSE"),
            ("DEVICE_ENTROPY_REQUEST|-|0x20000,8|zz|1", "ERR|PARSE"),
            ("DEVICE_ENTROPY_REQUEST|-|0x20000|aa|1", "ERR|PARSE"),
            ("DEVICE_ENTROPY_REQUEST|-|0x20000,8|aa|1|bogus", "ERR|PARSE"),
            ("DEVICE_ENTROPY_REQUEST|-|0x20000,70000|aa|1|exec", "ERR|RANGE"),
            ("DEVICE_ENTROPY_REQUEST|0x10000,40000|0x20000,40000|aa|1|exec", "ERR|RANGE"),
            ("DEVICE_ENTROPY_REQUEST|-|0x20000,8|aa|0x10000000000000000", "ERR|RANGE"),
            ("DEVICE_ENTROPY_TRACE|usb|0x100000000|16|0,0x10000|NONE", "ERR|PARSE"),
            ("DEVICE_ENTROPY_TRACE|pci|0x100000000|0|0,0x10000|NONE", "ERR|RANGE"),
            ("DEVICE_ENTROPY_TRACE|pci|0x100000000|65536|0,0x10000|NONE", "ERR|RANGE"),
            ("DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x10000|BADSTEP", "ERR|PARSE"),
            ("DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x10000|NONE|1:2049:0", "ERR|RANGE"),
            ("DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x10000|EFILL:65536:aa:1", "ERR|RANGE"),
            ("DEVICE_ENTROPY_TRACE|mmio|0x100000000|16|0,0x10000|ENOTIFY_P:0:4:0:1", "ERR|RANGE"),
        ]
        actual = run_oracle_lines([c for c, _ in bad])
        for (cmd, exp), got in zip(bad, actual):
            self.assertEqual(got, exp, f"Negative parse/range check failed for {cmd}")

    def test_mutation_adequacy_100_percent_kill_score(self) -> None:
        self.assertGreaterEqual(len(ALL_MUTANTS), 20)
        doc = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        all_cmds = [v["command"] for v in doc["vectors"]] + EXTRA_SCENARIOS
        baseline = [eval_device_entropy_line(cmd, mutant=None) for cmd in all_cmds]
        survivors: List[str] = []
        for mut in ALL_MUTANTS:
            killed = False
            for cmd, base in zip(all_cmds, baseline):
                if eval_device_entropy_line(cmd, mutant=mut) != base:
                    killed = True
                    break
            if not killed:
                survivors.append(mut)
        self.assertEqual(
            survivors,
            [],
            f"Surviving Entropy mutants ({len(survivors)}/{len(ALL_MUTANTS)}): {survivors}",
        )


if __name__ == "__main__":
    unittest.main()
