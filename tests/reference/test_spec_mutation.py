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
Cross-Validated Scenario Suite (>= 310 scenarios across all 18 Oracle commands)
and Reference-Evaluator Mutation Adequacy Suite for LeanVirtio.

Architecture & Role:
1. `test_multistep_scenarios_match_lean_oracle`:
   Executes all scenarios against the compiled Lean 4 native executable
   (`lean_virtio_oracle`) and verifies bit-for-bit agreement with the Python
   reference evaluator (`evaluate_command(..., mutant=None)`), covering:
   - Stateless & layout primitives (`VIRTQ_NEED_EVENT`, `PACKED_CURSOR_ADVANCE`,
     `PACKED_NOTIFY_OBLIGATION`, `SPLIT_LAYOUT_WF`, `PACKED_LAYOUT_WF`,
     `DECODE_SPLIT_DESC_LE`, `DECODE_PACKED_DESC_LE`),
   - Direct & 1-level `VIRTIO_F_INDIRECT_DESC` chain walkers
     (`SPLIT_INDIRECT_CHAIN_WALK`, `PACKED_INDIRECT_CHAIN_WALK`, `PACKED_CHAIN_WALK`),
   - Multi-lap notification suppression (`SPLIT_STATEFUL_NOTIFY`,
     `PACKED_STATEFUL_NOTIFY`, `PACKED_STATEFUL_TRACE`), and
   - Parameterized stateful queue traces (`SPLIT_QUEUE_TRACE`,
     `PACKED_QUEUE_TRACE`), including multi-descriptor (`PM`) chains, 1-level
     indirect tables, `AMB-01` zero-length read-after-write dichotomy, `AMB-07`
     ring/indirect/self/cross-request aliasing, `VIRTIO_F_IN_ORDER`, and
     `maxChainDescriptors`.
2. `test_reference_evaluator_mutation_kill_score`:
   Applies 52 single-fault semantic specification mutants to the cross-validated
   Python reference evaluator and asserts a 100% mutation kill score (0 surviving
   mutants), guaranteeing that the scenario suite has zero blind spots across all
   modeled protocol rules (while Lean kernel hygiene & traceability rules are
   independently enforced at compile/CI time by `traceability/check_trace.py`).
"""

from __future__ import annotations

import re
import subprocess
import unittest
from pathlib import Path
from typing import Dict, List, Optional, Tuple

SPEC_ROOT = Path(__file__).resolve().parents[2]
SPEC_DIR = SPEC_ROOT
ORACLE_BIN = SPEC_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"
SCHEMA_LEAN = SPEC_ROOT / "LeanVirtio" / "Oracle" / "Virtqueue" / "Schema.lean"

MAX_QUEUE_SIZE = 32768
U16_MOD = 65536
U32_MOD = 4294967296
U64_MOD = 1 << 64
F_NEXT = 1
F_WRITE = 2
F_INDIRECT = 4
F_AVAIL = 1 << 7
F_USED = 1 << 15


def mod16_sub(a: int, b: int) -> int:
    return (a - b) % U16_MOD


def is_power_of_two(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def virtq_need_event(event_idx: int, new_idx: int, old_idx: int, mutant: Optional[str] = None) -> bool:
    lhs = mod16_sub(new_idx - 1, event_idx)
    rhs = mod16_sub(new_idx, old_idx)
    if mutant == "M37_VIRTQ_NEED_EVENT_LE":
        return lhs <= rhs
    return lhs < rhs


def packed_advance(idx: int, wrap: int, step: int, size: int) -> Tuple[int, int]:
    total = idx + step
    laps = total // size
    rem = total % size
    new_wrap = wrap ^ (laps & 1)
    return (rem, new_wrap)


def packed_ring_distance(size: int, old_idx: int, old_wrap: int, new_idx: int, new_wrap: int) -> int:
    if old_wrap == new_wrap:
        return new_idx - old_idx if old_idx <= new_idx else (2 * size) - (old_idx - new_idx)
    return size + new_idx - old_idx


def packed_should_send_notify_dist(
    mode: int, size: int, e_idx: int, e_wrap: int, o_idx: int, o_wrap: int, n_idx: int, n_wrap: int
) -> bool:
    if mode == 0:
        return True
    if mode == 1:
        return False
    if mode == 2:
        if o_idx == n_idx and o_wrap == n_wrap:
            return False
        if size == 0 or o_idx >= size or n_idx >= size or e_idx >= size:
            return False
        total_advanced = packed_ring_distance(size, o_idx, o_wrap, n_idx, n_wrap)
        dist_to_event = packed_ring_distance(size, o_idx, o_wrap, e_idx, e_wrap)
        return dist_to_event < total_advanced
    return False


def regions_disjoint(a_base: int, a_len: int, b_base: int, b_len: int) -> bool:
    if a_len == 0 or b_len == 0:
        return True
    return (a_base + a_len <= b_base) or (b_base + b_len <= a_base)


def all_disjoint_from(regs: List[Tuple[int, int]], target: Tuple[int, int]) -> bool:
    return all(regions_disjoint(o, ln, target[0], target[1]) for o, ln in regs)


def pairwise_disjoint(regs: List[Tuple[int, int]]) -> bool:
    for i, r1 in enumerate(regs):
        for r2 in regs[i + 1 :]:
            if not regions_disjoint(r1[0], r1[1], r2[0], r2[1]):
                return False
    return True


def parse_regions_str(raw: str) -> List[Tuple[int, int]]:
    clean = raw.strip()
    if not clean or clean in ("-", "NONE"):
        return []
    out: List[Tuple[int, int]] = []
    for pair in clean.split(";"):
        o_s, l_s = pair.split(",")
        out.append((int(o_s), int(l_s)))
    return out


def fnv1a64_bytes(bs: List[int]) -> int:
    h = 0xCBF29CE484222325
    for b in bs:
        h = ((h ^ (b & 0xFF)) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def init_consumer_byte(addr: int) -> int:
    return ((addr * 131) + 0x5A) & 0xFF


def flat_ranges(regs: List[Tuple[int, int]]) -> List[int]:
    out: List[int] = []
    for addr, ln in regs:
        out.extend(range(addr, addr + ln))
    return out


def canonical_consumer_transform(req_bytes: List[int], resp_len: int) -> List[int]:
    out: List[int] = []
    n = len(req_bytes)
    for i in range(resp_len):
        base = 0x7E if n == 0 else req_bytes[i % n]
        out.append((base ^ 0x3C ^ (i & 0xFF)) & 0xFF)
    return out


def consumer_used_len_check_ref(
    writable: List[Tuple[int, int]],
    pay_len: int,
    rep_len: int,
    mutant: Optional[str] = None,
) -> bool:
    w_cap = sum(ln for _, ln in writable)
    eq_ok = (
        (rep_len <= pay_len)
        if mutant == "M48_CONSUMER_USED_LEN_ALLOW_MISMATCH"
        else (rep_len == pay_len)
    )
    cap_ok = True if mutant == "M49_CONSUMER_USED_LEN_DROP_CAP" else (pay_len <= w_cap)
    u32_ok = True if mutant == "M50_CONSUMER_USED_LEN_DROP_U32" else (pay_len < U32_MOD)
    return eq_ok and cap_ok and u32_ok


def split_has_pending_avail_ref(
    avail_idx: int, next_avail: int, mutant: Optional[str] = None
) -> bool:
    av16 = avail_idx % U16_MOD
    nx16 = next_avail % U16_MOD
    if mutant == "M54_SPLIT_PENDING_NONWRAPPING_LT":
        return nx16 < av16
    return av16 != nx16


def walk_split_direct_chain_ref(
    *,
    sz: int,
    head: int,
    desc_arr: List[Tuple[int, int, int, int]],
    ram: List[Tuple[int, int]],
    zero_len_raw_violation: bool = True,
    mutant: Optional[str] = None,
) -> Tuple[Optional[str], List[Tuple[int, int]], List[Tuple[int, int]]]:
    """Direct-chain walker matching `LeanVirtio.chainSpec` + `chainErrWireTag`."""
    limit_bound = sz if mutant != "M09_SPLIT_INDEX_LE_SIZE" else sz + 1
    fuel = sz
    idx = head
    seen_writable = False
    readable: List[Tuple[int, int]] = []
    writable: List[Tuple[int, int]] = []
    total_bytes = 0

    while True:
        if fuel == 0:
            return ("LoopOrTooLong", [], [])
        if idx >= limit_bound:
            return ("IndexOutOfBounds", [], [])
        if idx >= len(desc_arr):
            return ("ReadFault", [], [])
        addr, length, flags, nxt = desc_arr[idx]
        is_ind = (flags & F_INDIRECT) != 0
        is_w = (flags & F_WRITE) != 0
        has_next = (flags & F_NEXT) != 0

        if is_ind and mutant != "M10_ALLOW_UNNEGOTIATED_INDIRECT":
            return ("UnnegotiatedFlag", [], [])
        raw_check = length > 0 or (
            zero_len_raw_violation and mutant != "M31_IGNORE_AMB01_ZERO_LEN_RAW"
        )
        if seen_writable and not is_w and raw_check and mutant != "M16_ALLOW_READ_AFTER_WRITE":
            return ("WriteFollowedByRead", [], [])
        if is_w and (length > 0 or zero_len_raw_violation):
            seen_writable = True
        if total_bytes + length > U32_MOD and mutant != "M17_ALLOW_2_32_BYTE_OVERFLOW":
            return ("TotalLenOverflow", [], [])
        if length > 0 and not valid_segment(ram, addr, length):
            return ("RegionInvalid", [], [])

        if length > 0:
            if is_w:
                writable.append((addr, length))
            else:
                readable.append((addr, length))
        total_bytes += length
        fuel -= 1
        if has_next:
            idx = nxt
        else:
            return (None, readable, writable)


def fmt_regions(regs: List[Tuple[int, int]]) -> str:
    if not regs:
        return "-"
    return ";".join(f"{o},{ln}" for o, ln in regs)


def valid_segment(ram: List[Tuple[int, int]], seg_off: int, seg_len: int) -> bool:
    if seg_len == 0:
        return True
    if seg_off + seg_len > U64_MOD:
        return False
    cur = seg_off
    stop = seg_off + seg_len
    for _ in range(seg_len + 1):
        if cur >= stop:
            return True
        matched = next(
            (r for r in ram if r[1] > 0 and r[0] + r[1] <= U64_MOD and r[0] <= cur < r[0] + r[1]),
            None,
        )
        if matched is None:
            return False
        cur = matched[0] + matched[1]
    return cur >= stop


def parse_raw16_bytes(raw: str) -> List[int]:
    clean = raw.strip()
    if "," in clean:
        return [int(x) for x in clean.split(",")]
    return [int(clean[i : i + 2], 16) for i in range(0, 32, 2)]


def walk_split_chain_ref(
    *,
    sz: int,
    ind_feat: bool,
    in_ord: bool,
    head: int,
    dir_map: Dict[int, Tuple[int, int, int, int]],
    ind_map: Dict[int, Tuple[int, int, int, int]],
    ram: List[Tuple[int, int]],
    zero_len_raw_violation: bool = True,
    max_total_bytes: int = U32_MOD,
    mutant: Optional[str] = None,
) -> Tuple[Optional[str], List[Tuple[int, int]], List[Tuple[int, int]], int, int]:
    """Return `(err_tag_or_None, readable_regs, writable_regs, total_bytes, steps)`."""
    limit_bound = sz if mutant != "M09_SPLIT_INDEX_LE_SIZE" else sz + 1
    if sz == 0 or head >= limit_bound:
        return ("INDEX_OOB", [], [], 0, 0)
    cur = head
    fuel = sz
    seen_write = False
    readable: List[Tuple[int, int]] = []
    writable: List[Tuple[int, int]] = []
    total_bytes = 0
    steps = 0

    while True:
        if fuel == 0:
            return ("LOOP_OR_LIMIT", [], [], 0, 0)
        if cur >= limit_bound:
            return ("INDEX_OOB", [], [], 0, 0)
        if cur not in dir_map:
            return ("ORACLE_FAULT", [], [], 0, 0)
        addr, length, flags, nxt = dir_map[cur]
        has_next = (flags & F_NEXT) != 0
        has_write = (flags & F_WRITE) != 0
        has_ind = (flags & F_INDIRECT) != 0

        if has_ind:
            if not ind_feat and mutant != "M10_ALLOW_UNNEGOTIATED_INDIRECT":
                return ("UNNEGOTIATED_INDIRECT", [], [], 0, 0)
            if has_next and mutant != "M11_ALLOW_INDIRECT_WITH_NEXT":
                return ("INDIRECT_WITH_NEXT", [], [], 0, 0)
            if (length == 0 or length % 16 != 0) and mutant != "M12_ALLOW_UNALIGNED_INDIRECT_LEN":
                return ("BAD_INDIRECT_LEN", [], [], 0, 0)
            if not valid_segment(ram, addr, length) and mutant != "M13_IGNORE_INDIRECT_TABLE_RAM_BOUNDS":
                return ("BAD_INDIRECT_SEG", [], [], 0, 0)
            table_cnt = length // 16
            if steps == 0 and table_cnt > sz:
                return ("LOOP_OR_LIMIT", [], [], 0, 0)
            ifuel = table_cnt if steps == 0 else min(fuel, table_cnt)
            ic = 0
            while True:
                if ifuel == 0:
                    return ("LOOP_OR_LIMIT", [], [], 0, 0)
                if ic >= table_cnt:
                    return ("INDIRECT_INDEX_OOB", [], [], 0, 0)
                if ic not in ind_map:
                    return ("ORACLE_FAULT", [], [], 0, 0)
                ia, il, ifl, inxt = ind_map[ic]
                i_next = (ifl & F_NEXT) != 0
                i_write = (ifl & F_WRITE) != 0
                i_ind = (ifl & F_INDIRECT) != 0
                if i_ind and mutant != "M14_ALLOW_NESTED_INDIRECT":
                    return ("NESTED_INDIRECT", [], [], 0, 0)
                if in_ord and i_next and inxt != ic + 1 and mutant != "M15_IGNORE_INDIRECT_IN_ORDER":
                    return ("INDIRECT_IN_ORDER", [], [], 0, 0)
                if il > 0 and not valid_segment(ram, ia, il):
                    return ("BAD_BUFFER_SEG", [], [], 0, 0)
                raw_check = il > 0 or (
                    zero_len_raw_violation and mutant != "M31_IGNORE_AMB01_ZERO_LEN_RAW"
                )
                if seen_write and not i_write and raw_check and mutant != "M16_ALLOW_READ_AFTER_WRITE":
                    return ("WRITE_ORDER", [], [], 0, 0)
                if total_bytes + il > max_total_bytes and mutant != "M17_ALLOW_2_32_BYTE_OVERFLOW":
                    return ("TOTAL_LEN_OVERFLOW", [], [], 0, 0)
                if i_write and (il > 0 or zero_len_raw_violation):
                    seen_write = True
                if il > 0:
                    if i_write:
                        writable.append((ia, il))
                    else:
                        readable.append((ia, il))
                total_bytes += il
                steps += 1
                ifuel -= 1
                if i_next:
                    ic = inxt
                else:
                    return (None, readable, writable, total_bytes, steps)
        else:
            exp_next = 0 if (cur + 1 == sz) else (cur + 1)
            if in_ord and has_next and nxt != exp_next and mutant != "M34_IGNORE_QUEUE_IN_ORDER":
                return ("DIRECT_IN_ORDER", [], [], 0, 0)
            if length > 0 and not valid_segment(ram, addr, length):
                return ("BAD_BUFFER_SEG", [], [], 0, 0)
            raw_check = length > 0 or (
                zero_len_raw_violation and mutant != "M31_IGNORE_AMB01_ZERO_LEN_RAW"
            )
            if seen_write and not has_write and raw_check and mutant != "M16_ALLOW_READ_AFTER_WRITE":
                return ("WRITE_ORDER", [], [], 0, 0)
            if total_bytes + length > max_total_bytes and mutant != "M17_ALLOW_2_32_BYTE_OVERFLOW":
                return ("TOTAL_LEN_OVERFLOW", [], [], 0, 0)
            if has_write and (length > 0 or zero_len_raw_violation):
                seen_write = True
            if length > 0:
                if has_write:
                    writable.append((addr, length))
                else:
                    readable.append((addr, length))
            total_bytes += length
            steps += 1
            fuel -= 1
            if has_next:
                cur = nxt
            else:
                return (None, readable, writable, total_bytes, steps)


def walk_packed_chain_ref(
    *,
    sz: int,
    ind_feat: bool,
    av_idx: int,
    av_wrap: int,
    dir_map: Dict[int, Tuple[int, int, int, int]],
    ind_map: Dict[int, Tuple[int, int, int, int]],
    ram: List[Tuple[int, int]],
    zero_len_raw_violation: bool = True,
    mutant: Optional[str] = None,
) -> Tuple[str, int, List[Tuple[int, int]], List[Tuple[int, int]], int, int, int]:
    """Return `(status_or_err, buf_id, readable, writable, total_bytes, next_idx, next_wrap)`.
    `status_or_err` is `'OK'`, `'NONE'`, or an error tag."""
    if sz == 0 or av_idx >= sz:
        return ("INDEX_OOB", 0, [], [], 0, 0, 0)
    if av_idx not in dir_map:
        return ("ORACLE_FAULT", 0, [], [], 0, 0, 0)
    d0_addr, d0_len, d0_id, d0_flags = dir_map[av_idx]
    d0_avail = ((d0_flags & F_AVAIL) != 0) == (av_wrap == 1) and ((d0_flags & F_USED) != 0) == (av_wrap == 0)
    if not d0_avail:
        return ("NONE", 0, [], [], 0, 0, 0)

    if (d0_flags & F_INDIRECT) != 0:
        if not ind_feat and mutant != "M10_ALLOW_UNNEGOTIATED_INDIRECT":
            return ("UNNEGOTIATED_INDIRECT", 0, [], [], 0, 0, 0)
        if (d0_flags & F_NEXT) != 0 and mutant != "M18_ALLOW_PACKED_INDIRECT_WITH_NEXT":
            return ("INDIRECT_IN_CHAINED_LIST", 0, [], [], 0, 0, 0)
        if (d0_len == 0 or d0_len % 16 != 0) and mutant != "M12_ALLOW_UNALIGNED_INDIRECT_LEN":
            return ("BAD_INDIRECT_LEN", 0, [], [], 0, 0, 0)
        cnt = d0_len // 16
        if cnt > sz:
            return ("LOOP_OR_LIMIT", 0, [], [], 0, 0, 0)
        if not valid_segment(ram, d0_addr, d0_len) and mutant != "M13_IGNORE_INDIRECT_TABLE_RAM_BOUNDS":
            return ("BAD_INDIRECT_SEG", 0, [], [], 0, 0, 0)
        seen_write = False
        readable: List[Tuple[int, int]] = []
        writable: List[Tuple[int, int]] = []
        total_bytes = 0
        for i in range(cnt):
            if i not in ind_map:
                return ("ORACLE_FAULT", 0, [], [], 0, 0, 0)
            ia, il, _iid, ifl = ind_map[i]
            if (ifl & ~F_WRITE) != 0 and mutant != "M19_ALLOW_PACKED_INDIRECT_EXTRA_FLAGS":
                return ("BAD_INDIRECT_FLAGS", 0, [], [], 0, 0, 0)
            i_write = (ifl & F_WRITE) != 0
            if il > 0 and not valid_segment(ram, ia, il):
                return ("BAD_BUFFER_SEG", 0, [], [], 0, 0, 0)
            raw_check = il > 0 or (
                zero_len_raw_violation and mutant != "M31_IGNORE_AMB01_ZERO_LEN_RAW"
            )
            if seen_write and not i_write and raw_check and mutant != "M16_ALLOW_READ_AFTER_WRITE":
                return ("WRITE_ORDER", 0, [], [], 0, 0, 0)
            if i_write and (il > 0 or zero_len_raw_violation):
                seen_write = True
            if il > 0:
                if i_write:
                    writable.append((ia, il))
                else:
                    readable.append((ia, il))
            total_bytes += il
        next_idx, next_wrap = packed_advance(av_idx, av_wrap, 1, sz)
        return ("OK", d0_id, readable, writable, total_bytes, next_idx, next_wrap)

    cur_idx, cur_wrap = av_idx, av_wrap
    fuel = sz
    seen_write = False
    readable = []
    writable = []
    total_bytes = 0
    while True:
        if fuel == 0:
            return ("LOOP_OR_LIMIT", 0, [], [], 0, 0, 0)
        if cur_idx not in dir_map:
            return ("ORACLE_FAULT", 0, [], [], 0, 0, 0)
        ca, cl, cid, cfl = dir_map[cur_idx]
        c_avail = ((cfl & F_AVAIL) != 0) == (cur_wrap == 1) and ((cfl & F_USED) != 0) == (cur_wrap == 0)
        if not c_avail:
            if mutant == "M20_PACKED_MIDCHAIN_UNAVAIL_AS_NONE":
                return ("NONE", 0, [], [], 0, 0, 0)
            return ("MID_CHAIN_UNAVAIL", 0, [], [], 0, 0, 0)
        if (cfl & F_INDIRECT) != 0:
            return ("INDIRECT_IN_CHAINED_LIST", 0, [], [], 0, 0, 0)
        if cl > 0 and not valid_segment(ram, ca, cl):
            return ("BAD_BUFFER_SEG", 0, [], [], 0, 0, 0)
        c_write = (cfl & F_WRITE) != 0
        raw_check = cl > 0 or (
            zero_len_raw_violation and mutant != "M31_IGNORE_AMB01_ZERO_LEN_RAW"
        )
        if seen_write and not c_write and raw_check and mutant != "M16_ALLOW_READ_AFTER_WRITE":
            return ("WRITE_ORDER", 0, [], [], 0, 0, 0)
        if c_write and (cl > 0 or zero_len_raw_violation):
            seen_write = True
        if cl > 0:
            if c_write:
                writable.append((ca, cl))
            else:
                readable.append((ca, cl))
        total_bytes += cl
        fuel -= 1
        next_idx, next_wrap = packed_advance(cur_idx, cur_wrap, 1, sz)
        if (cfl & F_NEXT) != 0:
            cur_idx, cur_wrap = next_idx, next_wrap
        else:
            return ("OK", cid, readable, writable, total_bytes, next_idx, next_wrap)


def parse_queue_policy_spec(spec: str) -> dict:
    tokens = [t.strip() for t in spec.split(",")]
    if not tokens or tokens[0] != "oasis":
        raise ValueError(f"Expected OASIS strict base 'oasis', got: {spec!r}")
    cfg = {
        "zero_len_raw": True,
        "reject_jump": True,
        "enforce_af": True,
        "validate_pk_kick": True,
        "max_descs": None,
        "forbid_ring_alias": True,
        "forbid_self_alias": True,
        "forbid_collision": True,
        "in_order": False,
        "ei": True,
        "ind": False,
    }
    for m in tokens[1:]:
        if m == "ind":
            cfg["ind"] = True
        elif m == "no_ind":
            cfg["ind"] = False
        elif m == "ei":
            cfg["ei"] = True
        elif m == "no_ei":
            cfg["ei"] = False
        elif m == "in_order":
            cfg["in_order"] = True
        elif m == "amb01_perm":
            cfg["zero_len_raw"] = False
        elif m == "amb01_strict":
            cfg["zero_len_raw"] = True
        elif m == "allow_self_alias":
            cfg["forbid_self_alias"] = False
        elif m == "forbid_self_alias":
            cfg["forbid_self_alias"] = True
        elif m == "allow_ring_alias":
            cfg["forbid_ring_alias"] = False
        elif m == "forbid_ring_alias":
            cfg["forbid_ring_alias"] = True
        elif m == "allow_inflight_collision":
            cfg["forbid_collision"] = False
        elif m == "forbid_inflight_collision":
            cfg["forbid_collision"] = True
        elif m == "allow_kick_wrap":
            cfg["validate_pk_kick"] = False
        elif m == "forbid_kick_wrap":
            cfg["validate_pk_kick"] = True
        elif m == "allow_avail_bounds":
            cfg["reject_jump"] = False
        elif m == "forbid_avail_bounds":
            cfg["reject_jump"] = True
        elif m == "allow_drv_event_check":
            cfg["enforce_af"] = False
        elif m == "forbid_drv_event_check":
            cfg["enforce_af"] = True
        elif m.startswith("max_descs="):
            cfg["max_descs"] = int(m.split("=", 1)[1])
        else:
            raise ValueError(f"Unknown policy modifier: {m}")
    return cfg


def parse_chain_policy_tag(tag: str) -> bool:
    if tag in ("strict", "amb01_strict"):
        return True
    if tag == "amb01_perm":
        return False
    raise ValueError(f"Unknown chain policy tag: {tag}")


def evaluate_command(cmd: str, mutant: Optional[str] = None) -> str:
    """Reference evaluator matching LeanVirtio (`Oracle/Main.lean` + `LeanVirtio/{Core,Virtqueue}/*`),
    parameterized by an optional single-fault `mutant` ID."""
    parts = cmd.strip().split("|")
    kind = parts[0]

    if kind == "VIRTQ_NEED_EVENT":
        e, n, o = int(parts[1]), int(parts[2]), int(parts[3])
        return f"RES|{1 if virtq_need_event(e, n, o, mutant=mutant) else 0}"

    if kind == "PACKED_CURSOR_ADVANCE":
        c, w, a, s = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
        if mutant == "M36_PACKED_CURSOR_ADVANCE_DROP_WRAP":
            ni, nw = (c + a) % s, w
        else:
            ni, nw = packed_advance(c, w, a, s)
        return f"RES|{ni}|{nw}"

    if kind == "PACKED_NOTIFY_OBLIGATION":
        ei = int(parts[1]) == 1
        m, s, e, ew, o, ow, n, nw = (int(x) for x in parts[2:10])
        if m == 0:
            return "RES|1|MUST"
        if m == 1:
            return "RES|0|SHOULD_NOT"
        if m == 2:
            if not ei:
                return "RES|0|MAY"
            hit = packed_should_send_notify_dist(2, s, e, ew, o, ow, n, nw)
            return "RES|1|MUST" if hit else "RES|0|SHOULD_NOT"
        return "RES|0|MAY"

    if kind == "SPLIT_LAYOUT_WF":
        sz, desc, av, us = (int(x) for x in parts[1:5])
        regs = parse_regions_str(parts[5])
        rings_disj = (
            True
            if mutant == "M39_SPLIT_LAYOUT_ALLOW_OVERLAP"
            else pairwise_disjoint([(desc, 16 * sz), (av, 6 + 2 * sz), (us, 6 + 8 * sz)])
        )
        ok = (
            0 < sz <= MAX_QUEUE_SIZE
            and is_power_of_two(sz)
            and desc % 16 == 0
            and av % 2 == 0
            and us % 4 == 0
            and valid_segment(regs, desc, 16 * sz)
            and valid_segment(regs, av, 6 + 2 * sz)
            and valid_segment(regs, us, 6 + 8 * sz)
            and rings_disj
        )
        return f"RES|{1 if ok else 0}"

    if kind == "PACKED_LAYOUT_WF":
        sz, desc, av, us = (int(x) for x in parts[1:5])
        regs = parse_regions_str(parts[5])
        rings_disj = (
            True
            if mutant == "M40_PACKED_LAYOUT_ALLOW_OVERLAP"
            else pairwise_disjoint([(desc, 16 * sz), (av, 4), (us, 4)])
        )
        ok = (
            0 < sz <= MAX_QUEUE_SIZE
            and desc % 16 == 0
            and av % 4 == 0
            and us % 4 == 0
            and valid_segment(regs, desc, 16 * sz)
            and valid_segment(regs, av, 4)
            and valid_segment(regs, us, 4)
            and rings_disj
        )
        return f"RES|{1 if ok else 0}"

    if kind == "DECODE_SPLIT_DESC_LE":
        bs = parse_raw16_bytes(parts[1])
        addr = sum(bs[i] << (8 * i) for i in range(8))
        ln = sum(bs[8 + i] << (8 * i) for i in range(4))
        flags = bs[12] + (bs[13] << 8)
        nxt = bs[14] + (bs[15] << 8)
        return f"RES|OK|{addr}|{ln}|{flags}|{nxt}"

    if kind == "DECODE_PACKED_DESC_LE":
        bs = parse_raw16_bytes(parts[1])
        addr = sum(bs[i] << (8 * i) for i in range(8))
        ln = sum(bs[8 + i] << (8 * i) for i in range(4))
        did = bs[12] + (bs[13] << 8)
        flags = bs[14] + (bs[15] << 8)
        return f"RES|OK|{addr}|{ln}|{did}|{flags}"

    if kind == "SPLIT_STATEFUL_NOTIFY":
        ei = int(parts[1]) == 1
        af = int(parts[2])
        ue = int(parts[3])
        nu = int(parts[4]) % U16_MOD
        lnu = int(parts[5]) % U16_MOD
        cnt = int(parts[6])
        if cnt == 0:
            return "RES|0" if mutant != "M00_NOTIFY_ON_ZERO_USED" else "RES|1"
        if ei:
            if mutant == "M01_DROP_SPLIT_MULTILAP_GUARD":
                res = virtq_need_event(ue, nu, lnu)
            elif mutant == "M02_SPLIT_MULTILAP_OFF_BY_ONE":
                res = (cnt > U16_MOD) or virtq_need_event(ue, nu, lnu)
            elif mutant == "M03_SPLIT_EVENT_LE_INSTEAD_OF_LT":
                res = (cnt >= U16_MOD) or (mod16_sub(nu - 1, ue) <= mod16_sub(nu, lnu))
            else:
                res = (cnt >= U16_MOD) or virtq_need_event(ue, nu, lnu, mutant=mutant)
            return f"RES|{1 if res else 0}"
        res = ((af & 1) != 0) if mutant == "M04_INVERT_NO_INTERRUPT_FLAG" else ((af & 1) == 0)
        return f"RES|{1 if res else 0}"

    if kind == "PACKED_STATEFUL_NOTIFY":
        ei = int(parts[1]) == 1
        mode = int(parts[2])
        sz = int(parts[3])
        e_idx, e_w = int(parts[4]), int(parts[5])
        s_idx, s_w = int(parts[6]), int(parts[7])
        u_idx, u_w = int(parts[8]), int(parts[9])
        cnt = int(parts[10])
        if cnt == 0:
            return "RES|0"
        if mode == 1:
            return "RES|0" if mutant != "M05_PACKED_DISABLE_NOTIFIES" else "RES|1"
        if mode == 0:
            return "RES|1"
        if mode == 2:
            if not ei:
                return "RES|1" if mutant != "M06_PACKED_NO_EI_SUPPRESSES_DESC" else "RES|0"
            if mutant == "M07_DROP_PACKED_MULTILAP_GUARD":
                res = packed_should_send_notify_dist(2, sz, e_idx, e_w, s_idx, s_w, u_idx, u_w)
            elif mutant == "M08_PACKED_MULTILAP_SINGLE_SIZE":
                res = (cnt >= sz) or packed_should_send_notify_dist(2, sz, e_idx, e_w, s_idx, s_w, u_idx, u_w)
            else:
                res = (cnt >= 2 * sz) or packed_should_send_notify_dist(2, sz, e_idx, e_w, s_idx, s_w, u_idx, u_w)
            return f"RES|{1 if res else 0}"
        return "RES|0"

    if kind == "SPLIT_INDIRECT_CHAIN_WALK":
        sz = int(parts[1])
        ind_feat = int(parts[2]) == 1
        in_ord = int(parts[3]) == 1
        head = int(parts[4])
        dir_map = {}
        if parts[5] and parts[5] not in ("NONE", "-"):
            for item in parts[5].split(";"):
                idx_s, a_s, l_s, f_s, n_s = item.split(",")
                dir_map[int(idx_s)] = (int(a_s), int(l_s), int(f_s), int(n_s))
        ind_map = {}
        if parts[6] and parts[6] not in ("NONE", "-"):
            for item in parts[6].split(";"):
                idx_s, a_s, l_s, f_s, n_s = item.split(",")
                ind_map[int(idx_s)] = (int(a_s), int(l_s), int(f_s), int(n_s))
        pol_tag = parts[7] if len(parts) > 7 else "strict"
        z_raw = parse_chain_policy_tag(pol_tag)
        err, rd, wr, tot, steps = walk_split_chain_ref(
            sz=sz,
            ind_feat=ind_feat,
            in_ord=in_ord,
            head=head,
            dir_map=dir_map,
            ind_map=ind_map,
            ram=[(0, 0x10000000)],
            zero_len_raw_violation=z_raw,
            max_total_bytes=U32_MOD,
            mutant=mutant,
        )
        if err is not None:
            return f"RES|ERR|{err}"
        return f"RES|OK|{len(rd)}|{len(wr)}|{tot}|{steps}"

    if kind == "PACKED_INDIRECT_CHAIN_WALK":
        sz = int(parts[1])
        ind_feat = int(parts[2]) == 1
        av_idx = int(parts[3])
        av_wrap = int(parts[4])
        dir_map = {}
        if parts[5] and parts[5] not in ("NONE", "-"):
            for item in parts[5].split(";"):
                idx_s, a_s, l_s, id_s, f_s = item.split(",")
                dir_map[int(idx_s)] = (int(a_s), int(l_s), int(id_s), int(f_s))
        ind_map = {}
        if parts[6] and parts[6] not in ("NONE", "-"):
            for item in parts[6].split(";"):
                idx_s, a_s, l_s, id_s, f_s = item.split(",")
                ind_map[int(idx_s)] = (int(a_s), int(l_s), int(id_s), int(f_s))
        pol_tag = parts[7] if len(parts) > 7 else "strict"
        z_raw = parse_chain_policy_tag(pol_tag)
        st_tag, bid, rd, wr, tot, n_idx, n_wrap = walk_packed_chain_ref(
            sz=sz,
            ind_feat=ind_feat,
            av_idx=av_idx,
            av_wrap=av_wrap,
            dir_map=dir_map,
            ind_map=ind_map,
            ram=[(0, 0x10000000)],
            zero_len_raw_violation=z_raw,
            mutant=mutant,
        )
        if st_tag == "NONE":
            return "RES|NONE"
        if st_tag != "OK":
            return f"RES|ERR|{st_tag}"
        return f"RES|OK|{bid}|{len(rd)}|{len(wr)}|{tot}|{n_idx}|{n_wrap}"

    if kind == "PACKED_CHAIN_WALK":
        sz = int(parts[1])
        ind_feat = int(parts[2]) == 1
        av_idx = int(parts[3])
        av_wrap = int(parts[4])
        regs = parse_regions_str(parts[5])
        dir_map = {}
        if parts[6] and parts[6] not in ("NONE", "-"):
            for i, item in enumerate(parts[6].split(";")):
                a_s, l_s, id_s, f_s = item.split(",")
                dir_map[i] = (int(a_s), int(l_s), int(id_s), int(f_s))
        ind_map = {}
        if parts[7] and parts[7] not in ("NONE", "-"):
            for i, item in enumerate(parts[7].split(";")):
                a_s, l_s, id_s, f_s = item.split(",")
                ind_map[i] = (int(a_s), int(l_s), int(id_s), int(f_s))
        cols: List[str] = []
        for z_raw in (True, False):
            st_tag, bid, rd, wr, tot, _ni, _nw = walk_packed_chain_ref(
                sz=sz,
                ind_feat=ind_feat,
                av_idx=av_idx,
                av_wrap=av_wrap,
                dir_map=dir_map,
                ind_map=ind_map,
                ram=regs,
                zero_len_raw_violation=z_raw,
                mutant=mutant,
            )
            if st_tag == "OK":
                cols.append(f"RES|OK|{fmt_regions(rd)}|{fmt_regions(wr)}|{tot}|{bid}")
            elif st_tag == "NONE":
                cols.append("RES|ERR|HeadNotAvailable")
            else:
                cols.append(f"RES|ERR|{st_tag}")
        return "\t".join(cols)

    if kind == "PACKED_STATEFUL_TRACE":
        rsz = int(parts[1])
        sig_idx, sig_wrap = 0, 1
        us_idx, us_wrap = 0, 1
        bs: List[str] = []
        obs: List[str] = []
        for step_s in parts[2].split(";"):
            u_s, m_s, ei_s, ew_s = step_s.split(",")
            u, m, ei, ew = int(u_s), int(m_s), int(ei_s), int(ew_s)
            us_idx, us_wrap = packed_advance(us_idx, us_wrap, u, rsz)
            if u == 0:
                b = False
            elif m == 1:
                b = mutant == "M05_PACKED_DISABLE_NOTIFIES"
            elif m == 0:
                b = True
            elif m == 2:
                if mutant == "M07_DROP_PACKED_MULTILAP_GUARD":
                    b = packed_should_send_notify_dist(2, rsz, ei, ew, sig_idx, sig_wrap, us_idx, us_wrap)
                elif mutant == "M08_PACKED_MULTILAP_SINGLE_SIZE":
                    b = (u >= rsz) or packed_should_send_notify_dist(
                        2, rsz, ei, ew, sig_idx, sig_wrap, us_idx, us_wrap
                    )
                else:
                    b = (u >= 2 * rsz) or packed_should_send_notify_dist(
                        2, rsz, ei, ew, sig_idx, sig_wrap, us_idx, us_wrap
                    )
            else:
                b = False
            bs.append("1" if b else "0")
            obs.append("MAY" if m == 3 else ("MUST" if b else "SHOULD_NOT"))
            sig_idx, sig_wrap = us_idx, us_wrap
        return f"RES|{','.join(bs)}|{','.join(obs)}"

    if kind == "SPLIT_QUEUE_TRACE":
        pcfg = parse_queue_policy_spec(parts[1])
        sz = int(parts[2])
        acts = parts[3].split(";") if parts[3].strip() else []
        next_avail = 0
        next_used = 0
        last_checked = 0
        used_since = 0
        # (head, writable_cap, readable, writable)
        in_flight: List[Tuple[int, int, List[Tuple[int, int]], List[Tuple[int, int]]]] = []
        needs_reset = False
        last_tag = "NONE"

        desc_reg = (0x1000, 16 * sz)
        avail_reg = (0x400000 if sz > 128 else 0x3000, 6 + 2 * sz)
        used_reg = (0x800000 if sz > 128 else 0x4000, 6 + 8 * sz)
        ram = [(0, 0x10000000)]

        def apply_split_fault() -> None:
            nonlocal needs_reset, last_tag
            needs_reset = True
            last_tag = "FAULT"

        for act in acts:
            fields = act.split(":")
            op = fields[0]
            if op != "R" and needs_reset and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                last_tag = "HALTED"
                continue
            if op == "R":
                next_avail = 0
                next_used = 0
                last_checked = 0
                used_since = 0
                in_flight = []
                needs_reset = False
                last_tag = "RESET"
            elif op == "K":
                av = int(fields[1]) % U16_MOD
                delta = mod16_sub(av, next_avail)
                if pcfg["reject_jump"] and delta > sz and mutant != "M22_IGNORE_AVAIL_IDX_JUMP":
                    apply_split_fault()
                else:
                    last_tag = "SPURIOUS"
            elif op in ("P", "PM"):
                av = int(fields[1]) % U16_MOD
                hd = int(fields[2]) % U16_MOD
                if op == "P":
                    addr, length, fl = int(fields[3]), int(fields[4]), int(fields[5])
                    dir_map = {hd: (addr, length, fl, 0)}
                    ind_map = {}
                else:
                    dir_map = {}
                    if fields[3] and fields[3] not in ("NONE", "-"):
                        for item in fields[3].split("+"):
                            i_s, a_s, l_s, f_s, n_s = item.split(",")
                            dir_map[int(i_s)] = (int(a_s), int(l_s), int(f_s), int(n_s))
                    ind_map = {}
                    if fields[4] and fields[4] not in ("NONE", "-"):
                        for item in fields[4].split("+"):
                            i_s, a_s, l_s, f_s, n_s = item.split(",")
                            ind_map[int(i_s)] = (int(a_s), int(l_s), int(f_s), int(n_s))

                delta = mod16_sub(av, next_avail)
                jump_bad = (delta >= sz) if mutant == "M23_AVAIL_JUMP_GE_INSTEAD_OF_GT" else (delta > sz)
                if pcfg["reject_jump"] and jump_bad and mutant != "M22_IGNORE_AVAIL_IDX_JUMP":
                    apply_split_fault()
                    continue
                if delta == 0:
                    last_tag = "SPURIOUS"
                    continue
                if hd >= sz:
                    if mutant == "M24_ALLOW_OOB_AVAIL_HEAD":
                        hd = hd % sz
                    else:
                        apply_split_fault()
                        continue
                if pcfg["forbid_collision"] and (len(in_flight) >= sz or any(r[0] == hd for r in in_flight)):
                    apply_split_fault()
                    continue

                err, rd, wr, _tot, steps = walk_split_chain_ref(
                    sz=sz,
                    ind_feat=pcfg["ind"],
                    in_ord=pcfg["in_order"],
                    head=hd,
                    dir_map=dir_map,
                    ind_map=ind_map,
                    ram=ram,
                    zero_len_raw_violation=pcfg["zero_len_raw"],
                    max_total_bytes=U32_MOD,
                    mutant=mutant,
                )
                if err is not None:
                    apply_split_fault()
                    continue

                ind_reg: Optional[Tuple[int, int]] = None
                cur_probe = hd
                for _ in range(sz):
                    if cur_probe >= sz or cur_probe not in dir_map:
                        break
                    pa, pl, pfl, pnxt = dir_map[cur_probe]
                    if (pfl & F_INDIRECT) != 0:
                        ind_reg = (pa, pl)
                        break
                    if (pfl & F_NEXT) != 0:
                        cur_probe = pnxt
                    else:
                        break

                if (
                    pcfg["max_descs"] is not None
                    and steps > pcfg["max_descs"]
                    and mutant != "M35_IGNORE_MAX_CHAIN_DESCS"
                ):
                    apply_split_fault()
                    continue

                all_bufs = rd + wr
                buf_ring_ok = (
                    all_disjoint_from(all_bufs, desc_reg)
                    and all_disjoint_from(all_bufs, avail_reg)
                    and all_disjoint_from(all_bufs, used_reg)
                )
                ind_ring_ok = True
                if ind_reg is not None and mutant != "M33_BYPASS_INDIRECT_RING_DISJOINT":
                    ind_ring_ok = (
                        regions_disjoint(ind_reg[0], ind_reg[1], *desc_reg)
                        and regions_disjoint(ind_reg[0], ind_reg[1], *avail_reg)
                        and regions_disjoint(ind_reg[0], ind_reg[1], *used_reg)
                    )
                if pcfg["forbid_ring_alias"] and not (buf_ring_ok and ind_ring_ok) and mutant != "M25_BYPASS_AMB07_RING_DISJOINT":
                    apply_split_fault()
                    continue

                self_ok = pairwise_disjoint(wr) and all(all_disjoint_from(rd, w) for w in wr)
                ind_wr_ok = True if ind_reg is None else all_disjoint_from(wr, ind_reg)
                ind_rd_ok = True if ind_reg is None else all_disjoint_from(rd, ind_reg)
                cross_ok = ind_rd_ok and all(
                    all(all_disjoint_from(r_rd + r_wr, w) for w in wr)
                    and all(
                        all_disjoint_from(all_bufs, rw)
                        and (True if ind_reg is None else regions_disjoint(rw[0], rw[1], *ind_reg))
                        for rw in r_wr
                    )
                    for _, _, r_rd, r_wr in in_flight
                )
                if (
                    pcfg["forbid_self_alias"]
                    and not (self_ok and ind_wr_ok and cross_ok)
                    and mutant != "M32_BYPASS_BUFFER_SELF_ALIAS"
                ):
                    apply_split_fault()
                    continue

                next_avail = (next_avail + 1) % U16_MOD
                w_cap = sum(ln for _, ln in wr)
                in_flight.append((hd, w_cap, rd, wr))
                last_tag = "POPPED"
            elif op == "C":
                hd = int(fields[1]) % U16_MOD
                bw = int(fields[2])
                idx_match = next((i for i, r in enumerate(in_flight) if r[0] == hd), None)
                if idx_match is None and mutant != "M28_ALLOW_UNKNOWN_COMPLETION_ID":
                    apply_split_fault()
                    continue
                if (
                    pcfg["in_order"]
                    and idx_match is not None
                    and idx_match != 0
                    and mutant != "M34_IGNORE_QUEUE_IN_ORDER"
                ):
                    apply_split_fault()
                    continue
                w_cap = in_flight[idx_match][1] if idx_match is not None else bw
                if (bw > w_cap and mutant != "M26_IGNORE_WRITTEN_OVERFLOW") or bw >= U32_MOD:
                    apply_split_fault()
                    continue
                if idx_match is not None:
                    in_flight.pop(idx_match)
                next_used = (next_used + 1) % U16_MOD
                used_since += 1
                last_tag = "COMPLETED"
            elif op == "N":
                af = int(fields[1]) % U16_MOD
                ue = int(fields[2]) % U16_MOD
                af_valid = af in (0, 1)
                if pcfg["enforce_af"] and not af_valid and mutant != "M43_SPLIT_ALLOW_BAD_AVAIL_FLAGS":
                    apply_split_fault()
                    continue
                if used_since == 0:
                    fire = mutant == "M00_NOTIFY_ON_ZERO_USED"
                elif pcfg["ei"]:
                    if mutant == "M01_DROP_SPLIT_MULTILAP_GUARD":
                        fire = virtq_need_event(ue, next_used, last_checked)
                    elif mutant == "M02_SPLIT_MULTILAP_OFF_BY_ONE":
                        fire = (used_since > U16_MOD) or virtq_need_event(ue, next_used, last_checked)
                    elif mutant == "M03_SPLIT_EVENT_LE_INSTEAD_OF_LT":
                        fire = (used_since >= U16_MOD) or (
                            mod16_sub(next_used - 1, ue) <= mod16_sub(next_used, last_checked)
                        )
                    else:
                        fire = (used_since >= U16_MOD) or virtq_need_event(
                            ue, next_used, last_checked, mutant=mutant
                        )
                else:
                    fire = ((af & 1) != 0) if mutant == "M04_INVERT_NO_INTERRUPT_FLAG" else ((af & 1) == 0)
                last_checked = next_used
                used_since = 0
                last_tag = "NOTIFY_1" if fire else "NOTIFY_0"
            elif op == "E":
                uf = int(fields[1]) % U16_MOD
                bad_uf = (
                    (uf != 0 and mutant != "M27_ALLOW_NONZERO_USED_FLAGS_UNDER_EI")
                    if pcfg["ei"]
                    else (uf not in (0, 1) and mutant != "M44_SPLIT_ALLOW_BAD_USED_FLAGS_NO_EI")
                )
                if bad_uf:
                    apply_split_fault()
                else:
                    last_tag = "EVENT_IDX_UPDATED"

        return f"RES|{next_avail}|{next_used}|{last_checked}|{used_since}|{len(in_flight)}|{1 if needs_reset else 0}|{last_tag}"

    if kind == "PACKED_QUEUE_TRACE":
        pcfg = parse_queue_policy_spec(parts[1])
        sz = int(parts[2])
        acts = parts[3].split(";") if parts[3].strip() else []
        av_idx, av_wrap = 0, 1
        us_idx, us_wrap = 0, 1
        sig_idx, sig_wrap = 0, 1
        used_since = 0
        # (bid, head_slot, slot_count, w_cap, readable, writable)
        in_flight: List[Tuple[int, int, int, int, List[Tuple[int, int]], List[Tuple[int, int]]]] = []
        owned_slots: List[int] = []
        needs_reset = False
        last_tag = "NONE"

        desc_reg = (0x1000, 16 * sz)
        drv_reg = (0x400000 if sz > 128 else 0x3000, 4)
        dev_reg = (0x800000 if sz > 128 else 0x3010, 4)
        ram = [(0, 0x10000000)]

        def apply_packed_fault() -> None:
            nonlocal needs_reset, last_tag
            needs_reset = True
            last_tag = "FAULT"

        for act in acts:
            fields = act.split(":")
            op = fields[0]
            if op != "R" and needs_reset and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                last_tag = "HALTED"
                continue
            if op == "R":
                av_idx, av_wrap = 0, 1
                us_idx, us_wrap = 0, 1
                sig_idx, sig_wrap = 0, 1
                used_since = 0
                in_flight = []
                owned_slots = []
                needs_reset = False
                last_tag = "RESET"
            elif op == "K":
                off = int(fields[1])
                w = int(fields[2])
                wrap_ok = (off < sz) and (packed_ring_distance(sz, us_idx, us_wrap, off, w) <= sz)
                if pcfg["reject_jump"] and off >= sz:
                    apply_packed_fault()
                elif pcfg["validate_pk_kick"] and not wrap_ok and mutant != "M42_PACKED_KICK_ALLOW_UNREACHABLE_WRAP":
                    apply_packed_fault()
                else:
                    last_tag = "SPURIOUS"
            elif op in ("P", "PM"):
                if op == "P":
                    idx = int(fields[1])
                    addr, length, bid, fl = int(fields[2]), int(fields[3]), int(fields[4]), int(fields[5])
                    dir_map = {idx: (addr, length, bid, fl)}
                    ind_map = {}
                else:
                    dir_map = {}
                    if fields[1] and fields[1] not in ("NONE", "-"):
                        for item in fields[1].split("+"):
                            i_s, a_s, l_s, id_s, f_s = item.split(",")
                            dir_map[int(i_s)] = (int(a_s), int(l_s), int(id_s), int(f_s))
                    ind_map = {}
                    if fields[2] and fields[2] not in ("NONE", "-"):
                        for item in fields[2].split("+"):
                            i_s, a_s, l_s, id_s, f_s = item.split(",")
                            ind_map[int(i_s)] = (int(a_s), int(l_s), int(id_s), int(f_s))

                st_tag, bid, rd, wr, _tot, next_idx, next_wrap = walk_packed_chain_ref(
                    sz=sz,
                    ind_feat=pcfg["ind"],
                    av_idx=av_idx,
                    av_wrap=av_wrap,
                    dir_map=dir_map,
                    ind_map=ind_map,
                    ram=ram,
                    zero_len_raw_violation=pcfg["zero_len_raw"],
                    mutant=mutant,
                )
                if st_tag == "NONE":
                    last_tag = "NO_AVAIL"
                    continue
                if st_tag != "OK":
                    apply_packed_fault()
                    continue

                slot_count = packed_ring_distance(sz, av_idx, av_wrap, next_idx, next_wrap)
                new_slots = [(av_idx + i) % sz for i in range(slot_count)]
                d0 = dir_map[av_idx]
                total_descs = (d0[1] // 16) if (d0[3] & F_INDIRECT) != 0 else slot_count
                ind_reg = (d0[0], d0[1]) if (d0[3] & F_INDIRECT) != 0 else None

                if (
                    pcfg["max_descs"] is not None
                    and total_descs > pcfg["max_descs"]
                    and mutant != "M35_IGNORE_MAX_CHAIN_DESCS"
                ):
                    apply_packed_fault()
                    continue

                if pcfg["forbid_collision"] and (
                    len(in_flight) >= sz
                    or any(r[0] == bid for r in in_flight)
                    or any(s in owned_slots for s in new_slots)
                ):
                    apply_packed_fault()
                    continue

                all_bufs = rd + wr
                buf_ring_ok = (
                    all_disjoint_from(all_bufs, desc_reg)
                    and all_disjoint_from(all_bufs, drv_reg)
                    and all_disjoint_from(all_bufs, dev_reg)
                )
                ind_ring_ok = True
                if ind_reg is not None and mutant != "M33_BYPASS_INDIRECT_RING_DISJOINT":
                    ind_ring_ok = (
                        regions_disjoint(ind_reg[0], ind_reg[1], *desc_reg)
                        and regions_disjoint(ind_reg[0], ind_reg[1], *drv_reg)
                        and regions_disjoint(ind_reg[0], ind_reg[1], *dev_reg)
                    )
                if pcfg["forbid_ring_alias"] and not (buf_ring_ok and ind_ring_ok) and mutant != "M25_BYPASS_AMB07_RING_DISJOINT":
                    apply_packed_fault()
                    continue

                self_ok = pairwise_disjoint(wr) and all(all_disjoint_from(rd, w) for w in wr)
                ind_wr_ok = True if ind_reg is None else all_disjoint_from(wr, ind_reg)
                ind_rd_ok = True if ind_reg is None else all_disjoint_from(rd, ind_reg)
                cross_ok = ind_rd_ok and all(
                    all(all_disjoint_from(r_rd + r_wr, w) for w in wr)
                    and all(
                        all_disjoint_from(all_bufs, rw)
                        and (True if ind_reg is None else regions_disjoint(rw[0], rw[1], *ind_reg))
                        for rw in r_wr
                    )
                    for _, _, _, _, r_rd, r_wr in in_flight
                )
                if (
                    pcfg["forbid_self_alias"]
                    and not (self_ok and ind_wr_ok and cross_ok)
                    and mutant != "M32_BYPASS_BUFFER_SELF_ALIAS"
                ):
                    apply_packed_fault()
                    continue

                head_slot = av_idx
                if mutant == "M30_PACKED_NO_WRAP_FLIP":
                    av_idx = (av_idx + slot_count) % sz
                else:
                    av_idx, av_wrap = next_idx, next_wrap
                w_cap = sum(ln for _, ln in wr)
                in_flight.append((bid, head_slot, slot_count, w_cap, rd, wr))
                owned_slots.extend(new_slots)
                last_tag = "POPPED"
            elif op == "C":
                bid = int(fields[1])
                bw = int(fields[2])
                idx_match = next((i for i, r in enumerate(in_flight) if r[0] == bid), None)
                if idx_match is None and mutant != "M28_ALLOW_UNKNOWN_COMPLETION_ID":
                    apply_packed_fault()
                    continue
                if (
                    pcfg["in_order"]
                    and idx_match is not None
                    and idx_match != 0
                    and mutant != "M34_IGNORE_QUEUE_IN_ORDER"
                ):
                    apply_packed_fault()
                    continue
                w_cap = in_flight[idx_match][3] if idx_match is not None else bw
                slot_cnt = in_flight[idx_match][2] if idx_match is not None else 1
                if (bw > w_cap and mutant != "M26_IGNORE_WRITTEN_OVERFLOW") or bw >= U32_MOD:
                    apply_packed_fault()
                    continue
                if idx_match is not None:
                    in_flight.pop(idx_match)
                    rel = {(us_idx + i) % sz for i in range(slot_cnt)}
                    owned_slots = [s for s in owned_slots if s not in rel]
                us_idx, us_wrap = packed_advance(us_idx, us_wrap, slot_cnt, sz)
                used_since += slot_cnt
                last_tag = "COMPLETED"
            elif op == "N":
                mode = int(fields[1])
                e_idx = int(fields[2])
                e_wrap = int(fields[3])
                mode_ok = (mode in (0, 1)) or (mode == 2 and pcfg["ei"] and e_idx < sz)
                if pcfg["enforce_af"] and not mode_ok:
                    apply_packed_fault()
                    continue
                if used_since == 0:
                    fire = False
                elif mode == 1:
                    fire = mutant == "M05_PACKED_DISABLE_NOTIFIES"
                elif mode == 0:
                    fire = True
                elif mode == 2:
                    if not pcfg["ei"]:
                        fire = mutant != "M06_PACKED_NO_EI_SUPPRESSES_DESC"
                    else:
                        fire = (used_since >= 2 * sz) or packed_should_send_notify_dist(
                            2, sz, e_idx, e_wrap, sig_idx, sig_wrap, us_idx, us_wrap
                        )
                else:
                    fire = False
                sig_idx, sig_wrap = us_idx, us_wrap
                used_since = 0
                last_tag = "NOTIFY_1" if fire else "NOTIFY_0"

        return f"RES|{av_idx}|{av_wrap}|{us_idx}|{us_wrap}|{used_since}|{len(in_flight)}|{1 if needs_reset else 0}|{last_tag}"

    if kind == "CONSUMER_ACCESS_AUDIT":
        r_regs = parse_regions_str(parts[1])
        w_regs = parse_regions_str(parts[2])
        pay_len = int(parts[3])
        rep_len = int(parts[4])
        ops_raw = parts[5].strip()
        do_exec = len(parts) > 6 and parts[6].strip() == "exec"

        ops: List[Tuple[str, int, int, int]] = []
        if ops_raw and ops_raw not in ("-", "NONE"):
            for item in ops_raw.split(";"):
                k_tok, reg_tok = item.strip().split(":")
                reg_parts = [int(x) for x in reg_tok.strip().split(",")]
                k_clean = k_tok.strip()
                if len(reg_parts) == 2:
                    a, ln = reg_parts
                    ops.append((k_clean, a, ln, ln if k_clean == "W" else 0))
                elif len(reg_parts) == 3 and k_clean == "W":
                    a, ln, p_ln = reg_parts
                    ops.append(("W", a, ln, p_ln))
                else:
                    raise ValueError(f"Invalid consumer op: {item}")

        acc_ok = True
        for op_k, a, ln, p_ln in ops:
            op_addrs = range(a, a + ln)
            if op_k == "R":
                ok = (
                    True
                    if mutant == "M45_CONSUMER_ALLOW_READ_OOB"
                    else all(any(ra <= x < ra + rl for ra, rl in r_regs) for x in op_addrs)
                )
            elif op_k == "W":
                allowed_regs = (
                    (r_regs + w_regs) if mutant == "M46_CONSUMER_ALLOW_WRITE_RO" else w_regs
                )
                ok = (p_ln == ln) and all(
                    any(ra <= x < ra + rl for ra, rl in allowed_regs) for x in op_addrs
                )
            elif op_k == "D":
                allowed_regs = (
                    (r_regs + w_regs) if mutant == "M47_CONSUMER_ALLOW_DISCARD_RO" else w_regs
                )
                ok = all(any(ra <= x < ra + rl for ra, rl in allowed_regs) for x in op_addrs)
            else:
                raise ValueError(f"Unknown consumer op tag: {op_k}")
            if not ok:
                acc_ok = False

        len_ok = consumer_used_len_check_ref(w_regs, pay_len, rep_len, mutant=mutant)
        both_ok = acc_ok and len_ok
        if not do_exec:
            return f"RES|{1 if acc_ok else 0}|{1 if len_ok else 0}|{1 if both_ok else 0}"

        mem_overlay: Dict[int, int] = {}
        reads_flat: List[int] = []
        for op_k, a, ln, p_ln in ops:
            if op_k == "R":
                reads_flat.extend(mem_overlay.get(x, init_consumer_byte(x)) for x in range(a, a + ln))
            elif op_k == "W":
                for x in range(a, a + min(ln, p_ln)):
                    mem_overlay[x] = 0x42
            elif op_k == "D":
                for x in range(a, a + ln):
                    mem_overlay[x] = 0
        r_hash = fnv1a64_bytes([mem_overlay.get(x, init_consumer_byte(x)) for x in flat_ranges(r_regs)])
        w_hash = fnv1a64_bytes([mem_overlay.get(x, init_consumer_byte(x)) for x in flat_ranges(w_regs)])
        obs_hash = fnv1a64_bytes(reads_flat)
        return (
            f"RES|{1 if acc_ok else 0}|{1 if len_ok else 0}|{1 if both_ok else 0}|"
            f"{r_hash}|{w_hash}|{obs_hash}"
        )

    if kind == "SPLIT_CONSUMER_STEP":
        sz = int(parts[1])
        head = int(parts[2])
        r_len = int(parts[3])
        w_len = int(parts[4])
        max_alloc = int(parts[5])
        _split_off = int(parts[6])
        regs = parse_regions_str(parts[7])
        desc_arr: List[Tuple[int, int, int, int]] = []
        if parts[8].strip() and parts[8].strip() not in ("-", "NONE"):
            for q in parts[8].strip().split(";"):
                a_s, l_s, f_s, n_s = q.strip().split(",")
                desc_arr.append((int(a_s), int(l_s), int(f_s), int(n_s)))

        rings_disj = (
            True
            if mutant == "M39_SPLIT_LAYOUT_ALLOW_OVERLAP"
            else pairwise_disjoint([(0, 16 * sz), (0x1000, 6 + 2 * sz), (0x2000, 6 + 8 * sz)])
        )
        wf = (
            0 < sz <= MAX_QUEUE_SIZE
            and is_power_of_two(sz)
            and valid_segment(regs, 0, 16 * sz)
            and valid_segment(regs, 0x1000, 6 + 2 * sz)
            and valid_segment(regs, 0x2000, 6 + 8 * sz)
            and rings_disj
        )
        if not wf:
            return "ERR|QUEUE\tERR|QUEUE"

        cols: List[str] = []
        for z_raw in (True, False):
            err, readable, writable = walk_split_direct_chain_ref(
                sz=sz,
                head=head,
                desc_arr=desc_arr,
                ram=regs,
                zero_len_raw_violation=z_raw,
                mutant=mutant,
            )
            if err is not None:
                cols.append(f"RES|ERR|{err}")
                continue
            read_cap = sum(ln for _, ln in readable)
            write_cap = sum(ln for _, ln in writable)
            req_alloc = max(r_len, w_len)
            if read_cap > max_alloc:
                alloc_bytes = (
                    max_alloc if mutant == "M52_EXEC_CONSUMER_PREREAD_NONZERO_ALLOC" else 0
                )
                audit_ok = (alloc_bytes <= max_alloc) and (alloc_bytes == 0)
                cols.append(f"RES|BUDGET_CAP|0|{1 if audit_ok else 0}")
                continue
            r_addrs = flat_ranges(readable)
            w_addrs = flat_ranges(writable)
            req_slice = [init_consumer_byte(x) for x in r_addrs][:r_len]
            target_write = min(w_len, write_cap)
            resp_bytes = canonical_consumer_transform(req_slice, target_write)
            total_alloc = max(read_cap, req_alloc)
            over_post = (
                (False if mutant == "M53_EXEC_CONSUMER_DROP_ALLOC_CAP" else (total_alloc > max_alloc))
                or (len(resp_bytes) > write_cap)
                or (len(resp_bytes) >= U32_MOD)
            )
            if over_post:
                alloc_bytes = min(total_alloc, max_alloc)
                audit_ok = (alloc_bytes <= max_alloc) and (alloc_bytes == min(total_alloc, max_alloc))
                cols.append(f"RES|BUDGET_CAP|0|{1 if audit_ok else 0}")
                continue
            m1: Dict[int, int] = {}
            if mutant != "M51_EXEC_CONSUMER_DROP_WRITE_MEM":
                for addr_x, val_b in zip(w_addrs, resp_bytes):
                    m1[addr_x] = val_b
            used_len = len(resp_bytes)
            written_addrs = set(w_addrs[:used_len])
            written_slice = [m1.get(x, init_consumer_byte(x)) for x in w_addrs][
                : (used_len % U32_MOD)
            ]
            len_check = consumer_used_len_check_ref(
                writable, len(written_slice), used_len, mutant=mutant
            )
            tail_intact = all(
                (x in written_addrs) or (m1.get(x, init_consumer_byte(x)) == init_consumer_byte(x))
                for x in w_addrs[used_len:]
            ) and all(
                (x in written_addrs) or (m1.get(x, init_consumer_byte(x)) == init_consumer_byte(x))
                for x in r_addrs
            )
            audit_ok = (
                len_check
                and (used_len == target_write)
                and (total_alloc == max(read_cap, req_alloc))
                and (total_alloc <= max_alloc)
                and tail_intact
            )
            r_hash = fnv1a64_bytes(req_slice)
            w_hash = fnv1a64_bytes(written_slice)
            cols.append(
                f"RES|OK|{len(req_slice)}|{used_len}|{r_hash}|{w_hash}|{1 if audit_ok else 0}"
            )
        return f"{cols[0]}\t{cols[1]}"

    if kind == "CONSUMER_WORKER_TRACE":
        mode = parts[1].strip()
        sz = int(parts[2])
        flag = int(parts[3]) == 1
        init_av = int(parts[4])
        init_us = int(parts[5])
        arg6 = int(parts[6])
        raw_steps = parts[7].strip()
        steps_list = (
            []
            if (not raw_steps or raw_steps in ("-", "NONE"))
            else [s.strip() for s in raw_steps.split(";")]
        )

        if mode == "split":
            av = init_av % U16_MOD
            nx_av = init_us % U16_MOD
            us_idx = init_us % U16_MOD
            # (seq_pos, bid, sl)
            in_flight_s: List[Tuple[int, int, int]] = []
            ready_in_order_s: List[Tuple[int, int, int]] = []
            popped_cnt = 0
            comm_cnt = 0
            broken = False
            notes: List[str] = []

            for st_s in steps_list:
                sp = st_s.split(":")
                op_w = sp[0]
                if op_w == "PENDING":
                    delta = mod16_sub(av, nx_av)
                    if broken or (delta > sz and mutant != "M22_IGNORE_AVAIL_IDX_JUMP"):
                        broken = True
                        notes.append("PEND_FAULT")
                    else:
                        pend = split_has_pending_avail_ref(av, nx_av, mutant=mutant)
                        notes.append(f"PEND_{1 if pend else 0}")
                elif op_w == "POP":
                    bid, sl = int(sp[1]), int(sp[2])
                    delta = mod16_sub(av, nx_av)
                    act_sl_s = sum(x[2] for x in in_flight_s) + sum(x[2] for x in ready_in_order_s)
                    dup_bid = any(b == bid for _, b, _ in in_flight_s) or any(
                        b == bid for _, b, _ in ready_in_order_s
                    )
                    if broken and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                        notes.append("POP_BROKEN")
                    elif (
                        sl == 0
                        or sl > sz
                        or (delta > sz and mutant != "M22_IGNORE_AVAIL_IDX_JUMP")
                        or (act_sl_s + sl > sz)
                        or dup_bid
                    ):
                        broken = True
                        notes.append("POP_FAULT")
                    elif not split_has_pending_avail_ref(av, nx_av, mutant=mutant):
                        notes.append("POP_EMPTY")
                    else:
                        seq_pos = nx_av
                        nx_av = (nx_av + 1) % U16_MOD
                        in_flight_s.append((seq_pos, bid, sl))
                        popped_cnt += 1
                        notes.append(f"POP_{bid}@{seq_pos}")
                elif op_w == "COMPLETE":
                    bid, u_len = int(sp[1]), int(sp[2])
                    if broken and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                        notes.append("COMP_BROKEN")
                    elif u_len >= U32_MOD:
                        broken = True
                        notes.append("COMP_FAULT")
                    else:
                        match_idx = next(
                            (idx for idx, (_, b, _) in enumerate(in_flight_s) if b == bid),
                            None,
                        )
                        if match_idx is None:
                            if mutant == "M28_ALLOW_UNKNOWN_COMPLETION_ID":
                                us_idx = (us_idx + 1) % U16_MOD
                                comm_cnt += 1
                                notes.append(f"COMP_{us_idx}")
                            else:
                                broken = True
                                notes.append("COMP_UNKNOWN")
                        else:
                            seq_pos, b_id, sl_s = in_flight_s.pop(match_idx)
                            if (not flag) or mutant == "M34_IGNORE_QUEUE_IN_ORDER":
                                us_idx = (us_idx + 1) % U16_MOD
                                comm_cnt += 1
                                notes.append(f"COMP_{us_idx}")
                            else:
                                ready_in_order_s.append((seq_pos, b_id, sl_s))
                                for _ in range(sz + 1):
                                    r_idx = next(
                                        (
                                            idx
                                            for idx, (s_p, _, _) in enumerate(ready_in_order_s)
                                            if s_p == us_idx
                                        ),
                                        None,
                                    )
                                    if r_idx is None:
                                        break
                                    ready_in_order_s.pop(r_idx)
                                    us_idx = (us_idx + 1) % U16_MOD
                                    comm_cnt += 1
                                notes.append(f"COMP_{us_idx}")
                elif op_w == "BATCH":
                    items = [x.strip() for x in sp[1].split(",")]
                    for it in items:
                        if broken and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                            continue
                        delta = mod16_sub(av, nx_av)
                        if delta > sz and mutant != "M22_IGNORE_AVAIL_IDX_JUMP":
                            broken = True
                        elif not split_has_pending_avail_ref(av, nx_av, mutant=mutant):
                            continue
                        elif it in ("OK", "REJ_RET"):
                            nx_av = (nx_av + 1) % U16_MOD
                            us_idx = (us_idx + 1) % U16_MOD
                            popped_cnt += 1
                            comm_cnt += 1
                        elif it == "REJ_FAULT":
                            nx_av = (nx_av + 1) % U16_MOD
                            popped_cnt += 1
                            broken = True
                    notes.append(f"BATCH_{us_idx}_{1 if broken else 0}")
                elif op_w == "SAVE_LOAD":
                    notes.append("MIGRATED")
                else:
                    raise ValueError(f"Unknown split worker trace step: {st_s}")

            notes_str = ",".join(notes) if notes else "NONE"
            return (
                f"RES|{av}|{nx_av}|{us_idx}|{len(in_flight_s)}|"
                f"{popped_cnt}|{comm_cnt}|{1 if broken else 0}|{notes_str}"
            )

        if mode == "packed":
            av_i, av_w = init_av, arg6
            us_i, us_w = init_us, arg6
            # (bid, (hd_i, hd_w), sl)
            in_flight_p: List[Tuple[int, Tuple[int, int], int]] = []
            ready_in_order_p: List[Tuple[int, Tuple[int, int], int]] = []
            popped_sl = 0
            unpopped_sl = 0
            comm_sl = 0
            broken = False
            notes = []

            for st_s in steps_list:
                sp = st_s.split(":")
                op_w = sp[0]
                if op_w == "POP":
                    bid, sl = int(sp[1]), int(sp[2])
                    act_sl = sum(x[2] for x in in_flight_p) + sum(x[2] for x in ready_in_order_p)
                    dup_bid = any(b == bid for b, _, _ in in_flight_p) or any(
                        b == bid for b, _, _ in ready_in_order_p
                    )
                    if broken and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                        notes.append("POP_BROKEN")
                    elif sl == 0 or sl > sz or (act_sl + sl > sz) or dup_bid:
                        broken = True
                        notes.append("POP_FAULT")
                    else:
                        hd = (av_i, av_w)
                        if mutant == "M36_PACKED_CURSOR_ADVANCE_DROP_WRAP":
                            nx_i, nx_w = (av_i + sl) % sz, av_w
                        else:
                            nx_i, nx_w = packed_advance(av_i, av_w, sl, sz)
                        av_i, av_w = nx_i, nx_w
                        in_flight_p.append((bid, hd, sl))
                        popped_sl += sl
                        notes.append(f"POP_{bid}@{hd[0]}.{hd[1]}->{nx_i}.{nx_w}")
                elif op_w == "UNPOP":
                    if broken and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                        notes.append("UNPOP_BROKEN")
                    elif ready_in_order_p:
                        broken = True
                        notes.append("UNPOP_FAULT")
                    elif not in_flight_p:
                        notes.append("UNPOP_EMPTY")
                    else:
                        bid, hd, sl = in_flight_p.pop()
                        av_i, av_w = hd
                        unpopped_sl += sl
                        notes.append(f"UNPOP_{bid}@{hd[0]}.{hd[1]}")
                elif op_w == "COMPLETE":
                    bid, u_len = int(sp[1]), int(sp[2])
                    if broken and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                        notes.append("COMP_BROKEN")
                    elif u_len >= U32_MOD:
                        broken = True
                        notes.append("COMP_FAULT")
                    else:
                        match_idx = next(
                            (idx for idx, (b, _, _) in enumerate(in_flight_p) if b == bid),
                            None,
                        )
                        if match_idx is None:
                            if mutant == "M28_ALLOW_UNKNOWN_COMPLETION_ID":
                                us_i, us_w = packed_advance(us_i, us_w, 1, sz)
                                comm_sl += 1
                                notes.append(f"COMP_{us_i}.{us_w}")
                            else:
                                broken = True
                                notes.append("COMP_UNKNOWN")
                        else:
                            b_id, hd, sl = in_flight_p.pop(match_idx)
                            if (not flag) or mutant == "M34_IGNORE_QUEUE_IN_ORDER":
                                if mutant in ("M30_PACKED_NO_WRAP_FLIP", "M36_PACKED_CURSOR_ADVANCE_DROP_WRAP"):
                                    us_i, us_w = (us_i + sl) % sz, us_w
                                else:
                                    us_i, us_w = packed_advance(us_i, us_w, sl, sz)
                                comm_sl += sl
                                notes.append(f"COMP_{us_i}.{us_w}")
                            else:
                                ready_in_order_p.append((b_id, hd, sl))
                                for _ in range(sz + 1):
                                    r_idx = next(
                                        (
                                            idx
                                            for idx, (_, r_hd, _) in enumerate(ready_in_order_p)
                                            if r_hd == (us_i, us_w)
                                        ),
                                        None,
                                    )
                                    if r_idx is None:
                                        break
                                    _, _, r_sl = ready_in_order_p.pop(r_idx)
                                    us_i, us_w = packed_advance(us_i, us_w, r_sl, sz)
                                    comm_sl += r_sl
                                notes.append(f"COMP_{us_i}.{us_w}")
                elif op_w == "SAVE_LOAD":
                    notes.append("MIGRATED")
                elif op_w == "NOTIFY_DATA":
                    raw16 = int(sp[1])
                    off = raw16 & 0x7FFF
                    w_bit = (raw16 >> 15) & 1
                    reach_ok = (off < sz) and (
                        packed_ring_distance(sz, us_i, us_w, off, w_bit) <= sz
                    )
                    if broken and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                        notes.append("NOTIFY_BROKEN")
                    elif off >= sz:
                        broken = True
                        notes.append("NOTIFY_OOB_REJECT")
                    elif (not reach_ok) and mutant != "M42_PACKED_KICK_ALLOW_UNREACHABLE_WRAP":
                        broken = True
                        notes.append("NOTIFY_WRAP_REJECT")
                    else:
                        notes.append(f"NOTIFY_OK@{off}.{w_bit}")
                else:
                    raise ValueError(f"Unknown packed worker trace step: {st_s}")

            notes_str = ",".join(notes) if notes else "NONE"
            return (
                f"RES|{av_i}:{av_w}|{us_i}:{us_w}|{len(in_flight_p)}|"
                f"{popped_sl}|{unpopped_sl}|{comm_sl}|{1 if broken else 0}|{notes_str}"
            )

        if mode == "split_exec":
            av_idx = init_av % U16_MOD
            nx_avail = init_us % U16_MOD
            nx_used = init_us % U16_MOD
            last_checked = init_us % U16_MOD
            comp_since = 0
            avail_flags = 0
            used_event = init_us % U16_MOD
            desc_tbl = [(0, 0, 0, 0) for _ in range(sz)]
            avail_ring = [0 for _ in range(sz)]
            needs_reset = False
            last_alloc = 0
            mem_ov: Dict[int, int] = {}
            ram256 = [(0, 0x10000000)]
            notes = []

            for st_s in steps_list:
                sp = st_s.split(":")
                op_w = sp[0]
                if op_w == "PUB":
                    slot, r_ln, w_ln = int(sp[1]), int(sp[2]), int(sp[3])
                    r_addr = 0x100000 + 0x2000 * slot
                    w_addr = 0x900000 + 0x2000 * slot
                    av_slot = av_idx % sz
                    if r_ln == 0:
                        desc_tbl[slot] = (w_addr, w_ln, F_WRITE, 0)
                    else:
                        slot2 = (slot + 1) % sz
                        desc_tbl[slot] = (r_addr, r_ln, F_NEXT, slot2)
                        desc_tbl[slot2] = (w_addr, w_ln, F_WRITE, 0)
                    avail_ring[av_slot] = slot
                    av_idx = (av_idx + 1) % U16_MOD
                    notes.append(f"PUB_{slot}")
                elif op_w == "PUB_OOB_HEAD":
                    bad_hd = int(sp[1])
                    avail_ring[av_idx % sz] = bad_hd % U16_MOD
                    av_idx = (av_idx + 1) % U16_MOD
                    notes.append(f"PUB_OOB_{bad_hd}")
                elif op_w == "JUMP_AVAIL":
                    av_idx = int(sp[1]) % U16_MOD
                    notes.append(f"AV_{av_idx}")
                elif op_w == "SET_EVENT":
                    avail_flags = int(sp[1]) % U16_MOD
                    used_event = int(sp[2]) % U16_MOD
                    notes.append("EV")
                elif op_w == "STEP":
                    r_req, w_resp, max_alloc = int(sp[1]), int(sp[2]), int(sp[3])
                    if needs_reset and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                        last_alloc = 0
                        notes.append("HALTED_0")
                        continue
                    if not split_has_pending_avail_ref(av_idx, nx_avail, mutant=mutant):
                        last_alloc = 0
                        notes.append("IDLE_0")
                        continue
                    delta = mod16_sub(av_idx, nx_avail)
                    if delta > sz and mutant != "M22_IGNORE_AVAIL_IDX_JUMP":
                        needs_reset = True
                        last_alloc = 0
                        notes.append("FAULT_0")
                        continue
                    if delta == 0:
                        last_alloc = 0
                        notes.append("IDLE_0")
                        continue
                    hd = avail_ring[nx_avail % sz]
                    if hd >= sz:
                        if mutant == "M24_ALLOW_OOB_AVAIL_HEAD":
                            hd = hd % sz
                        else:
                            needs_reset = True
                            last_alloc = 0
                            notes.append("FAULT_0")
                            continue
                    err, rd, wr = walk_split_direct_chain_ref(
                        sz=sz,
                        head=hd,
                        desc_arr=desc_tbl,
                        ram=ram256,
                        zero_len_raw_violation=True,
                        mutant=mutant,
                    )
                    if err is not None:
                        needs_reset = True
                        last_alloc = 0
                        notes.append("FAULT_0")
                        continue
                    nx_avail = (nx_avail + 1) % U16_MOD
                    read_cap = sum(ln for _, ln in rd)
                    write_cap = sum(ln for _, ln in wr)
                    req_alloc = max(r_req, w_resp)
                    if read_cap > max_alloc:
                        rej = True
                        used_len = 0
                        alloc_b = (
                            max_alloc if mutant == "M52_EXEC_CONSUMER_PREREAD_NONZERO_ALLOC" else 0
                        )
                    else:
                        tot_alloc = max(read_cap, req_alloc)
                        target_w = min(w_resp, write_cap)
                        if (
                            False
                            if mutant == "M53_EXEC_CONSUMER_DROP_ALLOC_CAP"
                            else (tot_alloc > max_alloc)
                        ) or (target_w > write_cap):
                            rej = True
                            used_len = 0
                            alloc_b = min(tot_alloc, max_alloc)
                        else:
                            rej = False
                            req_sl = [
                                mem_ov.get(x, init_consumer_byte(x)) for x in flat_ranges(rd)
                            ][:r_req]
                            used_len = target_w
                            resp_bs = canonical_consumer_transform(req_sl, used_len)
                            alloc_b = tot_alloc
                            if mutant != "M51_EXEC_CONSUMER_DROP_WRITE_MEM":
                                for addr_x, val_b in zip(flat_ranges(wr), resp_bs):
                                    mem_ov[addr_x] = val_b
                    nx_used = (nx_used + 1) % U16_MOD
                    comp_since += 1
                    af_ok = (
                        ((avail_flags & ~1) == 0)
                        if flag
                        else (avail_flags in (0, 1))
                    )
                    if not af_ok and mutant != "M43_SPLIT_ALLOW_BAD_AVAIL_FLAGS":
                        needs_reset = True
                        last_alloc = alloc_b
                        notes.append(f"FAULT_{alloc_b}")
                        continue
                    if flag:
                        sent = (comp_since >= U16_MOD) or virtq_need_event(
                            used_event, nx_used, last_checked, mutant=mutant
                        )
                    else:
                        sent = (
                            ((avail_flags & 1) != 0)
                            if mutant == "M04_INVERT_NO_INTERRUPT_FLAG"
                            else ((avail_flags & 1) == 0)
                        )
                    last_checked = nx_used
                    comp_since = 0
                    last_alloc = alloc_b
                    w_addr = 0x900000 + 0x2000 * hd
                    w_bs = [
                        mem_ov.get(x, init_consumer_byte(x))
                        for x in range(w_addr, w_addr + used_len)
                    ]
                    notes.append(
                        f"COMP_{hd}_{used_len}_{1 if rej else 0}_{1 if sent else 0}_{alloc_b}_{fnv1a64_bytes(w_bs)}"
                    )
                else:
                    raise ValueError(f"Unknown split_exec step: {st_s}")

            notes_str = ",".join(notes) if notes else "NONE"
            return (
                f"RES|{av_idx}|{nx_avail}|{nx_used}|0|"
                f"{last_alloc}|{1 if needs_reset else 0}|{notes_str}"
            )

        if mode == "packed_exec":
            av_i, av_w = init_av, arg6
            us_i, us_w = init_us, arg6
            sig_i, sig_w = init_us, arg6
            ev_mode = 0
            ev_i, ev_w = init_us, arg6
            comp_since = 0
            desc_ring = [(0, 0, 0, 0) for _ in range(sz)]
            needs_reset = False
            last_alloc = 0
            mem_ov = {}
            ram256 = [(0, 0x10000000)]
            notes = []

            for st_s in steps_list:
                sp = st_s.split(":")
                op_w = sp[0]
                if op_w == "PUB":
                    bid, w_ln, w_bit, slot = int(sp[1]), int(sp[2]), int(sp[3]), int(sp[4])
                    fl = F_WRITE | (F_AVAIL if w_bit == 1 else F_USED)
                    desc_ring[slot] = (0x900000 + 0x2000 * bid, w_ln, bid, fl)
                    notes.append(f"PUB_{bid}@{slot}")
                elif op_w == "PUB_RO":
                    bid, r_ln, w_bit, slot = int(sp[1]), int(sp[2]), int(sp[3]), int(sp[4])
                    fl = F_AVAIL if w_bit == 1 else F_USED
                    desc_ring[slot] = (0x100000 + 0x2000 * bid, r_ln, bid, fl)
                    notes.append(f"PUB_RO_{bid}@{slot}")
                elif op_w == "PUB_OOB":
                    bid, w_bit, slot = int(sp[1]), int(sp[2]), int(sp[3])
                    fl = F_WRITE | (F_AVAIL if w_bit == 1 else F_USED)
                    desc_ring[slot] = (0x20000000, 64, bid, fl)
                    notes.append(f"PUB_OOB_{bid}@{slot}")
                elif op_w == "SET_EVENT":
                    ev_mode, ev_i, ev_w = int(sp[1]), int(sp[2]), int(sp[3])
                    notes.append("EV")
                elif op_w == "STEP":
                    r_req, w_resp, max_alloc = int(sp[1]), int(sp[2]), int(sp[3])
                    if needs_reset and mutant != "M21_BYPASS_NEEDS_RESET_HALT":
                        last_alloc = 0
                        notes.append("HALTED_0")
                        continue
                    dir_map = {idx: desc_ring[idx] for idx in range(sz)}
                    st_tag, bid, rd, wr, _tot, nx_i, nx_w = walk_packed_chain_ref(
                        sz=sz,
                        ind_feat=False,
                        av_idx=av_i,
                        av_wrap=av_w,
                        dir_map=dir_map,
                        ind_map={},
                        ram=ram256,
                        zero_len_raw_violation=True,
                        mutant=mutant,
                    )
                    if st_tag == "NONE":
                        last_alloc = 0
                        notes.append("IDLE_0")
                        continue
                    if st_tag != "OK":
                        needs_reset = True
                        last_alloc = 0
                        notes.append("FAULT_0")
                        continue
                    slot_cnt = packed_ring_distance(sz, av_i, av_w, nx_i, nx_w)
                    av_i, av_w = nx_i, nx_w
                    read_cap = sum(ln for _, ln in rd)
                    write_cap = sum(ln for _, ln in wr)
                    req_alloc = max(r_req, w_resp)
                    if read_cap > max_alloc:
                        rej = True
                        used_len = 0
                        alloc_b = (
                            max_alloc if mutant == "M52_EXEC_CONSUMER_PREREAD_NONZERO_ALLOC" else 0
                        )
                    else:
                        tot_alloc = max(read_cap, req_alloc)
                        target_w = min(w_resp, write_cap)
                        if (
                            False
                            if mutant == "M53_EXEC_CONSUMER_DROP_ALLOC_CAP"
                            else (tot_alloc > max_alloc)
                        ) or (target_w > write_cap):
                            rej = True
                            used_len = 0
                            alloc_b = min(tot_alloc, max_alloc)
                        else:
                            rej = False
                            req_sl = [
                                mem_ov.get(x, init_consumer_byte(x)) for x in flat_ranges(rd)
                            ][:r_req]
                            used_len = target_w
                            resp_bs = canonical_consumer_transform(req_sl, used_len)
                            alloc_b = tot_alloc
                            if mutant != "M51_EXEC_CONSUMER_DROP_WRITE_MEM":
                                for addr_x, val_b in zip(flat_ranges(wr), resp_bs):
                                    mem_ov[addr_x] = val_b
                    used_fl = (F_WRITE if used_len > 0 else 0) | (
                        (F_AVAIL | F_USED) if us_w == 1 else 0
                    )
                    desc_ring[us_i] = (0, used_len, bid, used_fl)
                    if mutant in ("M30_PACKED_NO_WRAP_FLIP", "M36_PACKED_CURSOR_ADVANCE_DROP_WRAP"):
                        us_i, us_w = (us_i + slot_cnt) % sz, us_w
                    else:
                        us_i, us_w = packed_advance(us_i, us_w, slot_cnt, sz)
                    comp_since += slot_cnt
                    mode_ok = (ev_mode in (0, 1)) or (ev_mode == 2 and flag and ev_i < sz)
                    if not mode_ok:
                        needs_reset = True
                        last_alloc = alloc_b
                        notes.append(f"FAULT_{alloc_b}")
                        continue
                    if ev_mode == 1:
                        sent = mutant == "M05_PACKED_DISABLE_NOTIFIES"
                    elif ev_mode == 0:
                        sent = True
                    elif ev_mode == 2:
                        sent = (comp_since >= 2 * sz) or packed_should_send_notify_dist(
                            2, sz, ev_i, ev_w, sig_i, sig_w, us_i, us_w
                        )
                    else:
                        sent = False
                    sig_i, sig_w = us_i, us_w
                    comp_since = 0
                    last_alloc = alloc_b
                    w_addr = 0x900000 + 0x2000 * bid
                    w_bs = [
                        mem_ov.get(x, init_consumer_byte(x))
                        for x in range(w_addr, w_addr + used_len)
                    ]
                    notes.append(
                        f"COMP_{bid}_{used_len}_{1 if rej else 0}_{1 if sent else 0}_{alloc_b}_{fnv1a64_bytes(w_bs)}"
                    )
                else:
                    raise ValueError(f"Unknown packed_exec step: {st_s}")

            notes_str = ",".join(notes) if notes else "NONE"
            return (
                f"RES|{av_i}:{av_w}|{us_i}:{us_w}|0|"
                f"{last_alloc}|{1 if needs_reset else 0}|{notes_str}"
            )

        raise ValueError(f"Unknown CONSUMER_WORKER_TRACE mode: {mode}")

    raise ValueError(f"Unsupported command: {cmd}")


ALL_MUTANTS = [
    "M00_NOTIFY_ON_ZERO_USED",
    "M01_DROP_SPLIT_MULTILAP_GUARD",
    "M02_SPLIT_MULTILAP_OFF_BY_ONE",
    "M03_SPLIT_EVENT_LE_INSTEAD_OF_LT",
    "M04_INVERT_NO_INTERRUPT_FLAG",
    "M05_PACKED_DISABLE_NOTIFIES",
    "M06_PACKED_NO_EI_SUPPRESSES_DESC",
    "M07_DROP_PACKED_MULTILAP_GUARD",
    "M08_PACKED_MULTILAP_SINGLE_SIZE",
    "M09_SPLIT_INDEX_LE_SIZE",
    "M10_ALLOW_UNNEGOTIATED_INDIRECT",
    "M11_ALLOW_INDIRECT_WITH_NEXT",
    "M12_ALLOW_UNALIGNED_INDIRECT_LEN",
    "M13_IGNORE_INDIRECT_TABLE_RAM_BOUNDS",
    "M14_ALLOW_NESTED_INDIRECT",
    "M15_IGNORE_INDIRECT_IN_ORDER",
    "M16_ALLOW_READ_AFTER_WRITE",
    "M17_ALLOW_2_32_BYTE_OVERFLOW",
    "M18_ALLOW_PACKED_INDIRECT_WITH_NEXT",
    "M19_ALLOW_PACKED_INDIRECT_EXTRA_FLAGS",
    "M20_PACKED_MIDCHAIN_UNAVAIL_AS_NONE",
    "M21_BYPASS_NEEDS_RESET_HALT",
    "M22_IGNORE_AVAIL_IDX_JUMP",
    "M23_AVAIL_JUMP_GE_INSTEAD_OF_GT",
    "M24_ALLOW_OOB_AVAIL_HEAD",
    "M25_BYPASS_AMB07_RING_DISJOINT",
    "M26_IGNORE_WRITTEN_OVERFLOW",
    "M27_ALLOW_NONZERO_USED_FLAGS_UNDER_EI",
    "M28_ALLOW_UNKNOWN_COMPLETION_ID",
    "M30_PACKED_NO_WRAP_FLIP",
    "M31_IGNORE_AMB01_ZERO_LEN_RAW",
    "M32_BYPASS_BUFFER_SELF_ALIAS",
    "M33_BYPASS_INDIRECT_RING_DISJOINT",
    "M34_IGNORE_QUEUE_IN_ORDER",
    "M35_IGNORE_MAX_CHAIN_DESCS",
    "M36_PACKED_CURSOR_ADVANCE_DROP_WRAP",
    "M37_VIRTQ_NEED_EVENT_LE",
    "M39_SPLIT_LAYOUT_ALLOW_OVERLAP",
    "M40_PACKED_LAYOUT_ALLOW_OVERLAP",
    "M42_PACKED_KICK_ALLOW_UNREACHABLE_WRAP",
    "M43_SPLIT_ALLOW_BAD_AVAIL_FLAGS",
    "M44_SPLIT_ALLOW_BAD_USED_FLAGS_NO_EI",
    "M45_CONSUMER_ALLOW_READ_OOB",
    "M46_CONSUMER_ALLOW_WRITE_RO",
    "M47_CONSUMER_ALLOW_DISCARD_RO",
    "M48_CONSUMER_USED_LEN_ALLOW_MISMATCH",
    "M49_CONSUMER_USED_LEN_DROP_CAP",
    "M50_CONSUMER_USED_LEN_DROP_U32",
    "M51_EXEC_CONSUMER_DROP_WRITE_MEM",
    "M52_EXEC_CONSUMER_PREREAD_NONZERO_ALLOC",
    "M53_EXEC_CONSUMER_DROP_ALLOC_CAP",
    "M54_SPLIT_PENDING_NONWRAPPING_LT",
]


def build_scenarios() -> List[Tuple[str, str]]:
    """Build >= 310 scenarios covering all 18 Oracle commands and rich QueuePolicy variants."""
    scenarios: List[Tuple[str, str]] = []

    # 1. Split multi-step queue traces
    for qsz in (4, 8, 16, 64, 256):
        scenarios.append((
            f"split_ooo_valid_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis|{qsz}|P:2:0:65536:128:2;P:2:1:131072:256:2;C:1:64;C:0:32;N:0:1",
        ))
        scenarios.append((
            f"split_exact_qsz_advance_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis|{qsz}|P:{qsz}:0:65536:64:2;C:0:16;N:0:0",
        ))
        scenarios.append((
            f"split_avail_jump_halt_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis|{qsz}|P:{qsz + 1}:0:65536:64:2;P:1:1:131072:64:2",
        ))
        scenarios.append((
            f"split_avail_jump_reset_recover_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis|{qsz}|P:{qsz + 1}:0:65536:64:2;R;P:1:0:65536:64:2;C:0:32;N:0:0",
        ))
        scenarios.append((
            f"split_avail_jump_allowed_policy_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis,allow_avail_bounds|{qsz}|K:{qsz + 2};P:1:0:65536:64:2;C:0:16",
        ))
        scenarios.append((
            f"split_amb07_desc_alias_strict_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis|{qsz}|P:1:0:4096:64:2;P:1:1:65536:64:2",
        ))
        scenarios.append((
            f"split_amb07_desc_alias_allowed_policy_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis,allow_ring_alias|{qsz}|P:1:0:4096:64:2;C:0:16",
        ))
        scenarios.append((
            f"split_oob_head_rejected_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis|{qsz}|P:1:{qsz}:65536:64:2;P:1:0:131072:64:2",
        ))
        scenarios.append((
            f"split_written_overflow_rejected_q{qsz}",
            f"SPLIT_QUEUE_TRACE|oasis|{qsz}|P:1:0:65536:64:2;C:0:65",
        ))

    scenarios.extend([
        ("split_spurious_kick_noop", "SPLIT_QUEUE_TRACE|oasis|16|K:0;P:1:0:65536:64:0;C:0:0;N:0:0"),
        ("split_event_idx_used_flags_zero_ok", "SPLIT_QUEUE_TRACE|oasis|16|E:0:4;P:1:0:65536:64:2;C:0:8"),
        ("split_event_idx_used_flags_nonzero_strict_fault", "SPLIT_QUEUE_TRACE|oasis|16|E:1:4;P:1:0:65536:64:2"),
        ("split_readonly_nonzero_written_fault", "SPLIT_QUEUE_TRACE|oasis|16|P:1:0:65536:64:0;C:0:1"),
        ("split_complete_unknown_head_fault", "SPLIT_QUEUE_TRACE|oasis|16|P:1:0:65536:64:2;C:3:8"),
        ("split_amb07_avail_ring_alias_fault", "SPLIT_QUEUE_TRACE|oasis|16|P:1:0:12288:32:2"),
        ("split_amb07_used_ring_alias_fault", "SPLIT_QUEUE_TRACE|oasis|16|P:1:0:16384:32:0"),
        ("split_dup_head_strict_fault", "SPLIT_QUEUE_TRACE|oasis|16|P:2:0:65536:64:2;P:2:0:131072:64:2"),
        ("split_oob_head_masked_to_zero_fault", "SPLIT_QUEUE_TRACE|oasis|8|PM:1:8:0,65536,64,2,0:NONE"),
        # Multi-descriptor PM + indirect + AMB-07 self/cross-req aliasing + indirect ring aliasing + IN_ORDER + maxChainDescriptors + AMB-01 + NO_INTERRUPT
        ("split_pm_multidesc_indirect_ok", "SPLIT_QUEUE_TRACE|oasis,ind|16|PM:1:0:0,65536,64,1,1+1,327680,32,4,0:0,131072,64,1,1+1,196608,128,2,0;C:0:96;N:0:0"),
        ("split_pm_self_alias_wr_wr_fault", "SPLIT_QUEUE_TRACE|oasis|16|PM:1:0:0,65536,64,3,1+1,65568,64,2,0:NONE"),
        ("split_pm_self_alias_rd_wr_fault", "SPLIT_QUEUE_TRACE|oasis|16|PM:1:0:0,65536,64,1,1+1,65568,64,2,0:NONE"),
        ("split_pm_cross_req_self_alias_fault", "SPLIT_QUEUE_TRACE|oasis|8|P:1:0:65536:64:2;P:2:1:65536:64:0"),
        ("split_pm_self_alias_allowed_policy", "SPLIT_QUEUE_TRACE|oasis,allow_self_alias|16|PM:1:0:0,65536,64,1,1+1,65568,64,2,0:NONE;C:0:32"),
        ("split_pm_ind_table_aliases_desc_ring_fault", "SPLIT_QUEUE_TRACE|oasis,ind|16|PM:1:0:0,4096,32,4,0:0,65536,64,1,1+1,131072,64,2,0"),
        ("split_pm_ind_table_aliases_writable_fault", "SPLIT_QUEUE_TRACE|oasis,ind|16|PM:1:0:0,327680,32,4,0:0,131072,64,1,1+1,327680,64,2,0"),
        ("split_pm_in_order_direct_next_violation", "SPLIT_QUEUE_TRACE|oasis,in_order|8|PM:1:0:0,65536,64,1,2+2,131072,64,2,0:NONE"),
        ("split_pm_in_order_ooo_completion_fault", "SPLIT_QUEUE_TRACE|oasis,in_order|8|P:2:0:65536:64:2;P:2:1:131072:64:2;C:1:16"),
        ("split_pm_in_order_sequential_ok", "SPLIT_QUEUE_TRACE|oasis,in_order|8|PM:2:0:0,65536,64,1,1+1,131072,64,2,0:NONE;P:2:2:196608:64:2;C:0:32;C:2:16"),
        ("split_pm_max_descs_exceeded_fault", "SPLIT_QUEUE_TRACE|oasis,max_descs=2|8|PM:1:0:0,65536,32,1,1+1,131072,32,1,2+2,196608,32,2,0:NONE"),
        ("split_pm_amb01_zero_len_raw_strict_fault", "SPLIT_QUEUE_TRACE|oasis|8|PM:1:0:0,65536,64,3,1+1,131072,0,0,0:NONE"),
        ("split_pm_amb01_zero_len_raw_amb01_perm_ok", "SPLIT_QUEUE_TRACE|oasis,amb01_perm|8|PM:1:0:0,65536,64,3,1+1,131072,0,0,0:NONE;C:0:16"),
        ("split_no_ei_no_interrupt_suppressed", "SPLIT_QUEUE_TRACE|oasis,no_ei|8|P:1:0:65536:64:2;C:0:16;N:1:0"),
        ("split_no_ei_interrupt_enabled", "SPLIT_QUEUE_TRACE|oasis,no_ei|8|P:1:0:65536:64:2;C:0:16;N:0:0"),
    ])

    # 2. Packed multi-step queue traces
    for qsz in (2, 4, 8, 16, 64):
        scenarios.append((
            f"packed_wrap_step_q{qsz}",
            "PACKED_QUEUE_TRACE|oasis|2|P:0:65536:64:10:130;P:1:131072:64:11:130;C:10:32;C:11:32;P:0:65536:64:12:32770;C:12:16;N:2:0:0"
            if qsz == 2
            else f"PACKED_QUEUE_TRACE|oasis|{qsz}|P:0:65536:64:10:130;P:1:131072:64:11:130;C:11:32;C:10:16;N:0:0:1",
        ))
        scenarios.append((
            f"packed_unavail_head_no_fault_q{qsz}",
            f"PACKED_QUEUE_TRACE|oasis|{qsz}|P:0:65536:64:10:32768;P:0:65536:64:10:130;C:10:16",
        ))
        scenarios.append((
            f"packed_unknown_buffer_id_fault_q{qsz}",
            f"PACKED_QUEUE_TRACE|oasis|{qsz}|P:0:65536:64:77:130;C:99:16;P:1:131072:64:78:130",
        ))
        scenarios.append((
            f"packed_amb07_desc_alias_strict_q{qsz}",
            f"PACKED_QUEUE_TRACE|oasis|{qsz}|P:0:4096:64:1:130;P:0:65536:64:2:130",
        ))
        scenarios.append((
            f"packed_amb07_desc_alias_allowed_policy_q{qsz}",
            f"PACKED_QUEUE_TRACE|oasis,allow_ring_alias|{qsz}|P:0:4096:64:1:130;C:1:16",
        ))
        scenarios.append((
            f"packed_oracle_fault_halt_q{qsz}",
            f"PACKED_QUEUE_TRACE|oasis|{qsz}|P:1:65536:64:1:130;P:0:65536:64:2:130",
        ))
        scenarios.append((
            f"packed_oracle_fault_reset_recover_q{qsz}",
            f"PACKED_QUEUE_TRACE|oasis|{qsz}|P:1:65536:64:1:130;R;P:0:65536:64:1:130;C:1:8",
        ))
        scenarios.append((
            f"packed_written_overflow_fault_q{qsz}",
            f"PACKED_QUEUE_TRACE|oasis|{qsz}|P:0:65536:64:1:130;C:1:100",
        ))

    scenarios.extend([
        ("packed_kick_oob_strict_fault", "PACKED_QUEUE_TRACE|oasis|4|K:4:1;P:0:65536:64:1:130"),
        ("packed_pm_multidesc_chain_ok", "PACKED_QUEUE_TRACE|oasis|8|PM:0,65536,64,0,129+1,131072,128,55,130:NONE;C:55:100;N:0:0:1"),
        ("packed_pm_indirect_ok", "PACKED_QUEUE_TRACE|oasis,ind|8|PM:0,327680,32,77,132:0,65536,64,0,0+1,131072,128,0,2;C:77:64;N:2:0:1"),
        ("packed_pm_self_alias_fault", "PACKED_QUEUE_TRACE|oasis|8|PM:0,65536,64,0,131+1,65568,64,9,130:NONE"),
        ("packed_pm_cross_req_self_alias_fault", "PACKED_QUEUE_TRACE|oasis|8|P:0:65536:64:1:130;P:1:65536:64:2:128"),
        ("packed_pm_ind_table_ring_alias_fault", "PACKED_QUEUE_TRACE|oasis,ind|8|PM:0,4096,32,77,132:0,65536,64,0,0+1,131072,64,0,2"),
        ("packed_pm_in_order_ooo_completion_fault", "PACKED_QUEUE_TRACE|oasis,in_order|8|P:0:65536:64:10:130;P:1:131072:64:11:130;C:11:16"),
        ("packed_pm_max_descs_exceeded_fault", "PACKED_QUEUE_TRACE|oasis,ind,max_descs=1|8|PM:0,327680,32,77,132:0,65536,64,0,0+1,131072,64,0,2"),
        ("packed_no_ei_desc_mode_notifies", "PACKED_QUEUE_TRACE|oasis,no_ei,allow_drv_event_check|8|P:0:65536:64:10:130;C:10:16;N:2:7:0"),
        ("packed_no_ei_desc_mode_strict_fault", "PACKED_QUEUE_TRACE|oasis,no_ei|8|P:0:65536:64:10:130;C:10:16;N:2:7:0"),
    ])

    # 3. Split & Packed 1-level VIRTIO_F_INDIRECT_DESC chain walks
    for qsz in (8, 16, 64, 256):
        scenarios.append((
            f"split_ind_valid_q{qsz}",
            f"SPLIT_INDIRECT_CHAIN_WALK|{qsz}|1|0|0|0,65536,64,1,1;1,327680,32,6,0|0,131072,256,1,1;1,196608,128,2,0",
        ))
        scenarios.append((
            f"split_ind_inorder_valid_q{qsz}",
            f"SPLIT_INDIRECT_CHAIN_WALK|{qsz}|1|1|0|0,327680,48,4,0|0,131072,64,1,1;1,196608,64,1,2;2,262144,64,2,0",
        ))
        scenarios.append((
            f"split_ind_inorder_violation_q{qsz}",
            f"SPLIT_INDIRECT_CHAIN_WALK|{qsz}|1|1|0|0,327680,48,4,0|0,131072,64,1,2;1,196608,64,1,2;2,262144,64,2,0",
        ))
        scenarios.append((
            f"split_ind_unnegotiated_q{qsz}",
            f"SPLIT_INDIRECT_CHAIN_WALK|{qsz}|0|0|0|0,327680,32,4,0|0,131072,64,0,0",
        ))
        scenarios.append((
            f"split_ind_with_next_q{qsz}",
            f"SPLIT_INDIRECT_CHAIN_WALK|{qsz}|1|0|0|0,327680,32,5,1|0,131072,64,0,0",
        ))
        scenarios.append((
            f"split_ind_bad_len_q{qsz}",
            f"SPLIT_INDIRECT_CHAIN_WALK|{qsz}|1|0|0|0,327680,24,4,0|0,131072,64,0,0",
        ))
        scenarios.append((
            f"split_ind_nested_q{qsz}",
            f"SPLIT_INDIRECT_CHAIN_WALK|{qsz}|1|0|0|0,327680,16,4,0|0,131072,64,4,0",
        ))
        scenarios.append((
            f"packed_ind_valid_q{qsz}",
            f"PACKED_INDIRECT_CHAIN_WALK|{qsz}|1|0|1|0,327680,32,42,132|0,131072,128,0,0;1,196608,64,0,2",
        ))
        scenarios.append((
            f"packed_ind_bad_entry_flags_q{qsz}",
            f"PACKED_INDIRECT_CHAIN_WALK|{qsz}|1|0|1|0,327680,32,42,132|0,131072,128,0,1;1,196608,64,0,2",
        ))
        scenarios.append((
            f"packed_dir_midchain_unavail_q{qsz}",
            f"PACKED_INDIRECT_CHAIN_WALK|{qsz}|1|0|1|0,65536,64,0,129;1,131072,64,99,32770|NONE",
        ))

    big_seg = 268369920
    ind_17_entries = ";".join(
        f"{i},65536,{big_seg},{1 if i < 16 else 2},{i + 1 if i < 16 else 0}" for i in range(17)
    )
    packed_ind_17_entries = ";".join(
        f"{i},65536,{big_seg},0,{0 if i < 16 else 2}" for i in range(17)
    )
    scenarios.extend([
        ("split_dir_index_eq_size_oob", "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|8|8,65536,64,0,0|NONE"),
        ("split_ind_table_outside_ram", "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,268435456,32,4,0|0,131072,64,0,0"),
        ("split_ind_read_after_write", "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,327680,32,4,0|0,131072,64,3,1;1,196608,64,0,0"),
        ("split_ind_amb01_zero_len_raw_strict", "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,327680,32,4,0|0,131072,64,3,1;1,196608,0,0,0|amb01_strict"),
        ("split_ind_amb01_zero_len_raw_amb01_perm", "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,327680,32,4,0|0,131072,64,3,1;1,196608,0,0,0|amb01_perm"),
        ("split_ind_total_len_over_2_32", f"SPLIT_INDIRECT_CHAIN_WALK|32|1|0|0|0,327680,272,4,0|{ind_17_entries}"),
        ("split_ind_full_table_eq_size", "SPLIT_INDIRECT_CHAIN_WALK|4|1|0|0|0,327680,64,4,0|0,131072,16,1,1;1,135168,16,1,2;2,139264,16,1,3;3,143360,16,2,0"),
        ("packed_ind_with_next_in_direct", "PACKED_INDIRECT_CHAIN_WALK|8|1|0|1|0,327680,32,42,133;1,131072,64,42,130|0,131072,64,0,0;1,196608,64,0,2"),
        ("packed_dir_read_after_write", "PACKED_INDIRECT_CHAIN_WALK|8|1|0|1|0,65536,64,0,131;1,131072,64,42,128|NONE"),
        ("packed_ind_over_2_32_oasis_accepted", f"PACKED_INDIRECT_CHAIN_WALK|32|1|0|1|0,327680,272,42,132|{packed_ind_17_entries}|strict"),
    ])

    # 4. Stateful multi-lap notification suppression & trace commands
    for lnu in (0, 100, 32768, 65530):
        scenarios.append((
            f"split_notify_zero_used_lnu{lnu}",
            f"SPLIT_STATEFUL_NOTIFY|1|0|{lnu}|{lnu}|{lnu}|0",
        ))
        scenarios.append((
            f"split_notify_exact_2_16_wrap_lnu{lnu}",
            f"SPLIT_STATEFUL_NOTIFY|1|0|{(lnu + 500) % U16_MOD}|{lnu}|{lnu}|65536",
        ))
        scenarios.append((
            f"split_notify_sublap_hit_lnu{lnu}",
            f"SPLIT_STATEFUL_NOTIFY|1|0|{(lnu + 3) % U16_MOD}|{(lnu + 6) % U16_MOD}|{lnu}|6",
        ))
        scenarios.append((
            f"split_notify_sublap_exact_boundary_miss_lnu{lnu}",
            f"SPLIT_STATEFUL_NOTIFY|1|0|{(lnu - 1) % U16_MOD}|{(lnu + 6) % U16_MOD}|{lnu}|6",
        ))
        scenarios.append((
            f"split_notify_no_ei_enabled_lnu{lnu}",
            f"SPLIT_STATEFUL_NOTIFY|0|0|0|{(lnu + 1) % U16_MOD}|{lnu}|1",
        ))
        scenarios.append((
            f"split_notify_no_ei_suppressed_lnu{lnu}",
            f"SPLIT_STATEFUL_NOTIFY|0|1|0|{(lnu + 1) % U16_MOD}|{lnu}|1",
        ))

    for qsz in (4, 16, 64, 256, 300):
        scenarios.append((
            f"packed_notify_multilap_2x_q{qsz}",
            f"PACKED_STATEFUL_NOTIFY|1|2|{qsz}|{qsz - 1}|0|0|1|0|1|{2 * qsz}",
        ))
        scenarios.append((
            f"packed_notify_single_lap_miss_q{qsz}",
            f"PACKED_STATEFUL_NOTIFY|1|2|{qsz}|{qsz - 1}|0|0|1|0|0|{qsz}",
        ))
        scenarios.append((
            f"packed_notify_disable_mode_q{qsz}",
            f"PACKED_STATEFUL_NOTIFY|1|1|{qsz}|0|1|0|1|0|1|{2 * qsz}",
        ))
        scenarios.append((
            f"packed_notify_no_ei_fallback_q{qsz}",
            f"PACKED_STATEFUL_NOTIFY|0|2|{qsz}|{qsz - 1}|0|0|1|1|1|1",
        ))

    # 5. Stateless & layout primitives, 2-way packed walk, and stateful trace
    scenarios.extend([
        ("virtq_need_event_hit_wrap", "VIRTQ_NEED_EVENT|65533|3|65530"),
        ("virtq_need_event_exact_boundary_miss", "VIRTQ_NEED_EVENT|65535|6|0"),
        ("packed_cursor_advance_no_wrap", "PACKED_CURSOR_ADVANCE|0|1|5|256"),
        ("packed_cursor_advance_single_wrap_flip", "PACKED_CURSOR_ADVANCE|250|1|10|256"),
        ("packed_cursor_advance_non_pow2_wrap_flip", "PACKED_CURSOR_ADVANCE|295|0|10|300"),
        ("packed_notify_obligation_disable", "PACKED_NOTIFY_OBLIGATION|1|1|256|10|1|0|1|20|1"),
        ("packed_notify_obligation_enable", "PACKED_NOTIFY_OBLIGATION|1|0|256|10|1|0|1|20|1"),
        ("packed_notify_obligation_desc_hit_wrap", "PACKED_NOTIFY_OBLIGATION|1|2|256|254|1|250|1|4|0"),
        ("packed_notify_obligation_desc_miss", "PACKED_NOTIFY_OBLIGATION|1|2|256|25|1|5|1|15|1"),
        ("packed_notify_obligation_reserved_may", "PACKED_NOTIFY_OBLIGATION|1|3|256|0|1|0|1|5|1"),
        ("packed_notify_obligation_no_ei_desc_may", "PACKED_NOTIFY_OBLIGATION|0|2|256|254|1|250|1|4|0"),
        ("split_layout_wf_valid", "SPLIT_LAYOUT_WF|256|4096|12288|16384|0,268435456"),
        ("split_layout_wf_non_pow2_invalid", "SPLIT_LAYOUT_WF|300|4096|12288|16384|0,268435456"),
        ("packed_layout_wf_non_pow2_valid", "PACKED_LAYOUT_WF|300|4096|12288|12304|0,268435456"),
        ("packed_layout_wf_unaligned_invalid", "PACKED_LAYOUT_WF|300|4098|12288|12304|0,268435456"),
        ("decode_split_desc_le_csv", "DECODE_SPLIT_DESC_LE|0,16,0,0,0,0,0,0,64,0,0,0,2,0,1,0"),
        ("decode_packed_desc_le_hex", "DECODE_PACKED_DESC_LE|0010000000000000400000002a008200"),
        (
            "packed_chain_walk_indirect_2way",
            "PACKED_CHAIN_WALK|4|1|0|1|0,65536;1048576,65536|28672,32,77,132;0,0,0,0;0,0,0,0;0,0,0,0|1048576,16,0,0;1048592,32,0,2",
        ),
        (
            "packed_chain_walk_amb01_2way_dichotomy",
            "PACKED_CHAIN_WALK|4|0|0|1|0,65536;1048576,65536|1048576,64,0,131;1048640,0,88,128;0,0,0,0;0,0,0,0|-",
        ),
        (
            "packed_stateful_trace_multilap_and_reserved",
            "PACKED_STATEFUL_TRACE|8|3,2,2,1;16,2,5,1;2,3,4,0",
        ),
        # 6. Clause-level conjunct coverage: Split/Packed layout conjuncts, OASIS unknown direct flags preserved,
        #    indirect pointer F_WRITE ignored, packed indirect size limit, zero-used notify, u32 used len
        ("split_dir_unknown_flag_strict_accepted", "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,65536,64,8,0|NONE|strict"),
        ("packed_dir_unknown_flag_strict_accepted", "PACKED_INDIRECT_CHAIN_WALK|8|1|0|1|0,65536,64,42,136|NONE|strict"),
        (
            "packed_chain_walk_unknown_flag_2way",
            "PACKED_CHAIN_WALK|4|0|0|1|0,65536;1048576,65536|1048576,64,42,136;0,0,0,0;0,0,0,0;0,0,0,0|-",
        ),
        ("split_layout_wf_desc_avail_overlap", "SPLIT_LAYOUT_WF|256|4096|4096|16384|0,268435456"),
        ("split_layout_wf_desc_used_overlap", "SPLIT_LAYOUT_WF|256|4096|12288|4096|0,268435456"),
        ("split_layout_wf_avail_used_overlap", "SPLIT_LAYOUT_WF|256|4096|12288|12288|0,268435456"),
        ("packed_layout_wf_desc_drv_overlap", "PACKED_LAYOUT_WF|300|4096|4096|12304|0,268435456"),
        ("packed_layout_wf_desc_dev_overlap", "PACKED_LAYOUT_WF|300|4096|12288|4096|0,268435456"),
        ("packed_layout_wf_drv_dev_overlap", "PACKED_LAYOUT_WF|300|4096|12288|12288|0,268435456"),
        ("packed_kick_unreachable_wrap_strict_fault", "PACKED_QUEUE_TRACE|oasis|4|K:1:0;P:0:65536:64:1:130"),
        ("packed_kick_reachable_wrap_strict_ok", "PACKED_QUEUE_TRACE|oasis|4|K:1:1;P:0:65536:64:1:130;C:1:16"),
        ("packed_kick_unreachable_wrap_allowed_policy_ok", "PACKED_QUEUE_TRACE|oasis,allow_kick_wrap|4|K:1:0;P:0:65536:64:1:130;C:1:16"),
        ("split_no_ei_used_flags_invalid_strict_fault", "SPLIT_QUEUE_TRACE|oasis,no_ei|16|E:2:0;P:1:0:65536:64:2"),
        ("split_no_ei_used_flags_one_strict_ok", "SPLIT_QUEUE_TRACE|oasis,no_ei|16|E:1:0;P:1:0:65536:64:2;C:0:8"),
        ("split_no_ei_avail_flags_invalid_strict_fault", "SPLIT_QUEUE_TRACE|oasis,no_ei|16|P:1:0:65536:64:2;C:0:8;N:2:0"),
        ("split_ei_avail_flags_bit0_ignored_strict_ok", "SPLIT_QUEUE_TRACE|oasis,ei|16|P:1:0:65536:64:2;C:0:8;N:1:0"),
        ("split_ei_avail_flags_unknown_bit_strict_fault", "SPLIT_QUEUE_TRACE|oasis,ei|16|P:1:0:65536:64:2;C:0:8;N:2:0"),
        ("split_ei_avail_flags_bad_bit_allowed_policy_ok", "SPLIT_QUEUE_TRACE|oasis,ei,allow_drv_event_check|16|P:1:0:65536:64:2;C:0:8;N:2:0"),
        ("split_ind_ptr_write_flag_ignored_readable_entry", "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,327680,16,6,0|0,131072,64,0,0|strict"),
        ("packed_ind_table_exceeds_queue_size", "PACKED_INDIRECT_CHAIN_WALK|2|1|0|1|0,327680,48,42,132|0,131072,16,0,0;1,135168,16,0,0;2,139264,16,0,2|strict"),
        ("packed_notify_zero_used_q16", "PACKED_STATEFUL_NOTIFY|1|0|16|0|1|0|1|0|1|0"),
        (
            "split_trace_complete_u32_overflow_rejected",
            "SPLIT_QUEUE_TRACE|oasis,ei,allow_self_alias|32|PM:1:0:"
            + "+".join(f"{j},65536,268369920,3,{j + 1}" for j in range(16))
            + "+16,65536,1048576,2,0:NONE;C:0:4294967296",
        ),
        (
            "packed_trace_complete_u32_overflow_rejected",
            "PACKED_QUEUE_TRACE|oasis,ei,allow_self_alias|32|PM:"
            + "+".join(f"{j},65536,268369920,1,131" for j in range(16))
            + "+16,65536,1048576,1,130:NONE;C:1:4294967296",
        ),
        ("split_layout_wf_size_zero", "SPLIT_LAYOUT_WF|0|4096|12288|16384|0,268435456"),
        ("split_layout_wf_size_gt_max", "SPLIT_LAYOUT_WF|65536|4096|2097152|4194304|0,268435456"),
        ("packed_kick_oob_allow_kick_wrap_fault", "PACKED_QUEUE_TRACE|oasis,allow_kick_wrap|4|K:4:1"),
        ("split_layout_wf_desc_unaligned", "SPLIT_LAYOUT_WF|256|4104|12288|16384|0,268435456"),
        ("split_layout_wf_avail_unaligned", "SPLIT_LAYOUT_WF|256|4096|12289|16384|0,268435456"),
        ("split_layout_wf_used_unaligned", "SPLIT_LAYOUT_WF|256|4096|12288|16386|0,268435456"),
        ("split_layout_wf_desc_oob", "SPLIT_LAYOUT_WF|256|268435456|12288|16384|0,268435456"),
        ("split_layout_wf_avail_oob", "SPLIT_LAYOUT_WF|256|4096|268435456|16384|0,268435456"),
        ("split_layout_wf_used_oob", "SPLIT_LAYOUT_WF|256|4096|12288|268435456|0,268435456"),
        ("packed_layout_wf_size_zero", "PACKED_LAYOUT_WF|0|4096|12288|12304|0,268435456"),
        ("packed_layout_wf_size_gt_max", "PACKED_LAYOUT_WF|32769|4096|1048576|1048592|0,268435456"),
        ("packed_layout_wf_avail_unaligned", "PACKED_LAYOUT_WF|300|4096|12290|12304|0,268435456"),
        ("packed_layout_wf_used_unaligned", "PACKED_LAYOUT_WF|300|4096|12288|12306|0,268435456"),
        ("packed_layout_wf_desc_oob", "PACKED_LAYOUT_WF|300|268435456|12288|12304|0,268435456"),
        ("packed_layout_wf_avail_oob", "PACKED_LAYOUT_WF|300|4096|268435456|12304|0,268435456"),
        ("packed_layout_wf_used_oob", "PACKED_LAYOUT_WF|300|4096|12288|268435456|0,268435456"),
        ("split_dir_buf_outside_ram", "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,268435456,64,0,0|NONE|strict"),
        ("packed_dir_buf_outside_ram", "PACKED_INDIRECT_CHAIN_WALK|8|1|0|1|0,268435456,64,42,128|NONE|strict"),
        ("packed_dir_avail_and_used_bits_both_one", "PACKED_INDIRECT_CHAIN_WALK|8|1|0|1|0,65536,64,42,32896|NONE|strict"),
        ("packed_notify_exact_boundary_miss_q16", "PACKED_STATEFUL_NOTIFY|1|2|16|4|1|0|1|4|1|4"),
        ("decode_packed_desc_le_high_u16_bytes", "DECODE_PACKED_DESC_LE|00100000000000004000000001028080"),
        (
            "packed_trace_slot_ownership_collision_rejected",
            "PACKED_QUEUE_TRACE|oasis,ei|3|P:0:65536:64:1:128;P:1:131072:64:2:128;C:2:0;"
            "PM:2,196608,64,0,129+0,262144,64,0,32769+1,327680,64,3,32770:NONE",
        ),
        # 7. Phase 1b Device-Queue Consumer Contracts:
        #    CONSUMER_ACCESS_AUDIT (decision + |exec), SPLIT_CONSUMER_STEP, CONSUMER_WORKER_TRACE (4 modes)
        (
            "consumer_audit_valid_rw_discard",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|8|8|R:65536,8;W:131072,8;D:131080,8",
        ),
        (
            "consumer_audit_exec_valid_rw_discard",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|8|8|R:65536,8;W:131072,8;D:131080,8|exec",
        ),
        (
            "consumer_audit_exec_read_after_discard",
            "CONSUMER_ACCESS_AUDIT|65536,8|131072,16|4|4|R:65536,8;D:131072,16;W:131072,4|exec",
        ),
        (
            "consumer_audit_read_past_declared_len",
            "CONSUMER_ACCESS_AUDIT|65536,8|131072,16|0|0|R:65536,16",
        ),
        (
            "consumer_audit_read_from_writeonly",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|0|0|R:131072,4",
        ),
        (
            "consumer_audit_write_into_readonly",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|0|0|W:65536,4",
        ),
        (
            "consumer_audit_write_past_declared_len",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,8|0|0|W:131072,16",
        ),
        (
            "consumer_audit_write_payload_len_short",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|0|0|W:131072,8,4",
        ),
        (
            "consumer_audit_write_payload_len_long",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|0|0|W:131072,4,9",
        ),
        (
            "consumer_audit_discard_readonly",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|0|0|D:65536,4",
        ),
        (
            "consumer_audit_discard_past_declared_len",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,8|0|0|D:131072,16",
        ),
        (
            "consumer_audit_used_len_underreport",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|8|0|W:131072,8",
        ),
        (
            "consumer_audit_used_len_overreport",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,16|1|16|W:131072,1",
        ),
        (
            "consumer_audit_used_len_exceeds_writable_cap",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,8|9|9|NONE",
        ),
        (
            "consumer_audit_used_len_u32_overflow",
            "CONSUMER_ACCESS_AUDIT|65536,16|131072,4294967312|4294967296|4294967296|NONE",
        ),
        (
            "split_consumer_step_framing_contig",
            "SPLIT_CONSUMER_STEP|8|0|12|10|256|0|0,65536;65536,65536;131072,65536|"
            "65536,16,1,1;131072,16,2,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0",
        ),
        (
            "split_consumer_step_framing_fragmented",
            "SPLIT_CONSUMER_STEP|8|0|12|10|256|4|0,65536;65536,65536;131072,65536|"
            "65536,6,1,1;65542,10,1,2;131072,4,3,3;131076,12,2,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0",
        ),
        (
            "split_consumer_step_preread_budget_cap",
            "SPLIT_CONSUMER_STEP|8|0|16|8|32|0|0,65536;65536,65536;131072,65536|"
            "65536,128,1,1;131072,32,2,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0",
        ),
        (
            "split_consumer_step_posthandle_budget_cap",
            "SPLIT_CONSUMER_STEP|8|0|64|16|32|0|0,65536;65536,65536;131072,65536|"
            "65536,16,1,1;131072,32,2,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0",
        ),
        (
            "split_consumer_step_amb01_dichotomy",
            "SPLIT_CONSUMER_STEP|8|0|0|8|256|0|0,65536;65536,65536;131072,65536|"
            "131072,16,3,1;65536,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0",
        ),
        (
            "split_consumer_step_write_then_read_err",
            "SPLIT_CONSUMER_STEP|8|0|8|8|256|0|0,65536;65536,65536;131072,65536|"
            "131072,16,3,1;65536,8,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0",
        ),
        (
            "split_consumer_step_bad_queue_wf",
            "SPLIT_CONSUMER_STEP|6|0|8|8|256|0|0,65536;65536,65536;131072,65536|"
            "65536,8,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0",
        ),
        (
            "worker_trace_split_wraparound_pending_and_pop",
            "CONSUMER_WORKER_TRACE|split|8|0|1|65535|0|PENDING;POP:0:1;POP:1:1;COMPLETE:1:8;COMPLETE:0:8;SAVE_LOAD",
        ),
        (
            "worker_trace_split_in_order_hold_and_flush",
            "CONSUMER_WORKER_TRACE|split|8|1|2|0|0|POP:0:1;POP:1:1;COMPLETE:1:16;COMPLETE:0:16",
        ),
        (
            "worker_trace_split_avail_jump_pend_fault",
            "CONSUMER_WORKER_TRACE|split|4|0|10|0|0|PENDING;POP:0:1",
        ),
        (
            "worker_trace_split_dup_bid_pop_fault",
            "CONSUMER_WORKER_TRACE|split|4|0|3|0|0|POP:10:1;POP:10:1",
        ),
        (
            "worker_trace_split_unknown_complete_fault",
            "CONSUMER_WORKER_TRACE|split|4|0|2|0|0|POP:10:1;COMPLETE:99:4",
        ),
        (
            "worker_trace_split_batch_rej_ret_and_fault",
            "CONSUMER_WORKER_TRACE|split|8|0|4|0|0|BATCH:OK,REJ_RET,REJ_FAULT,OK",
        ),
        (
            "worker_trace_packed_wrap_unpop_and_complete",
            "CONSUMER_WORKER_TRACE|packed|4|0|3|3|1|POP:42:2;UNPOP;POP:42:2;COMPLETE:42:12;SAVE_LOAD",
        ),
        (
            "worker_trace_packed_in_order_hold_and_flush",
            "CONSUMER_WORKER_TRACE|packed|4|1|0|0|1|POP:10:1;POP:11:2;COMPLETE:11:8;COMPLETE:10:4",
        ),
        (
            "worker_trace_packed_unpop_with_buffered_inorder_fault",
            "CONSUMER_WORKER_TRACE|packed|4|1|0|0|1|POP:10:1;POP:11:1;COMPLETE:11:8;UNPOP",
        ),
        (
            "worker_trace_packed_capacity_overflow_fault",
            "CONSUMER_WORKER_TRACE|packed|4|0|0|0|1|POP:10:1;POP:12:4",
        ),
        (
            "worker_trace_packed_dup_bid_fault",
            "CONSUMER_WORKER_TRACE|packed|4|0|0|0|1|POP:10:1;POP:10:1",
        ),
        (
            "worker_trace_packed_notify_data_ok",
            "CONSUMER_WORKER_TRACE|packed|4|0|0|0|1|NOTIFY_DATA:32770",
        ),
        (
            "worker_trace_packed_notify_data_wrap_reject",
            "CONSUMER_WORKER_TRACE|packed|4|0|0|0|1|NOTIFY_DATA:1",
        ),
        (
            "worker_trace_packed_notify_data_oob_reject",
            "CONSUMER_WORKER_TRACE|packed|4|0|0|0|1|NOTIFY_DATA:5",
        ),
        (
            "worker_trace_split_exec_wraparound_and_budget_cap",
            "CONSUMER_WORKER_TRACE|split_exec|4|1|65535|65535|0|"
            "PUB:0:4:4;STEP:4:4:16;PUB:2:32:4;STEP:4:4:16;PUB:0:4:4;STEP:4:4:16;STEP:4:4:16",
        ),
        (
            "worker_trace_split_exec_posthandle_budget_cap",
            "CONSUMER_WORKER_TRACE|split_exec|4|1|0|0|0|PUB:0:16:16;STEP:64:8:32",
        ),
        (
            "worker_trace_split_exec_fault_and_halted_latch",
            "CONSUMER_WORKER_TRACE|split_exec|4|1|0|0|0|PUB_OOB_HEAD:99;STEP:4:4:64;STEP:4:4:64",
        ),
        (
            "worker_trace_split_exec_notify_fault_halted_when_empty",
            "CONSUMER_WORKER_TRACE|split_exec|4|1|0|0|0|SET_EVENT:2:0;PUB:0:4:4;STEP:4:4:64;STEP:4:4:64",
        ),
        (
            "worker_trace_packed_exec_wrap_flip_and_idle",
            "CONSUMER_WORKER_TRACE|packed_exec|4|1|3|3|1|"
            "PUB:10:8:1:3;STEP:0:6:32;PUB:11:8:0:0;STEP:0:4:32;STEP:0:4:32",
        ),
        (
            "worker_trace_packed_exec_fault_and_halted",
            "CONSUMER_WORKER_TRACE|packed_exec|4|1|0|0|1|PUB_OOB:7:1:0;STEP:0:4:32;STEP:0:4:32",
        ),
    ])

    return scenarios


class TestSpecScenariosAndMutationScore(unittest.TestCase):
    def test_multistep_scenarios_match_lean_oracle(self) -> None:
        scenarios = build_scenarios()
        self.assertGreaterEqual(
            len(scenarios),
            250,
            f"Expected >= 250 cross-validated scenarios across all 18 commands, got {len(scenarios)}",
        )
        self.assertTrue(
            ORACLE_BIN.is_file(),
            f"Missing compiled oracle binary at {ORACLE_BIN}; run `cd lean-virtio && lake build lean_virtio_oracle`",
        )

        # Ensure every CommandKind opcode in the 18-command Oracle schema is exercised,
        # and dynamically verify sync against Oracle/Virtqueue/Schema.lean.
        covered_opcodes = {cmd.split("|", 1)[0] for _, cmd in scenarios}
        expected_opcodes = {
            "VIRTQ_NEED_EVENT",
            "PACKED_CURSOR_ADVANCE",
            "PACKED_NOTIFY_OBLIGATION",
            "SPLIT_LAYOUT_WF",
            "PACKED_LAYOUT_WF",
            "DECODE_SPLIT_DESC_LE",
            "DECODE_PACKED_DESC_LE",
            "SPLIT_INDIRECT_CHAIN_WALK",
            "PACKED_INDIRECT_CHAIN_WALK",
            "SPLIT_STATEFUL_NOTIFY",
            "PACKED_STATEFUL_NOTIFY",
            "SPLIT_QUEUE_TRACE",
            "PACKED_QUEUE_TRACE",
            "PACKED_CHAIN_WALK",
            "PACKED_STATEFUL_TRACE",
            "CONSUMER_ACCESS_AUDIT",
            "SPLIT_CONSUMER_STEP",
            "CONSUMER_WORKER_TRACE",
        }
        schema_txt = SCHEMA_LEAN.read_text(encoding="utf-8")
        wire_tag_block = schema_txt.split("def wireTag", 1)[1].split("def fromWireTag?", 1)[0]
        schema_opcodes = set(re.findall(r'=>\s*"([A-Z0-9_]+)"', wire_tag_block))
        self.assertEqual(schema_opcodes, expected_opcodes)
        self.assertEqual(covered_opcodes, expected_opcodes)

        stdin_payload = "\n".join(cmd for _, cmd in scenarios) + "\n"
        proc = subprocess.run(
            [str(ORACLE_BIN)],
            input=stdin_payload,
            text=True,
            capture_output=True,
            check=True,
        )
        oracle_lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
        self.assertEqual(len(oracle_lines), len(scenarios))

        for (name, cmd), actual in zip(scenarios, oracle_lines):
            expected = evaluate_command(cmd, mutant=None)
            self.assertEqual(
                actual,
                expected,
                f"Scenario `{name}` (`{cmd}`) diverged: oracle={actual} vs ref={expected}",
            )

    def test_reference_evaluator_mutation_kill_score(self) -> None:
        scenarios = build_scenarios()
        self.assertGreaterEqual(len(ALL_MUTANTS), 35)
        baseline = [evaluate_command(cmd, mutant=None) for _, cmd in scenarios]

        killed = 0
        surviving: List[str] = []
        for mutant in ALL_MUTANTS:
            mutated = [evaluate_command(cmd, mutant=mutant) for _, cmd in scenarios]
            if mutated != baseline:
                killed += 1
            else:
                surviving.append(mutant)

        kill_score = killed / len(ALL_MUTANTS)
        self.assertGreaterEqual(
            kill_score,
            0.90,
            f"Reference-evaluator mutation score {kill_score:.1%} < 90% target; surviving mutants: {surviving}",
        )
        self.assertEqual(surviving, [], f"Expected 100% mutation kill rate, surviving: {surviving}")


if __name__ == "__main__":
    unittest.main()
