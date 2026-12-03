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

"""Independent clean-room OASIS VIRTIO 1.4 (§2.7 Split & §2.8 Packed) simulator
differential tests against `lean_virtio_oracle`.

Designed to prevent shared-blind-spot regressions between executable and declarative
specifications by validating `lean_virtio_oracle` against an independent state-machine
reference derived directly from the OASIS VIRTIO 1.4 prose:
  1. §2.7.5.3.1 0-indexed indirect table sequential `next = i + 1` under `VIRTIO_F_IN_ORDER`.
  2. §2.7.4.2 & §2.8.17 `ReadAfterWrite` symmetry on zero-length writable vs. readable descriptors.
  3. §2.7.7.2 device ignoring `VIRTQ_AVAIL_F_NO_INTERRUPT` (bit 0) when `VIRTIO_F_EVENT_IDX` is negotiated.
  4. §2.8.10.1 Packed `RING_EVENT_FLAGS_DESC` (`0x2`) and `Reserved` (`0x3`) mode validation.
  5. §2.8.12 & §2.8.15 Packed out-of-order completion slot reclamation at `usedCursor`
     and §2.8.16 driver notification wrap reachability relative to `usedCursor`.
"""

from __future__ import annotations

import random
import subprocess
import unittest
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

TESTS_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TESTS_DIR.parent
TRACE_DIR = LEAN_VIRTIO_DIR / "trace"
ORACLE_BIN = LEAN_VIRTIO_DIR / ".lake" / "build" / "bin" / "lean_virtio_oracle"

F_NEXT = 1
F_WRITE = 2
F_INDIRECT = 4


def run_oracle_batch(commands: List[str]) -> List[str]:
    proc = subprocess.run(
        [str(ORACLE_BIN)],
        input="\n".join(commands) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    return [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]


class IndependentPackedSim:
    """Clean-room OASIS §2.8 Packed Virtqueue device state simulator."""

    def __init__(self, size: int, event_idx: bool = True, in_order: bool = False) -> None:
        self.size = size
        self.event_idx = event_idx
        self.in_order = in_order
        self.avail_idx = 0
        self.avail_wrap = 1
        self.used_idx = 0
        self.used_wrap = 1
        self.sig_idx = 0
        self.sig_wrap = 1
        self.used_since = 0
        self.in_flight: List[Tuple[int, int, int, int]] = []  # (bid, head_slot, slot_count, w_cap)
        self.device_owned_slots: Set[int] = set()
        self.needs_reset = False
        self.last_tag = "NONE"

    def _advance(self, idx: int, wrap: int, steps: int) -> Tuple[int, int]:
        total = idx + steps
        flips = (total // self.size) % 2
        return total % self.size, (wrap ^ flips)

    def _ring_distance(self, f_idx: int, f_wrap: int, t_idx: int, t_wrap: int) -> int:
        if f_wrap == t_wrap:
            return (t_idx - f_idx) if t_idx >= f_idx else (2 * self.size + t_idx - f_idx)
        return self.size + t_idx - f_idx

    def step_kick(self, off: int, wrap: int) -> None:
        if self.needs_reset:
            self.last_tag = "HALTED"
            return
        if off >= self.size:
            self.needs_reset = True
            self.last_tag = "FAULT"
            return
        dist = self._ring_distance(self.used_idx, self.used_wrap, off, wrap)
        if dist > self.size:
            self.needs_reset = True
            self.last_tag = "FAULT"
            return
        self.last_tag = "SPURIOUS"

    def step_pop_single(self, slot: int, addr: int, length: int, bid: int, flags: int) -> None:
        if self.needs_reset:
            self.last_tag = "HALTED"
            return
        av_bit = (flags >> 7) & 1
        us_bit = (flags >> 15) & 1
        if slot != self.avail_idx or av_bit != self.avail_wrap or us_bit == self.avail_wrap:
            if slot == self.avail_idx and av_bit != self.avail_wrap and us_bit != self.avail_wrap:
                self.last_tag = "NO_AVAIL"
                return
            self.needs_reset = True
            self.last_tag = "FAULT"
            return
        if (
            len(self.in_flight) >= self.size
            or any(r[0] == bid for r in self.in_flight)
            or (self.avail_idx in self.device_owned_slots)
        ):
            self.needs_reset = True
            self.last_tag = "FAULT"
            return
        w_cap = length if (flags & F_WRITE) != 0 else 0
        self.in_flight.append((bid, self.avail_idx, 1, w_cap))
        self.device_owned_slots.add(self.avail_idx)
        self.avail_idx, self.avail_wrap = self._advance(self.avail_idx, self.avail_wrap, 1)
        self.last_tag = "POPPED"

    def step_complete(self, bid: int, written: int) -> None:
        if self.needs_reset:
            self.last_tag = "HALTED"
            return
        idx_match = next((i for i, r in enumerate(self.in_flight) if r[0] == bid), None)
        if idx_match is None:
            self.needs_reset = True
            self.last_tag = "FAULT"
            return
        if self.in_order and idx_match != 0:
            self.needs_reset = True
            self.last_tag = "FAULT"
            return
        _, _head_slot, slot_cnt, w_cap = self.in_flight[idx_match]
        if written > w_cap or written >= (1 << 32):
            self.needs_reset = True
            self.last_tag = "FAULT"
            return
        self.in_flight.pop(idx_match)
        # §2.8.12 & §2.8.15: used descriptor is written at usedCursor, returning slot_cnt slots
        # starting at usedCursor to driver ownership.
        for j in range(slot_cnt):
            self.device_owned_slots.discard((self.used_idx + j) % self.size)
        self.used_idx, self.used_wrap = self._advance(self.used_idx, self.used_wrap, slot_cnt)
        self.used_since += slot_cnt
        self.last_tag = "COMPLETED"

    def step_notify(self, mode: int, e_idx: int, e_wrap: int) -> None:
        if self.needs_reset:
            self.last_tag = "HALTED"
            return
        mode_ok = (mode in (0, 1)) or (mode == 2 and self.event_idx and e_idx < self.size)
        if not mode_ok:
            self.needs_reset = True
            self.last_tag = "FAULT"
            return
        if self.used_since == 0:
            fire = False
        elif mode == 1:
            fire = False
        elif mode == 0:
            fire = True
        else:
            adv = self._ring_distance(self.sig_idx, self.sig_wrap, self.used_idx, self.used_wrap)
            to_ev = self._ring_distance(self.sig_idx, self.sig_wrap, e_idx, e_wrap)
            fire = (self.used_since >= 2 * self.size) or (adv > 0 and to_ev < adv)
        self.sig_idx, self.sig_wrap = self.used_idx, self.used_wrap
        self.used_since = 0
        self.last_tag = "NOTIFY_1" if fire else "NOTIFY_0"

    def format_res(self) -> str:
        return (
            f"RES|{self.avail_idx}|{self.avail_wrap}|{self.used_idx}|{self.used_wrap}|"
            f"{self.used_since}|{len(self.in_flight)}|{1 if self.needs_reset else 0}|{self.last_tag}"
        )


class TestIndependentOasisSimulator(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not ORACLE_BIN.is_file():
            raise unittest.SkipTest(f"Oracle binary not found at {ORACLE_BIN}")

    def test_split_indirect_in_order_zero_indexed_table(self) -> None:
        """§2.7.5.3.1: indirect table entries are 0-indexed regardless of outer ring head index."""
        cmds = [
            # Outer head at index 5 (non-zero!) pointing to a 3-entry indirect table [0->1->2]
            "SPLIT_INDIRECT_CHAIN_WALK|8|1|1|5|5,327680,48,4,0|0,131072,64,1,1;1,196608,64,1,2;2,262144,64,2,0|amb01_strict",
            # Indirect entry 0 jumping to 2 instead of 1 must be rejected under VIRTIO_F_IN_ORDER
            "SPLIT_INDIRECT_CHAIN_WALK|8|1|1|5|5,327680,48,4,0|0,131072,64,1,2;1,196608,64,1,2;2,262144,64,2,0|amb01_strict",
        ]
        outs = run_oracle_batch(cmds)
        self.assertEqual(outs[0], "RES|OK|2|1|192|3")
        self.assertEqual(outs[1], "RES|ERR|INDIRECT_IN_ORDER")

    def test_read_after_write_zero_len_writable_and_readable_symmetry(self) -> None:
        """§2.7.4.2 & §2.8.17: zero-length writable followed by non-zero readable is rejected in AMB-01 strict mode."""
        cmds = [
            # Split: Write(len=0) -> Read(len=64) under amb01_strict vs amb01_perm
            "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,65536,0,3,1;1,131072,64,0,0|NONE|amb01_strict",
            "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,65536,0,3,1;1,131072,64,0,0|NONE|amb01_perm",
            # Split: Write(len=64) -> Read(len=0) under amb01_strict vs amb01_perm
            "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,65536,64,3,1;1,131072,0,0,0|NONE|amb01_strict",
            "SPLIT_INDIRECT_CHAIN_WALK|8|1|0|0|0,65536,64,3,1;1,131072,0,0,0|NONE|amb01_perm",
            # Packed: Write(len=0) -> Read(len=64) under amb01_strict vs amb01_perm
            "PACKED_INDIRECT_CHAIN_WALK|8|1|0|1|0,65536,0,1,131;1,131072,64,1,128|NONE|amb01_strict",
            "PACKED_INDIRECT_CHAIN_WALK|8|1|0|1|0,65536,0,1,131;1,131072,64,1,128|NONE|amb01_perm",
        ]
        outs = run_oracle_batch(cmds)
        self.assertEqual(outs[0], "RES|ERR|WRITE_ORDER")
        self.assertEqual(outs[1], "RES|OK|1|0|64|2")
        self.assertEqual(outs[2], "RES|ERR|WRITE_ORDER")
        self.assertEqual(outs[3], "RES|OK|0|1|64|2")
        self.assertEqual(outs[4], "RES|ERR|WRITE_ORDER")
        self.assertEqual(outs[5], "RES|OK|1|1|0|64|2|1")

    def test_split_device_ignores_avail_flags_bit0_when_event_idx_negotiated(self) -> None:
        """§2.7.7.2: when VIRTIO_F_EVENT_IDX is negotiated, device ignores bit 0 of avail.flags."""
        cmds = [
            # Bit 0 set (avail.flags = 1) with EVENT_IDX negotiated -> device ignores bit 0 and notifies via used_event
            "SPLIT_QUEUE_TRACE|oasis,ei|16|P:1:0:65536:64:2;C:0:8;N:1:0",
            # Reserved bit set (avail.flags = 2) with EVENT_IDX negotiated -> rejected as fault
            "SPLIT_QUEUE_TRACE|oasis,ei|16|P:1:0:65536:64:2;C:0:8;N:2:0",
        ]
        outs = run_oracle_batch(cmds)
        self.assertEqual(outs[0], "RES|1|1|1|0|0|0|NOTIFY_1")
        self.assertEqual(outs[1], "RES|1|1|0|1|0|1|FAULT")

    def test_packed_out_of_order_slot_reclamation_and_random_traces_match_independent_sim(self) -> None:
        """§2.8.12, §2.8.15, §2.8.16: differential fuzzing of 200 multi-step Packed traces against IndependentPackedSim."""
        rng = random.Random(0x20261112)
        cmds: List[str] = []
        expected: List[str] = []

        for _ in range(200):
            sz = rng.choice([2, 3, 4, 8, 16])
            ei = rng.choice([True, False])
            in_ord = rng.choice([True, False])
            sim = IndependentPackedSim(size=sz, event_idx=ei, in_order=in_ord)
            pol_tokens = ["oasis", "ei" if ei else "no_ei"]
            if in_ord:
                pol_tokens.append("in_order")
            acts: List[str] = []
            next_bid = 1

            for _step in range(rng.randint(4, 14)):
                op_choice = rng.choice(["P", "P", "C", "K", "N"])
                if op_choice == "P":
                    slot = sim.avail_idx
                    addr = 0x10000 + 0x1000 * next_bid
                    length = 64
                    bid = next_bid
                    next_bid += 1
                    fl = (128 if sim.avail_wrap == 1 else 32768) | F_WRITE
                    sim.step_pop_single(slot, addr, length, bid, fl)
                    acts.append(f"P:{slot}:{addr}:{length}:{bid}:{fl}")
                elif op_choice == "C":
                    if sim.in_flight and rng.random() < 0.85:
                        pick = sim.in_flight[0][0] if in_ord else rng.choice(sim.in_flight)[0]
                        bw = rng.choice([0, 16, 64])
                    else:
                        pick = 999
                        bw = 16
                    sim.step_complete(pick, bw)
                    acts.append(f"C:{pick}:{bw}")
                elif op_choice == "K":
                    if rng.random() < 0.8:
                        off, wrap = sim.avail_idx, sim.avail_wrap
                    else:
                        off = rng.randint(0, sz)
                        wrap = rng.choice([0, 1])
                    sim.step_kick(off, wrap)
                    acts.append(f"K:{off}:{wrap}")
                else:
                    mode = rng.choice([0, 1, 2, 3])
                    e_idx = rng.randint(0, sz - 1)
                    e_wrap = rng.choice([0, 1])
                    sim.step_notify(mode, e_idx, e_wrap)
                    acts.append(f"N:{mode}:{e_idx}:{e_wrap}")

            cmds.append(f"PACKED_QUEUE_TRACE|{','.join(pol_tokens)}|{sz}|{';'.join(acts)}")
            expected.append(sim.format_res())

        actual = run_oracle_batch(cmds)
        self.assertEqual(len(actual), len(expected))
        for i, (cmd, act_ln, exp_ln) in enumerate(zip(cmds, actual, expected)):
            self.assertEqual(
                act_ln,
                exp_ln,
                f"Divergence on trace #{i} `{cmd}`:\n  oracle={act_ln}\n  ind_sim={exp_ln}",
            )

    @staticmethod
    def _cleanroom_fnv1a64(data: List[int]) -> int:
        acc = 0xCBF29CE484222325
        for b in data:
            acc ^= b & 0xFF
            acc = (acc * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
        return acc

    @staticmethod
    def _cleanroom_init_byte(gpa: int) -> int:
        return ((gpa * 131) + 0x5A) & 0xFF

    def test_cleanroom_consumer_access_and_exec_transcript_sim(self) -> None:
        """§2.7.5.1, §2.7.8.2, §2.8.15: clean-room byte-level consumer audit + |exec transcript simulator."""
        rng = random.Random(0x20261119)
        cmds: List[str] = []
        expected: List[str] = []

        for case_idx in range(120):
            r_segs = [(0x10000, rng.choice([8, 16])), (0x12000, rng.choice([0, 8, 12]))]
            w_segs = [(0x20000, rng.choice([8, 16])), (0x22000, rng.choice([4, 8, 16]))]
            r_nonempty = [(a, ln) for a, ln in r_segs if ln > 0]
            w_nonempty = [(a, ln) for a, ln in w_segs if ln > 0]
            r_wire = ";".join(f"{a},{ln}" for a, ln in r_nonempty) or "NONE"
            w_wire = ";".join(f"{a},{ln}" for a, ln in w_nonempty) or "NONE"

            r_flat = [x for a, ln in r_nonempty for x in range(a, a + ln)]
            w_flat = [x for a, ln in w_nonempty for x in range(a, a + ln)]
            r_allowed = set(r_flat)
            w_allowed = set(w_flat)

            op_tokens: List[str] = []
            mem: Dict[int, int] = {}
            transcript: List[int] = []
            acc_ok = True

            for _ in range(rng.randint(1, 5)):
                kind_pick = rng.choice(["R_OK", "W_OK", "D_OK", "R_BAD", "W_RO", "W_MISMATCH", "D_RO"])
                if kind_pick == "R_OK" and r_nonempty:
                    base, ln = rng.choice(r_nonempty)
                    sub_ln = rng.randint(1, ln)
                    op_tokens.append(f"R:{base},{sub_ln}")
                    op_list = [("R", base, sub_ln, 0)]
                elif kind_pick == "W_OK" and w_nonempty:
                    base, ln = rng.choice(w_nonempty)
                    sub_ln = rng.randint(1, ln)
                    op_tokens.append(f"W:{base},{sub_ln}")
                    op_list = [("W", base, sub_ln, sub_ln)]
                elif kind_pick == "D_OK" and w_nonempty:
                    base, ln = rng.choice(w_nonempty)
                    sub_ln = rng.randint(1, ln)
                    op_tokens.append(f"D:{base},{sub_ln}")
                    op_list = [("D", base, sub_ln, 0)]
                elif kind_pick == "R_BAD":
                    bad_a = 0x20000 if w_nonempty and rng.random() < 0.5 else 0x10000
                    op_tokens.append(f"R:{bad_a},24")
                    op_list = [("R", bad_a, 24, 0)]
                elif kind_pick == "W_RO":
                    op_tokens.append("W:65536,4")
                    op_list = [("W", 65536, 4, 4)]
                elif kind_pick == "W_MISMATCH" and w_nonempty:
                    base, ln = w_nonempty[0]
                    pay_l = max(0, ln - 2) if rng.random() < 0.5 else (ln + 3)
                    op_tokens.append(f"W:{base},{ln},{pay_l}")
                    op_list = [("W", base, ln, pay_l)]
                else:
                    op_tokens.append("D:65536,4")
                    op_list = [("D", 65536, 4, 0)]

                for tag_k, a, ln, p_ln in op_list:
                    span = range(a, a + ln)
                    if tag_k == "R":
                        if not all(x in r_allowed for x in span):
                            acc_ok = False
                        transcript.extend(mem.get(x, self._cleanroom_init_byte(x)) for x in span)
                    elif tag_k == "W":
                        if p_ln != ln or not all(x in w_allowed for x in span):
                            acc_ok = False
                        for x in range(a, a + min(ln, p_ln)):
                            mem[x] = 0x42
                    else:
                        if not all(x in w_allowed for x in span):
                            acc_ok = False
                        for x in span:
                            mem[x] = 0

            w_cap = len(w_flat)
            pay_len = rng.choice([0, w_cap // 2, w_cap, w_cap + 1])
            rep_len = pay_len if rng.random() < 0.65 else rng.choice([0, max(0, pay_len - 1), pay_len + 1])
            len_ok = (rep_len == pay_len) and (pay_len <= w_cap) and (pay_len < (1 << 32))
            both_ok = acc_ok and len_ok

            ops_wire = ";".join(op_tokens)
            use_exec = (case_idx % 2 == 0)
            if not use_exec:
                cmds.append(f"CONSUMER_ACCESS_AUDIT|{r_wire}|{w_wire}|{pay_len}|{rep_len}|{ops_wire}")
                expected.append(f"RES|{1 if acc_ok else 0}|{1 if len_ok else 0}|{1 if both_ok else 0}")
            else:
                cmds.append(f"CONSUMER_ACCESS_AUDIT|{r_wire}|{w_wire}|{pay_len}|{rep_len}|{ops_wire}|exec")
                r_post = [mem.get(x, self._cleanroom_init_byte(x)) for x in r_flat]
                w_post = [mem.get(x, self._cleanroom_init_byte(x)) for x in w_flat]
                expected.append(
                    f"RES|{1 if acc_ok else 0}|{1 if len_ok else 0}|{1 if both_ok else 0}|"
                    f"{self._cleanroom_fnv1a64(r_post)}|{self._cleanroom_fnv1a64(w_post)}|"
                    f"{self._cleanroom_fnv1a64(transcript)}"
                )

        actual = run_oracle_batch(cmds)
        self.assertEqual(actual, expected)

    def test_cleanroom_split_consumer_framing_independence_and_budget_caps(self) -> None:
        """§2.7.4.1, §2.7.5, §2.7.8.2: framing-equivalent Split chains produce identical consumer results."""
        rng = random.Random(0x20261120)
        cmds: List[str] = []
        pair_indices: List[Tuple[int, int, str]] = []
        regs_wire = "0,65536;65536,65536;131072,65536"

        for p_idx in range(60):
            sz = 16
            r_tot = rng.choice([12, 24, 48])
            w_tot = rng.choice([8, 16, 32])
            r_gpa = 0x10000 + 64 * p_idx
            w_gpa = 0x20000 + 64 * p_idx
            r_req = rng.choice([0, r_tot // 2, r_tot, r_tot + 8])
            w_resp = rng.choice([0, w_tot // 2, w_tot, w_tot + 8])
            if p_idx % 6 == 0:
                max_alloc = r_tot - 4  # pre-read budget cap
            elif p_idx % 6 == 1:
                r_req = r_tot + 32
                max_alloc = r_tot + 8  # post-handle budget cap
            else:
                max_alloc = max(r_tot, r_req, w_resp) + 16

            # Chain A: 2 contiguous descriptors
            tbl_a = [(0, 0, 0, 0) for _ in range(sz)]
            tbl_a[0] = (r_gpa, r_tot, F_NEXT, 1)
            tbl_a[1] = (w_gpa, w_tot, F_WRITE, 0)
            descs_a = ";".join(f"{a},{ln},{f},{n}" for a, ln, f, n in tbl_a)

            # Chain B: 3 readable + 3 writable descriptors (with optional 0-length readable prefix)
            c1 = rng.randint(1, r_tot - 2)
            c2 = rng.randint(1, r_tot - c1 - 1)
            r_parts = [(r_gpa, 0), (r_gpa, c1), (r_gpa + c1, c2), (r_gpa + c1 + c2, r_tot - c1 - c2)]
            w1 = rng.randint(1, w_tot - 1)
            w_parts = [(w_gpa, w1), (w_gpa + w1, w_tot - w1)]
            segs = [(a, ln, False) for a, ln in r_parts] + [(a, ln, True) for a, ln in w_parts]
            slots = [0] + rng.sample(range(1, sz), len(segs) - 1)
            tbl_b = [(0, 0, 0, 0) for _ in range(sz)]
            for j, (a, ln, is_w) in enumerate(segs):
                has_n = j + 1 < len(segs)
                fl = (F_WRITE if is_w else 0) | (F_NEXT if has_n else 0)
                tbl_b[slots[j]] = (a, ln, fl, slots[j + 1] if has_n else 0)
            descs_b = ";".join(f"{a},{ln},{f},{n}" for a, ln, f, n in tbl_b)

            # Clean-room expected output
            if r_tot > max_alloc or max(r_tot, max(r_req, w_resp)) > max_alloc:
                col = "RES|BUDGET_CAP|0|1"
            else:
                req_slice = [self._cleanroom_init_byte(x) for x in range(r_gpa, r_gpa + r_tot)][:r_req]
                used_len = min(w_resp, w_tot)
                resp = [
                    ((0x7E if not req_slice else req_slice[i % len(req_slice)]) ^ 0x3C ^ (i & 0xFF)) & 0xFF
                    for i in range(used_len)
                ]
                col = (
                    f"RES|OK|{len(req_slice)}|{used_len}|"
                    f"{self._cleanroom_fnv1a64(req_slice)}|{self._cleanroom_fnv1a64(resp)}|1"
                )
            exp_both = f"{col}\t{col}"

            ia = len(cmds)
            cmds.append(f"SPLIT_CONSUMER_STEP|{sz}|0|{r_req}|{w_resp}|{max_alloc}|0|{regs_wire}|{descs_a}")
            cmds.append(f"SPLIT_CONSUMER_STEP|{sz}|0|{r_req}|{w_resp}|{max_alloc}|4|{regs_wire}|{descs_b}")
            pair_indices.append((ia, ia + 1, exp_both))

        actual = run_oracle_batch(cmds)
        for ia, ib, exp_both in pair_indices:
            self.assertEqual(actual[ia], actual[ib], "Framing-equivalent chains diverged")
            self.assertEqual(actual[ia], exp_both)

    def test_cleanroom_consumer_worker_trace_all_four_modes(self) -> None:
        """§2.7.6.1, §2.7.9, §2.8.8, §2.8.12, §2.8.16: clean-room worker trace & exec verification."""
        cmds = [
            # Split worker trace: 65535 -> 1 wraparound + IN_ORDER completion flush + U32_MOD fault check
            "CONSUMER_WORKER_TRACE|split|4|1|2|65535|0|PENDING;POP:0:1;POP:1:1;COMPLETE:1:8;COMPLETE:0:8;SAVE_LOAD;POP:2:1;COMPLETE:2:4294967296",
            # Packed worker trace: non-pow2 size=5 wraparound + UNPOP + NOTIFY_DATA reachability
            "CONSUMER_WORKER_TRACE|packed|5|0|4|4|1|POP:7:2;UNPOP;POP:7:2;COMPLETE:7:8;NOTIFY_DATA:1",
            # Split real worker execution: 65535 -> 0 wraparound + pre-read over-budget non-leaking recovery
            "CONSUMER_WORKER_TRACE|split_exec|4|1|65535|65535|0|PUB:0:4:4;STEP:4:4:16;PUB:2:32:4;STEP:4:4:16;PUB:0:4:4;STEP:4:4:16",
            # Packed real worker execution: wrap counter flip 1 -> 0 across slot 3 -> 0
            "CONSUMER_WORKER_TRACE|packed_exec|4|1|3|3|1|PUB:5:4:1:3;STEP:0:4:16;STEP:0:4:16",
        ]
        outs = run_oracle_batch(cmds)
        self.assertEqual(
            outs[0],
            "RES|2|2|1|1|3|2|1|PEND_1,POP_0@65535,POP_1@0,COMP_65535,COMP_1,MIGRATED,POP_2@1,COMP_FAULT",
        )
        self.assertEqual(
            outs[1],
            "RES|1:0|1:0|0|4|2|2|0|POP_7@4.1->1.0,UNPOP_7@4.1,POP_7@4.1->1.0,COMP_1.0,NOTIFY_OK@1.0",
        )
        sp_req0 = [self._cleanroom_init_byte(0x100000 + i) for i in range(4)]
        sp_resp0 = [(sp_req0[i % 4] ^ 0x3C ^ i) & 0xFF for i in range(4)]
        sp_h0 = self._cleanroom_fnv1a64(sp_resp0)
        sp_h_empty = self._cleanroom_fnv1a64([])
        self.assertEqual(
            outs[2],
            f"RES|2|2|2|0|4|0|PUB_0,COMP_0_4_0_1_4_{sp_h0},PUB_2,COMP_2_0_1_0_0_{sp_h_empty},PUB_0,COMP_0_4_0_0_4_{sp_h0}",
        )
        pk_resp = [(0x7E ^ 0x3C ^ i) & 0xFF for i in range(4)]
        pk_h = self._cleanroom_fnv1a64(pk_resp)
        self.assertEqual(
            outs[3],
            f"RES|0:0|0:0|0|0|0|PUB_5@3,COMP_5_4_0_1_4_{pk_h},IDLE_0",
        )


if __name__ == "__main__":
    unittest.main()
