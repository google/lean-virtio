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

"""Standalone Python 3 stdlib conformance runner for OASIS VIRTIO 1.4 vectors.

Validates JSON `format_version == 2` schema integrity, `VTR1` binary decoding
and canonical re-encoding, non-zero canary guest-RAM confinement, Split (§2.7)
and Packed (§2.8) queue execution, three-valued notification obligations (`MUST`,
`MAY`, `MUST_NOT`), `framing_twins` stream equivalence, negative self-tests, and
optional 100% cross-verification against `lean_virtio_oracle`.

Two checking modes are supported (see `README.md`, "Checking Modes"):

* full (default): every structural check plus the synthetic canonical payload
  checks (`canonical_used_len`, `response_stream_fnv1a64`, twin-group digests,
  and the `dirty bytes <= sum(used.len)` accounting of the canonical consumer).
* `--structural-only`: drops only the synthetic canonical payload checks, so
  real devices whose response bytes and `used.len` values are device-defined
  can still be checked for write confinement, `used.len <= writable capacity`,
  used id validity (and FIFO order when VIRTIO_F_IN_ORDER is negotiated), ring
  indices, and notification obligations.

This script checks the vectors against its OWN built-in reference executor
(and, optionally, cross-checks every step against `lean_virtio_oracle`); it
has no hook for an external device. External implementations run the vectors
through the C99 runner in `c/` (directly in C / C++, or via FFI from other
languages; see `examples/`).

Usage (from any working directory):

    python3 -B conformance/queue/tests/run_conformance.py conformance/queue/vectors
    python3 -B conformance/queue/tests/run_conformance.py --structural-only
    python3 -B conformance/queue/tests/run_conformance.py --verify-with-lean-oracle
"""

from __future__ import annotations

import argparse
import base64
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import time
from typing import Any

os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True

VQ_DESC_F_NEXT = 1
VQ_DESC_F_WRITE = 2
VQ_DESC_F_INDIRECT = 4
VQ_DESC_F_AVAIL_BIT = 1 << 7
VQ_DESC_F_USED_BIT = 1 << 15

VQ_AVAIL_F_NO_IRQ = 1

VQ_EVENT_ENABLE = 0
VQ_EVENT_DISABLE = 1
VQ_EVENT_DESC = 2
VQ_EVENT_RESERVED = 3

VQ_F_INDIRECT_DESC = 1 << 28
VQ_F_EVENT_IDX = 1 << 29
VQ_F_VERSION_1 = 1 << 32
VQ_F_RING_PACKED = 1 << 34
VQ_F_IN_ORDER = 1 << 35
# Every feature bit the public vectors may negotiate (`--no-indirect` base mask).
VQ_F_ALL_KNOWN = (
    VQ_F_INDIRECT_DESC | VQ_F_EVENT_IDX | VQ_F_VERSION_1 | VQ_F_RING_PACKED | VQ_F_IN_ORDER
)

VTR1_MAGIC = b"VTR1"
VTR1_VERSION = 1
VTR1_CAT_GUEST = 0

TAG_NEGOTIATE_FEATURES = 0x01
TAG_SETUP_QUEUE = 0x02
TAG_ACTIVATE_DEVICE = 0x03
TAG_PUBLISH_CHAIN = 0x04
TAG_KICK_QUEUE = 0x08
TAG_RESET_DEVICE = 0x09
TAG_PUBLISH_INDIRECT_CHAIN = 0x0A
TAG_PUBLISH_PACKED_CHAIN = 0x0B

HEADER_FLAG_RING_PACKED = 1 << 4

DEFAULT_DESC_GPA = 0x1000
DEFAULT_DRIVER_GPA = 0x2000
DEFAULT_DEVICE_GPA = 0x3000
INDIRECT_ARENA_GPA = 0x8000
DATA_ARENA_GPA = 0x9000

ID_RE = re.compile(r"^[a-z0-9_]+$")
HEX64_RE = re.compile(r"^0x[0-9a-f]{1,16}$")

# `<repo_root>` of the lean-virtio checkout (`conformance/queue/tests/run_conformance.py`).
REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_VECTORS_DIR = Path(__file__).resolve().parents[1] / "vectors"
DEFAULT_ORACLE = REPO_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"
ORACLE_ENV_VAR = "LEAN_VIRTIO_ORACLE"

# Mutations of the built-in synthetic reference device, used only by negative
# demos and self-tests. `payload` flips every response byte the reference
# consumer writes (XOR 0xFF) while leaving every structural observation intact.
REFERENCE_MUTATIONS = ("none", "payload")

# Checks skipped by `--structural-only` (kept in sync with `README.md`).
STRUCTURAL_ONLY_SKIPPED_CHECKS = (
    "used.len == canonical_used_len (per completion)",
    "dirty guest bytes <= sum(used.len) per step",
    "projections.queue_api.response_stream_fnv1a64",
    "used.len values inside projections canonical_used_elems / used_elements",
    "framing_twins expected_stream_fnv1a64 and twin-group digest equality",
    "payload-mutation negative self-test",
)

# Display name of the built-in reference executor (the C runner's is
# `oasis-c99-reference`).
RUNNER_NAME = "oasis-python-reference"

# Printed (by both runners) when every failure is a synthetic payload check.
STRUCTURAL_ONLY_HINT = (
    "[HINT] every failure is a synthetic canonical-payload check (canonical used.len, "
    "response digest, or dirty-byte accounting). A device whose response bytes and "
    "used.len are device-defined should run in structural-only mode "
    "(--structural-only / VQ_CONF_CHECK_STRUCTURAL_ONLY)."
)


def resolve_oracle_path(explicit: Path | None) -> Path:
    """Resolve the oracle binary: explicit path > `$LEAN_VIRTIO_ORACLE` > default."""
    if explicit is not None:
        return explicit
    env = os.environ.get(ORACLE_ENV_VAR)
    if env:
        return Path(env)
    return DEFAULT_ORACLE


def canary_byte(gpa: int) -> int:
    mix = (gpa ^ (gpa >> 8) ^ (gpa >> 17) ^ (gpa >> 29)) & 0xFF
    raw = 0xA5 ^ mix
    return 0xA5 if raw == 0 else raw


def build_canary_ram(ram_size: int) -> bytearray:
    # Exact vectorization in pure stdlib: `g ^ (g >> 8)` repeats every 65,536 bytes,
    # while `(g >> 17) ^ (g >> 29)` is constant on every 131,072-byte (128 KiB) block!
    base256 = bytes(range(256))
    blk64k = bytearray(65536)
    for hi in range(256):
        mask = 0xA5 ^ hi
        row = bytes((0xA5 if (b ^ mask) == 0 else (b ^ mask)) for b in base256)
        blk64k[hi * 256 : (hi + 1) * 256] = row
    blk128k_0 = bytes(blk64k) * 2
    out = bytearray(ram_size)
    pos = 0
    while pos < ram_size:
        take = min(131072, ram_size - pos)
        top_mix = ((pos >> 17) ^ (pos >> 29)) & 0xFF
        if top_mix == 0:
            out[pos : pos + take] = blk128k_0[:take]
        else:
            # Direct exact per-block table via `hi` rows:
            sub = bytearray(take)
            for off64 in range(0, take, 65536):
                sub_take = min(65536, take - off64)
                for hi in range((sub_take + 255) // 256):
                    r_start = hi * 256
                    r_end = min(sub_take, r_start + 256)
                    mask = 0xA5 ^ hi ^ top_mix
                    sub[off64 + r_start : off64 + r_end] = bytes(
                        (0xA5 if (b ^ mask) == 0 else (b ^ mask))
                        for b in range(r_end - r_start)
                    )
            out[pos : pos + take] = sub
        pos += take
    return out


_CANARY_CACHE: dict[int, bytes] = {}


def fresh_canary_ram(ram_size: int) -> bytearray:
    cached = _CANARY_CACHE.get(ram_size)
    if cached is None:
        cached = bytes(build_canary_ram(ram_size))
        _CANARY_CACHE[ram_size] = cached
    return bytearray(cached)


def canonical_response_bytes(req: bytes, cap: int) -> bytes:
    if cap <= 0:
        return b""
    out = bytearray(cap)
    rlen = len(req)
    for i in range(cap):
        src = 0xA5 if rlen == 0 else req[i % rlen]
        out[i] = (src ^ 0x5C ^ ((i * 17) & 0xFF)) & 0xFF
    return bytes(out)


def fnv1a64_hex(data: bytes) -> str:
    h = 0xCBF29CE484222325
    for b in data:
        h ^= b
        h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return f"0x{h:016x}"


def vq_need_event(event_idx: int, new_idx: int, old_idx: int) -> bool:
    lhs = (new_idx - event_idx - 1) & 0xFFFF
    rhs = (new_idx - old_idx) & 0xFFFF
    return lhs < rhs


def advance_packed(idx: int, wrap: bool, size: int, steps: int) -> tuple[int, bool]:
    total = idx + steps
    flips = (total // size) & 1
    new_idx = total % size
    return new_idx, (not wrap if flips else wrap)


def packed_flags_is_avail(flags: int, wrap: bool) -> bool:
    a = bool((flags >> 7) & 1)
    u = bool((flags >> 15) & 1)
    return (a == wrap) and (u != wrap)


def arena_buf_gpa(ram_size: int, offset: int, length: int) -> int:
    cap = max(0, ram_size - (DATA_ARENA_GPA + 256))
    clamp_len = min(length, 4096)
    if cap == 0 or cap <= clamp_len:
        return DATA_ARENA_GPA
    usable = cap - clamp_len
    return DATA_ARENA_GPA + (offset % usable)


@dataclass
class Vtr1Header:
    version: int
    transport: int
    device_kind: int
    policy_flags: int
    ram_size: int
    seed_hint: int


@dataclass
class Vtr1Record:
    category: int
    tag: int
    payload: bytes


def decode_and_validate_vtr1(raw: bytes) -> tuple[Vtr1Header, list[Vtr1Record]]:
    if len(raw) < 16 or raw[:4] != VTR1_MAGIC:
        raise ValueError("invalid VTR1 header magic or length")
    ver, transport, dev_kind, pol_flags, ram_sz, seed_hint = struct.unpack_from(
        "<BBBBII", raw, 4
    )
    if ver != VTR1_VERSION:
        raise ValueError(f"unsupported VTR1 version {ver}")
    if transport not in (0, 1):
        raise ValueError(f"invalid VTR1 transport {transport}")
    if dev_kind != 0xFE:
        raise ValueError(
            f"public queue-layer conformance requires device_kind=0xFE (queue_only), got 0x{dev_kind:02x}"
        )
    eff_ram = 0x0010_0000 if ram_sz == 0 else ram_sz
    if eff_ram < 0x10000 or eff_ram > 0x0100_0000:
        raise ValueError(f"out-of-range VTR1 ram_size {ram_sz}")

    hdr = Vtr1Header(ver, transport, dev_kind, pol_flags, eff_ram, seed_hint)
    records: list[Vtr1Record] = []
    pos = 16
    allowed_tags = {
        TAG_NEGOTIATE_FEATURES,
        TAG_SETUP_QUEUE,
        TAG_ACTIVATE_DEVICE,
        TAG_PUBLISH_CHAIN,
        TAG_KICK_QUEUE,
        TAG_RESET_DEVICE,
        TAG_PUBLISH_INDIRECT_CHAIN,
        TAG_PUBLISH_PACKED_CHAIN,
    }

    while pos < len(raw):
        if pos + 4 > len(raw):
            raise ValueError("truncated VTR1 record header")
        cat, tag, plen = struct.unpack_from("<BBH", raw, pos)
        pos += 4
        if pos + plen > len(raw):
            raise ValueError("truncated VTR1 record payload")
        payload = raw[pos : pos + plen]
        pos += plen
        if cat != VTR1_CAT_GUEST:
            raise ValueError(
                f"non-guest VTR1 category {cat} prohibited in public conformance vectors"
            )
        if tag not in allowed_tags:
            raise ValueError(
                f"disallowed or adversarial VTR1 tag 0x{tag:02x} in public conformance vector"
            )
        records.append(Vtr1Record(cat, tag, payload))

    if not records:
        raise ValueError("empty VTR1 record list")

    # Canonical re-encoding check
    reenc = bytearray(raw[:16])
    for r in records:
        reenc.extend(struct.pack("<BBH", r.category, r.tag, len(r.payload)))
        reenc.extend(r.payload)
    if bytes(reenc) != raw:
        raise ValueError("non-canonical VTR1 byte encoding")

    return hdr, records


def merge_dirty_ranges(gpas: list[int]) -> list[tuple[int, int]]:
    if not gpas:
        return []
    out: list[tuple[int, int]] = []
    start = gpas[0]
    prev = gpas[0]
    for g in gpas[1:]:
        if g == prev + 1:
            prev = g
        else:
            out.append((start, prev - start + 1))
            start = g
            prev = g
    out.append((start, prev - start + 1))
    return out


class LeanOracleProcess:
    """Subprocess client for optional `--verify-with-lean-oracle <bin>` 100% cross-checks."""

    def __init__(self, bin_path: Path) -> None:
        self.bin_path = bin_path
        self.proc = subprocess.Popen(
            [str(bin_path)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        self.catalog = self._fetch_catalog()

    def close(self) -> None:
        if self.proc.poll() is None:
            assert self.proc.stdin is not None
            self.proc.stdin.close()
            self.proc.wait(timeout=5)

    def ask(self, line: str) -> str:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        resp = self.proc.stdout.readline()
        if not resp:
            raise RuntimeError(f"lean_virtio_oracle closed stdout on command: {line}")
        return resp.strip()

    def _fetch_catalog(self) -> dict[int, str]:
        resp = self.ask("CLAUSE_CATALOG")
        if not (resp.startswith("CLAUSES ") or resp.startswith("OK ")):
            raise RuntimeError(f"unexpected CLAUSE_CATALOG response: {resp}")
        body = resp.split(" ", 1)[1].strip()
        out: dict[int, str] = {}
        for item in body.split(","):
            if ":" in item:
                cid_s, name = item.split(":", 1)
                out[int(cid_s)] = name.strip()
        return out

    def init_session(
        self,
        *,
        is_packed: bool,
        queue_size: int,
        features: int,
        desc_gpa: int,
        driver_gpa: int,
        device_gpa: int,
        ram_size: int,
        policy_flags: int,
    ) -> int:
        cmd = "SESSION_INIT_PACKED" if is_packed else "SESSION_INIT"
        feats = (features | VQ_F_RING_PACKED) if is_packed else features
        resp = self.ask(
            f"{cmd} {queue_size} 0x{feats:x} 0x{desc_gpa:x} 0x{driver_gpa:x} "
            f"0x{device_gpa:x} 0x0:0x{ram_size:x} 0x{policy_flags:x}"
        )
        if not resp.startswith("OK "):
            raise RuntimeError(f"{cmd} rejected: {resp}")
        return int(resp.split()[1])

    def free_session(self, sid: int) -> None:
        resp = self.ask(f"SESSION_FREE {sid}")
        if not resp.startswith("OK"):
            raise RuntimeError(f"SESSION_FREE {sid} failed: {resp}")

    def step_split(self, sid: int, tail: str) -> dict[str, str]:
        resp = self.ask(f"SESSION_STEP {sid} {tail}")
        return self._parse_verdict(resp)

    def step_packed(self, sid: int, tail: str) -> dict[str, str]:
        resp = self.ask(f"SESSION_STEP_PACKED {sid} {tail}")
        return self._parse_verdict(resp)

    @staticmethod
    def _parse_verdict(resp: str) -> dict[str, str]:
        if not resp.startswith("VERDICT "):
            raise RuntimeError(f"expected VERDICT, got: {resp}")
        fields: dict[str, str] = {}
        for tok in resp.split()[1:]:
            if "=" in tok:
                k, v = tok.split("=", 1)
                fields[k] = v
        return fields


@dataclass
class StepTraceObs:
    is_packed: bool
    queue_size: int
    features: int
    desc_gpa: int
    driver_gpa: int
    device_gpa: int
    ram_size: int
    reset_before_step: bool
    irq_fired: bool
    needs_reset: bool
    completions: list[tuple[int, int]]
    # Split oracle tokens
    avail_flags: int = 0
    avail_idx: int = 0
    used_event: int = 0
    split_descs_tok: str = "-"
    split_avail_tok: str = "-"
    used_tok: str = "-"
    dirty_tok: str = "-"
    # Packed oracle tokens
    packed_ev_off_wrap: int = 0
    packed_ev_flags: int = 0
    packed_descs_tok: str = "-"


@dataclass
class VectorExecResult:
    steps: list[StepTraceObs] = field(default_factory=list)
    total_kicks: int = 0
    total_pops: int = 0
    readable_bytes_len: int = 0
    writable_capacity: int = 0
    used_elements: list[list[int]] = field(default_factory=list)
    stream_fnv1a64: str = "0xcbf29ce484222325"
    final_used_idx: int = 0
    packed_wrap_counter: bool | None = None
    needs_reset: bool = False


def parse_chain_payload(
    payload: bytes,
) -> tuple[int, int, int, int | None, list[tuple[int, int, bool]], bytes]:
    if len(payload) < 12:
        raise ValueError("chain payload < 12B")
    q_idx, head_idx, avail_flags, has_ue, ue_val, n_descs = struct.unpack_from(
        "<HHHBHB", payload, 0
    )
    if has_ue not in (0, 1) or n_descs == 0:
        raise ValueError("invalid chain header")
    pos = 10
    if pos + n_descs * 9 + 2 > len(payload):
        raise ValueError("truncated chain descriptors")
    descs: list[tuple[int, int, bool]] = []
    for _ in range(n_descs):
        boff, blen, wr = struct.unpack_from("<IIB", payload, pos)
        if wr not in (0, 1):
            raise ValueError("invalid write flag")
        descs.append((boff, blen, bool(wr)))
        pos += 9
    (rlen,) = struct.unpack_from("<H", payload, pos)
    pos += 2
    if pos + rlen != len(payload):
        raise ValueError("chain req_payload length mismatch")
    return (
        q_idx,
        head_idx,
        avail_flags,
        (ue_val if has_ue else None),
        descs,
        payload[pos:],
    )


def execute_vtr1_reference(
    hdr: Vtr1Header,
    records: list[Vtr1Record],
    *,
    corrupt_ro_canary: bool = False,
    inflate_used_len: bool = False,
    corrupt_payload: bool = False,
) -> VectorExecResult:
    ram_size = hdr.ram_size
    ram = fresh_canary_ram(ram_size)
    expected_ram = bytearray(ram)

    negotiated_features = VQ_F_VERSION_1 | (
        VQ_F_RING_PACKED if (hdr.policy_flags & HEADER_FLAG_RING_PACKED) else 0
    )
    activated = False
    configured = False
    reset_pending = False
    q_size = 16
    is_packed = bool(negotiated_features & VQ_F_RING_PACKED)
    desc_gpa = DEFAULT_DESC_GPA
    driver_gpa = DEFAULT_DRIVER_GPA
    device_gpa = DEFAULT_DEVICE_GPA

    avail_idx = 0
    packed_avail_idx = 0
    packed_avail_wrap = True
    next_buffer_id = 0
    ind_cursor = 0

    # Device queue state
    split_next_avail = 0
    split_used_idx = 0
    split_has_last_irq = False
    split_last_irq_idx = 0
    packed_dev_idx = 0
    packed_dev_wrap = True

    res = VectorExecResult()
    resp_stream = bytearray()

    def guest_write(gpa: int, data: bytes) -> None:
        end = gpa + len(data)
        if gpa < 0 or end > ram_size:
            raise ValueError("guest_write out of RAM bounds")
        ram[gpa:end] = data
        expected_ram[gpa:end] = data

    def alloc_indirect(cnt: int) -> int:
        nonlocal ind_cursor
        need = max(1, cnt)
        if ind_cursor + need > 256:
            ind_cursor = 0
        base = INDIRECT_ARENA_GPA + ind_cursor * 16
        ind_cursor += need
        return base

    def _range_in_ram(gpa: int, length: int) -> bool:
        return 0 <= gpa <= ram_size and 0 <= length <= ram_size - gpa

    def setup_q(sz: int, dg: int, ag: int, ug: int, en: bool) -> None:
        nonlocal configured, q_size, is_packed, desc_gpa, driver_gpa, device_gpa
        nonlocal avail_idx, packed_avail_idx, packed_avail_wrap, next_buffer_id
        nonlocal split_next_avail, split_used_idx, split_has_last_irq, split_last_irq_idx
        nonlocal packed_dev_idx, packed_dev_wrap
        if activated or not en or sz <= 0 or sz > 32768:
            raise ValueError("invalid SetupQueue")
        packed = bool(negotiated_features & VQ_F_RING_PACKED)
        if not _range_in_ram(dg, sz * 16):
            raise ValueError(
                f"SetupQueue: {'packed descriptor ring' if packed else 'split descriptor table'} "
                "does not fit in guest RAM"
            )
        if packed:
            if not _range_in_ram(ag, 4):
                raise ValueError(
                    "SetupQueue: packed driver event suppression area does not fit in guest RAM"
                )
            if not _range_in_ram(ug, 4):
                raise ValueError(
                    "SetupQueue: packed device event suppression area does not fit in guest RAM"
                )
        else:
            if not _range_in_ram(ag, 6 + 2 * sz):
                raise ValueError("SetupQueue: split available ring does not fit in guest RAM")
            if not _range_in_ram(ug, 6 + 8 * sz):
                raise ValueError("SetupQueue: split used ring does not fit in guest RAM")
        configured = True
        q_size = sz
        is_packed = packed
        desc_gpa = dg
        driver_gpa = ag
        device_gpa = ug
        avail_idx = 0
        packed_avail_idx = 0
        packed_avail_wrap = True
        next_buffer_id = 0
        split_next_avail = 0
        split_used_idx = 0
        split_has_last_irq = False
        split_last_irq_idx = 0
        packed_dev_idx = 0
        packed_dev_wrap = True
        if is_packed:
            guest_write(desc_gpa, b"\x00" * (sz * 16))
            guest_write(driver_gpa, b"\x00\x00\x00\x00")
            guest_write(device_gpa, b"\x00\x00\x00\x00")
        else:
            guest_write(driver_gpa, b"\x00" * (6 + 2 * sz))
            guest_write(device_gpa, b"\x00" * (6 + 8 * sz))

    def publish_packed(
        bid: int,
        ind: bool,
        ev_fl: int,
        ev_off: int,
        ev_wr: bool,
        descs: list[tuple[int, int, bool]],
        req_payload: bytes,
    ) -> None:
        nonlocal packed_avail_idx, packed_avail_wrap
        if not configured:
            setup_q(16, DEFAULT_DESC_GPA, DEFAULT_DRIVER_GPA, DEFAULT_DEVICE_GPA, True)
        if ev_fl == VQ_EVENT_RESERVED or len(descs) == 0 or len(descs) > q_size:
            raise ValueError("invalid PublishPackedChain")
        gpas: list[int] = []
        rcur = 0
        for boff, blen, wr in descs:
            bgpa = arena_buf_gpa(ram_size, boff, blen)
            if not wr and rcur < len(req_payload) and blen > 0:
                take = min(len(req_payload) - rcur, blen)
                guest_write(bgpa, req_payload[rcur : rcur + take])
                rcur += take
            gpas.append(bgpa)

        if ind:
            ibase = alloc_indirect(len(descs))
            for i, (_, blen, wr) in enumerate(descs):
                ifl = VQ_DESC_F_WRITE if wr else 0
                guest_write(
                    ibase + i * 16, struct.pack("<QII", gpas[i], blen, ifl << 16)
                )
            hfl = VQ_DESC_F_INDIRECT | (
                VQ_DESC_F_AVAIL_BIT if packed_avail_wrap else VQ_DESC_F_USED_BIT
            )
            guest_write(
                desc_gpa + packed_avail_idx * 16,
                struct.pack("<QIHH", ibase, len(descs) * 16, bid, hfl),
            )
            packed_avail_idx, packed_avail_wrap = advance_packed(
                packed_avail_idx, packed_avail_wrap, q_size, 1
            )
        else:
            k = len(descs)
            for i in range(k - 1, -1, -1):
                slot, wrp = advance_packed(
                    packed_avail_idx, packed_avail_wrap, q_size, i
                )
                _, blen, wr = descs[i]
                flg = VQ_DESC_F_AVAIL_BIT if wrp else VQ_DESC_F_USED_BIT
                if wr:
                    flg |= VQ_DESC_F_WRITE
                if i + 1 < k:
                    flg |= VQ_DESC_F_NEXT
                idf = bid if (i + 1 == k) else 0
                guest_write(
                    desc_gpa + slot * 16,
                    struct.pack("<QIHH", gpas[i], blen, idf, flg),
                )
            packed_avail_idx, packed_avail_wrap = advance_packed(
                packed_avail_idx, packed_avail_wrap, q_size, k
            )

        off_wrap = (ev_off & 0x7FFF) | ((1 if ev_wr else 0) << 15)
        guest_write(driver_gpa, struct.pack("<HH", off_wrap, ev_fl & 0x3))

    for rec in records:
        if rec.tag == TAG_NEGOTIATE_FEATURES:
            if len(rec.payload) != 8 or activated:
                raise ValueError("bad NegotiateFeatures")
            (negotiated_features,) = struct.unpack_from("<Q", rec.payload, 0)
            is_packed = bool(negotiated_features & VQ_F_RING_PACKED)
        elif rec.tag == TAG_SETUP_QUEUE:
            if len(rec.payload) != 29:
                raise ValueError("bad SetupQueue len")
            _, sz, dg, ag, ug, en = struct.unpack_from("<HHQQQB", rec.payload, 0)
            setup_q(sz, dg, ag, ug, bool(en))
        elif rec.tag == TAG_ACTIVATE_DEVICE:
            if len(rec.payload) != 0:
                raise ValueError("bad ActivateDevice")
            activated = True
        elif rec.tag == TAG_RESET_DEVICE:
            if len(rec.payload) != 3 or rec.payload[0] not in (0, 1):
                raise ValueError("bad ResetDevice")
            activated = False
            configured = False
            reset_pending = True
        elif rec.tag in (TAG_PUBLISH_CHAIN, TAG_PUBLISH_INDIRECT_CHAIN):
            _, head_idx, a_flags, ue_opt, descs, req_p = parse_chain_payload(
                rec.payload
            )
            ind = rec.tag == TAG_PUBLISH_INDIRECT_CHAIN
            if not configured:
                setup_q(16, DEFAULT_DESC_GPA, DEFAULT_DRIVER_GPA, DEFAULT_DEVICE_GPA, True)
                activated = True
            if len(descs) == 0 or len(descs) > q_size:
                raise ValueError("invalid PublishChain desc_count")
            if is_packed:
                bid = next_buffer_id
                next_buffer_id = (bid + 1) % q_size
                ev_fl = VQ_EVENT_ENABLE
                ev_off = 0
                if a_flags & VQ_AVAIL_F_NO_IRQ:
                    ev_fl = VQ_EVENT_DISABLE
                elif (not ind) and (ue_opt is not None) and (negotiated_features & VQ_F_EVENT_IDX):
                    ev_fl = VQ_EVENT_DESC
                    ev_off = ue_opt % q_size
                publish_packed(
                    bid, ind, ev_fl, ev_off, packed_avail_wrap, descs, req_p
                )
            else:
                head = head_idx % q_size
                gpas = []
                rcur = 0
                for boff, blen, wr in descs:
                    bgpa = arena_buf_gpa(ram_size, boff, blen)
                    if not wr and rcur < len(req_p) and blen > 0:
                        take = min(len(req_p) - rcur, blen)
                        guest_write(bgpa, req_p[rcur : rcur + take])
                        rcur += take
                    gpas.append(bgpa)
                if ind:
                    ibase = alloc_indirect(len(descs))
                    for i, (_, blen, wr) in enumerate(descs):
                        flg = (VQ_DESC_F_WRITE if wr else 0) | (
                            VQ_DESC_F_NEXT if i + 1 < len(descs) else 0
                        )
                        nxt = (i + 1) if i + 1 < len(descs) else 0
                        guest_write(
                            ibase + i * 16,
                            struct.pack("<QIHH", gpas[i], blen, flg, nxt),
                        )
                    guest_write(
                        desc_gpa + head * 16,
                        struct.pack(
                            "<QIHH", ibase, len(descs) * 16, VQ_DESC_F_INDIRECT, 0
                        ),
                    )
                else:
                    for i, (_, blen, wr) in enumerate(descs):
                        slot = (head + i) % q_size
                        nxt = ((head + i + 1) % q_size) if i + 1 < len(descs) else 0
                        flg = (VQ_DESC_F_WRITE if wr else 0) | (
                            VQ_DESC_F_NEXT if i + 1 < len(descs) else 0
                        )
                        guest_write(
                            desc_gpa + slot * 16,
                            struct.pack("<QIHH", gpas[i], blen, flg, nxt),
                        )
                rslot = avail_idx % q_size
                guest_write(driver_gpa + 4 + rslot * 2, struct.pack("<H", head))
                if (ue_opt is not None) and (negotiated_features & VQ_F_EVENT_IDX):
                    guest_write(
                        driver_gpa + 4 + q_size * 2, struct.pack("<H", ue_opt)
                    )
                avail_idx = (avail_idx + 1) & 0xFFFF
                guest_write(driver_gpa, struct.pack("<HH", a_flags, avail_idx))

        elif rec.tag == TAG_PUBLISH_PACKED_CHAIN:
            if len(rec.payload) < 12:
                raise ValueError("short PublishPackedChain")
            _, bid, ind_b, ev_fl, ev_off, ev_wr, n_descs = struct.unpack_from(
                "<HHBBHBB", rec.payload, 0
            )
            pos = 10
            if (
                ind_b not in (0, 1)
                or ev_fl > 3
                or ev_wr not in (0, 1)
                or n_descs == 0
                or pos + n_descs * 9 + 2 > len(rec.payload)
            ):
                raise ValueError("malformed PublishPackedChain header or truncated descriptors")
            descs = []
            for _ in range(n_descs):
                boff, blen, wr = struct.unpack_from("<IIB", rec.payload, pos)
                if wr not in (0, 1):
                    raise ValueError("invalid PublishPackedChain write flag")
                descs.append((boff, blen, bool(wr)))
                pos += 9
            (rlen,) = struct.unpack_from("<H", rec.payload, pos)
            pos += 2
            if pos + rlen != len(rec.payload):
                raise ValueError("PublishPackedChain req_len does not match payload_len")
            publish_packed(
                bid,
                bool(ind_b),
                ev_fl,
                ev_off,
                bool(ev_wr),
                descs,
                rec.payload[pos : pos + rlen],
            )

        elif rec.tag == TAG_KICK_QUEUE:
            if len(rec.payload) != 2 or not configured:
                raise ValueError("KickQueue invalid payload length or unconfigured queue")
            res.total_kicks += 1
            step_comps: list[tuple[int, int]] = []
            irq_fired = False

            if is_packed:
                # Snapshot pre-kick descriptors before in-place used overwrites!
                p_descs_parts: list[str] = []
                for slot in range(q_size):
                    da, dl, did, dfl = struct.unpack_from(
                        "<QIHH", expected_ram, desc_gpa + slot * 16
                    )
                    if da or dl or did or dfl:
                        p_descs_parts.append(f"{slot}:0x{da:x}:0x{dl:x}:{did}:0x{dfl:x}")
                        if (dfl & VQ_DESC_F_INDIRECT) and 0 < dl <= 4096:
                            for sub in range(min(dl // 16, 64)):
                                ia, il, iid, ifl = struct.unpack_from(
                                    "<QIHH", expected_ram, da + sub * 16
                                )
                                p_descs_parts.append(
                                    f"{32768 + sub}:0x{ia:x}:0x{il:x}:{iid}:0x{ifl:x}"
                                )

                start_idx = packed_dev_idx
                start_wrap = packed_dev_wrap
                slots_adv = 0

                for _ in range(q_size + 1):
                    ha, hl, hid, hfl = struct.unpack_from(
                        "<QIHH", ram, desc_gpa + packed_dev_idx * 16
                    )
                    if not packed_flags_is_avail(hfl, packed_dev_wrap):
                        break
                    head_slot = packed_dev_idx
                    head_wrap = packed_dev_wrap
                    r_segs: list[tuple[int, int]] = []
                    w_segs: list[tuple[int, int]] = []
                    buf_id = hid
                    chain_slots = 1
                    if hfl & VQ_DESC_F_INDIRECT:
                        for sub in range(hl // 16):
                            ia, il, _, ifl = struct.unpack_from(
                                "<QIHH", ram, ha + sub * 16
                            )
                            if ifl & VQ_DESC_F_WRITE:
                                w_segs.append((ia, il))
                            else:
                                r_segs.append((ia, il))
                    else:
                        c_idx, c_wrap = packed_dev_idx, packed_dev_wrap
                        chain_slots = 0
                        while True:
                            da, dl, did, dfl = struct.unpack_from(
                                "<QIHH", ram, desc_gpa + c_idx * 16
                            )
                            if dfl & VQ_DESC_F_WRITE:
                                w_segs.append((da, dl))
                            else:
                                r_segs.append((da, dl))
                            buf_id = did
                            chain_slots += 1
                            c_idx, c_wrap = advance_packed(c_idx, c_wrap, q_size, 1)
                            if not (dfl & VQ_DESC_F_NEXT):
                                break

                    req_bytes = b"".join(ram[g : g + l] for g, l in r_segs)
                    w_cap = sum(l for _, l in w_segs)
                    resp = canonical_response_bytes(req_bytes, w_cap)
                    if corrupt_payload:
                        resp = bytes(b ^ 0xFF for b in resp)
                    wcur = 0
                    for g, l in w_segs:
                        ram[g : g + l] = resp[wcur : wcur + l]
                        wcur += l
                    resp_stream.extend(resp)

                    rep_len = w_cap + (64 if inflate_used_len else 0)
                    ufl = (
                        (VQ_DESC_F_AVAIL_BIT | VQ_DESC_F_USED_BIT) if head_wrap else 0
                    ) | (VQ_DESC_F_WRITE if w_cap > 0 else 0)
                    struct.pack_into(
                        "<QIHH", ram, desc_gpa + head_slot * 16, 0, rep_len, buf_id, ufl
                    )
                    packed_dev_idx, packed_dev_wrap = advance_packed(
                        packed_dev_idx, packed_dev_wrap, q_size, chain_slots
                    )
                    slots_adv += chain_slots
                    step_comps.append((buf_id, rep_len))
                    res.total_pops += 1
                    res.readable_bytes_len += len(req_bytes)
                    res.writable_capacity += w_cap
                    res.used_elements.append([buf_id, rep_len])

                ev_off_wrap, ev_flags_raw = struct.unpack_from("<HH", ram, driver_gpa)
                ev_fl = ev_flags_raw & 0x3
                if slots_adv > 0:
                    if ev_fl == VQ_EVENT_ENABLE:
                        irq_fired = True
                    elif ev_fl == VQ_EVENT_DESC and (negotiated_features & VQ_F_EVENT_IDX):
                        t_idx = ev_off_wrap & 0x7FFF
                        t_wrap = bool((ev_off_wrap >> 15) & 1)
                        for s_i in range(slots_adv):
                            vi, vw = advance_packed(start_idx, start_wrap, q_size, s_i)
                            if vi == t_idx and vw == t_wrap:
                                irq_fired = True
                                break

                if corrupt_ro_canary:
                    ram[0x8F00] ^= 0xFF

                dirty_gpas: list[int] = []
                d_end = desc_gpa + q_size * 16
                dev_end = device_gpa + 4
                for pg in range(0, ram_size, 4096):
                    pg_end = min(ram_size, pg + 4096)
                    if ram[pg:pg_end] != expected_ram[pg:pg_end]:
                        for g in range(pg, pg_end):
                            if ram[g] != expected_ram[g]:
                                if not ((desc_gpa <= g < d_end) or (device_gpa <= g < dev_end)):
                                    dirty_gpas.append(g)
                        expected_ram[pg:pg_end] = ram[pg:pg_end]

                dranges = merge_dirty_ranges(dirty_gpas)
                res.steps.append(
                    StepTraceObs(
                        is_packed=True,
                        queue_size=q_size,
                        features=negotiated_features,
                        desc_gpa=desc_gpa,
                        driver_gpa=driver_gpa,
                        device_gpa=device_gpa,
                        ram_size=ram_size,
                        reset_before_step=reset_pending,
                        irq_fired=irq_fired,
                        needs_reset=False,
                        completions=step_comps,
                        packed_ev_off_wrap=ev_off_wrap,
                        packed_ev_flags=ev_flags_raw,
                        packed_descs_tok=",".join(p_descs_parts) if p_descs_parts else "-",
                        used_tok=(
                            ",".join(f"{cid}:0x{clen:x}" for cid, clen in step_comps)
                            if step_comps
                            else "-"
                        ),
                        dirty_tok=(
                            ",".join(f"0x{dg:x}:0x{dl:x}" for dg, dl in dranges)
                            if dranges
                            else "-"
                        ),
                    )
                )
                res.final_used_idx = packed_dev_idx
                res.packed_wrap_counter = packed_dev_wrap

            else:
                a_flags, a_idx = struct.unpack_from("<HH", ram, driver_gpa)
                while split_next_avail != a_idx:
                    aslot = split_next_avail % q_size
                    (head,) = struct.unpack_from("<H", ram, driver_gpa + 4 + aslot * 2)
                    split_next_avail = (split_next_avail + 1) & 0xFFFF
                    r_segs = []
                    w_segs = []
                    cur = head
                    while True:
                        da, dl, dfl, dnx = struct.unpack_from(
                            "<QIHH", ram, desc_gpa + cur * 16
                        )
                        if dfl & VQ_DESC_F_INDIRECT:
                            ic = 0
                            while True:
                                ia, il, ifl, inx = struct.unpack_from(
                                    "<QIHH", ram, da + ic * 16
                                )
                                if ifl & VQ_DESC_F_WRITE:
                                    w_segs.append((ia, il))
                                else:
                                    r_segs.append((ia, il))
                                if not (ifl & VQ_DESC_F_NEXT):
                                    break
                                ic = inx
                            break
                        if dfl & VQ_DESC_F_WRITE:
                            w_segs.append((da, dl))
                        else:
                            r_segs.append((da, dl))
                        if not (dfl & VQ_DESC_F_NEXT):
                            break
                        cur = dnx

                    req_bytes = b"".join(ram[g : g + l] for g, l in r_segs)
                    w_cap = sum(l for _, l in w_segs)
                    resp = canonical_response_bytes(req_bytes, w_cap)
                    if corrupt_payload:
                        resp = bytes(b ^ 0xFF for b in resp)
                    wcur = 0
                    for g, l in w_segs:
                        ram[g : g + l] = resp[wcur : wcur + l]
                        wcur += l
                    resp_stream.extend(resp)

                    rep_len = w_cap + (64 if inflate_used_len else 0)
                    uslot = split_used_idx % q_size
                    struct.pack_into(
                        "<II", ram, device_gpa + 4 + uslot * 8, head, rep_len
                    )
                    split_used_idx = (split_used_idx + 1) & 0xFFFF
                    struct.pack_into("<H", ram, device_gpa + 2, split_used_idx)
                    step_comps.append((head, rep_len))
                    res.total_pops += 1
                    res.readable_bytes_len += len(req_bytes)
                    res.writable_capacity += w_cap
                    res.used_elements.append([head, rep_len])

                ue_val = 0
                if negotiated_features & VQ_F_EVENT_IDX:
                    (ue_val,) = struct.unpack_from(
                        "<H", ram, driver_gpa + 4 + q_size * 2
                    )
                    struct.pack_into(
                        "<H", ram, device_gpa + 4 + q_size * 8, split_next_avail
                    )

                if step_comps:
                    if negotiated_features & VQ_F_EVENT_IDX:
                        old_u = split_last_irq_idx if split_has_last_irq else 0
                        if vq_need_event(ue_val, split_used_idx, old_u):
                            irq_fired = True
                            split_has_last_irq = True
                            split_last_irq_idx = split_used_idx
                    elif not (a_flags & VQ_AVAIL_F_NO_IRQ):
                        irq_fired = True

                if corrupt_ro_canary:
                    ram[0x8F00] ^= 0xFF

                s_descs_parts: list[str] = []
                for slot in range(q_size):
                    da, dl, dfl, dnx = struct.unpack_from(
                        "<QIHH", ram, desc_gpa + slot * 16
                    )
                    if da or dl or dfl or dnx:
                        s_descs_parts.append(f"{slot}:0x{da:x}:0x{dl:x}:0x{dfl:x}:{dnx}")
                        if (dfl & VQ_DESC_F_INDIRECT) and 0 < dl <= 4096:
                            for sub in range(min(dl // 16, 64)):
                                ia, il, ifl, inx = struct.unpack_from(
                                    "<QIHH", ram, da + sub * 16
                                )
                                s_descs_parts.append(
                                    f"{32768 + sub}:0x{ia:x}:0x{il:x}:0x{ifl:x}:{inx}"
                                )
                s_avail_parts = [
                    f"{slot}:{struct.unpack_from('<H', ram, driver_gpa + 4 + slot * 2)[0]}"
                    for slot in range(q_size)
                ]

                dirty_gpas = []
                u_hdr_ftr = 6 if (negotiated_features & VQ_F_EVENT_IDX) else 4
                u_end = device_gpa + u_hdr_ftr + q_size * 8
                for pg in range(0, ram_size, 4096):
                    pg_end = min(ram_size, pg + 4096)
                    if ram[pg:pg_end] != expected_ram[pg:pg_end]:
                        for g in range(pg, pg_end):
                            if ram[g] != expected_ram[g]:
                                if not (device_gpa <= g < u_end):
                                    dirty_gpas.append(g)
                        expected_ram[pg:pg_end] = ram[pg:pg_end]
                dranges = merge_dirty_ranges(dirty_gpas)

                res.steps.append(
                    StepTraceObs(
                        is_packed=False,
                        queue_size=q_size,
                        features=negotiated_features,
                        desc_gpa=desc_gpa,
                        driver_gpa=driver_gpa,
                        device_gpa=device_gpa,
                        ram_size=ram_size,
                        reset_before_step=reset_pending,
                        irq_fired=irq_fired,
                        needs_reset=False,
                        completions=step_comps,
                        avail_flags=a_flags,
                        avail_idx=a_idx,
                        used_event=ue_val,
                        split_descs_tok=(
                            ",".join(s_descs_parts) if s_descs_parts else "-"
                        ),
                        split_avail_tok=(
                            ",".join(s_avail_parts) if s_avail_parts else "-"
                        ),
                        used_tok=(
                            ",".join(f"{cid}:0x{clen:x}" for cid, clen in step_comps)
                            if step_comps
                            else "-"
                        ),
                        dirty_tok=(
                            ",".join(f"0x{dg:x}:0x{dl:x}" for dg, dl in dranges)
                            if dranges
                            else "-"
                        ),
                    )
                )
                res.final_used_idx = split_used_idx
                res.packed_wrap_counter = None

            reset_pending = False

    res.stream_fnv1a64 = fnv1a64_hex(bytes(resp_stream))
    return res


def parse_dirty_tok(dirty_tok: str) -> list[tuple[int, int]]:
    if dirty_tok == "-":
        return []
    out: list[tuple[int, int]] = []
    for part in dirty_tok.split(","):
        g_s, l_s = part.split(":", 1)
        out.append((int(g_s, 16), int(l_s, 16)))
    return out


def _is_nonneg_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def first_unconfined_addr(
    dirty_ranges: list[tuple[int, int]], wconf: list[list[int]]
) -> int | None:
    """First dirty guest address outside every `write_confinement` span, if any."""
    if not isinstance(wconf, list):
        raise ValueError("schema: write_confinement must be a list")
    for idx, sp in enumerate(wconf):
        if (
            not isinstance(sp, list)
            or len(sp) != 2
            or not _is_nonneg_int(sp[0])
            or not _is_nonneg_int(sp[1])
        ):
            raise ValueError(
                f"schema: write_confinement[{idx}] must be a non-negative [gpa, len] pair"
            )
    for dg, dl in dirty_ranges:
        for addr in range(dg, dg + dl):
            if not any(sp[0] <= addr < sp[0] + sp[1] for sp in wconf):
                return addr
    return None


def dirty_confined_in_spans(
    dirty_ranges: list[tuple[int, int]], wconf: list[list[int]]
) -> bool:
    return first_unconfined_addr(dirty_ranges, wconf) is None


class PayloadCheckError(ValueError):
    """A failed check that exists only for the synthetic canonical consumer.

    Raised by the full-mode-only checks (canonical `used.len`, dirty-bytes
    accounting, response / twin FNV-1a digests) so the CLI can suggest
    `--structural-only` when every failure is of this kind.
    """


def _fmt_outstanding_ids(ids: list[int]) -> str:
    if len(ids) == 1:
        return str(ids[0])
    if not ids:
        return "none"
    return "one of [" + ",".join(str(i) for i in ids) + "]"


def match_completions(
    completions: list[tuple[int, int]], exp_comps: list[dict[str, Any]], in_order: bool
) -> list[int]:
    """Map each observed completion to its `expected_completions` index.

    With VIRTIO_F_IN_ORDER the device must complete buffers in the order they
    were made available (OASIS §2.7.9 / §2.8.8), so completion `i` must be
    expected entry `i`. Without it OASIS lets the device use buffers in any
    order, so ids are matched as a multiset (each completion takes the first
    outstanding expected entry with the same id). Same rule as the C runner.
    """
    used = [False] * len(exp_comps)
    out: list[int] = []
    for ci, (cid, _) in enumerate(completions):
        if in_order:
            if cid != exp_comps[ci]["id"]:
                raise ValueError(
                    f"completion id mismatch at [{ci}]: expected={exp_comps[ci]['id']} "
                    f"got={cid} (VIRTIO_F_IN_ORDER: FIFO order)"
                )
            j = ci
        else:
            j = next(
                (k for k, ec in enumerate(exp_comps) if not used[k] and ec["id"] == cid), -1
            )
            if j < 0:
                outstanding = [ec["id"] for k, ec in enumerate(exp_comps) if not used[k]]
                raise ValueError(
                    f"completion id mismatch at [{ci}]: "
                    f"expected={_fmt_outstanding_ids(outstanding)} got={cid}"
                )
        used[j] = True
        out.append(j)
    return out


def validate_step_against_policy_spec(
    step_spec: dict[str, Any],
    obs: StepTraceObs,
    *,
    structural_only: bool = False,
) -> bool:
    """Check one `KickQueue` step; returns True when the obligation is `MAY`.

    With `structural_only=True` the synthetic canonical payload checks
    (`used.len == canonical_used_len` and `dirty bytes <= sum(used.len)`) are
    skipped; every other check below is always enforced.

    Checks run in the same precedence order as the C runner, root causes
    first: schema, `needs_reset`, completion count, used ids (FIFO order only
    with VIRTIO_F_IN_ORDER), `used.len <= max_writable_len`, write
    confinement, the notification obligation, then (full mode) canonical
    `used.len` and dirty-bytes accounting. A device that drops a chain (and
    therefore its interrupt) reports the completion count mismatch, not the
    missing interrupt.
    """
    if "OK" not in step_spec.get("allowed_verdicts", []):
        raise ValueError("schema: allowed_verdicts missing OK")
    ob = step_spec["notify_obligation"]
    allowed_irq = step_spec["allowed_irq"]
    if ob == "MUST" and allowed_irq != [True]:
        raise ValueError(
            f"schema: MUST obligation must have allowed_irq=[True], got {allowed_irq}"
        )
    if ob == "MUST_NOT" and allowed_irq != [False]:
        raise ValueError(
            f"schema: MUST_NOT obligation must have allowed_irq=[False], got {allowed_irq}"
        )
    if ob == "MAY" and sorted(allowed_irq) != [False, True]:
        raise ValueError(
            f"schema: MAY obligation must allow [False, True], got {allowed_irq}"
        )
    if ob not in ("MUST", "MUST_NOT", "MAY"):
        raise ValueError(f"schema: unknown notify_obligation {ob!r}")
    if obs.needs_reset not in step_spec.get("allowed_needs_reset", []):
        raise ValueError(
            f"needs_reset mismatch: needs_reset={obs.needs_reset} not in "
            f"allowed_needs_reset={step_spec.get('allowed_needs_reset', [])}"
        )
    exp_comps = step_spec["expected_completions"]
    if len(obs.completions) != len(exp_comps):
        raise ValueError(
            f"completion count mismatch: expected={len(exp_comps)} got={len(obs.completions)}"
        )
    total_reported = 0
    matched = match_completions(
        obs.completions, exp_comps, bool(obs.features & VQ_F_IN_ORDER)
    )
    for ci, ((cid, clen), ei) in enumerate(zip(obs.completions, matched)):
        ec = exp_comps[ei]
        if clen > ec["max_writable_len"]:
            raise ValueError(
                f"completion[{ci}] (id={cid}) used.len {clen} exceeds max_writable_len "
                f"{ec['max_writable_len']}"
            )
        total_reported += clen

    dranges = parse_dirty_tok(obs.dirty_tok)
    bad_addr = first_unconfined_addr(dranges, step_spec["write_confinement"])
    if bad_addr is not None:
        raise ValueError(
            "unauthorized guest-RAM modification outside write_confinement "
            f"(canary corrupted at gpa=0x{bad_addr:x})"
        )

    if obs.irq_fired not in allowed_irq:
        raise ValueError(
            f"IRQ obligation {ob} violated: irq_fired={obs.irq_fired} not in "
            f"allowed_irq={allowed_irq}"
        )

    if not structural_only:
        for ci, ((cid, clen), ei) in enumerate(zip(obs.completions, matched)):
            ec = exp_comps[ei]
            if clen != ec["canonical_used_len"]:
                raise PayloadCheckError(
                    f"completion[{ci}] (id={cid}) used.len {clen} != canonical_used_len "
                    f"{ec['canonical_used_len']}"
                )
        dirty_bytes = sum(dl for _, dl in dranges)
        # OASIS §2.7.8.2 lets a device write more than `len` bytes, so this
        # accounting is a property of the canonical consumer only.
        if dirty_bytes > total_reported:
            raise PayloadCheckError(
                f"dirty_bytes {dirty_bytes} exceeds total reported used.len {total_reported}"
            )

    return ob == "MAY"


def format_oracle_step_tail(obs: StepTraceObs, irq_override: bool | None = None) -> str:
    irq_b = int(obs.irq_fired if irq_override is None else irq_override)
    rst_b = int(obs.needs_reset)
    if obs.is_packed:
        return (
            f"0 0x{obs.packed_ev_off_wrap:x} 0x{obs.packed_ev_flags:x} "
            f"{obs.packed_descs_tok} {obs.used_tok} {obs.dirty_tok} {irq_b} {rst_b}"
        )
    return (
        f"0 0x{obs.avail_flags:x} {obs.avail_idx} {obs.used_event} "
        f"{obs.split_descs_tok} {obs.split_avail_tok} {obs.used_tok} "
        f"{obs.dirty_tok} {irq_b} {rst_b}"
    )


def replay_vector_on_lean_oracle(
    oracle: LeanOracleProcess,
    vec: dict[str, Any],
    exec_res: VectorExecResult,
) -> int:
    # 1. Verify clause catalog alignment
    cids = vec["clause_ids"]
    cnames = vec["clauses"]
    if len(cids) != len(cnames) or not cids:
        raise ValueError(f"{vec['id']}: invalid clause_ids/clauses arrays")
    for cid, cname in zip(cids, cnames):
        cat_name = oracle.catalog.get(cid)
        if cat_name != cname:
            raise ValueError(
                f"{vec['id']}: clause {cid} name {cname!r} != oracle catalog {cat_name!r}"
            )

    oracle_steps = 0
    ob_code_map = {"MAY": "0", "MUST": "1", "MUST_NOT": "2"}

    for pol_name in ("oasis_strict", "amb01_permissive"):
        pol_obj = vec["allowed_outcomes"][pol_name]
        pol_flags = int(pol_obj["policy_flags"], 16)
        sid: int | None = None
        cur_sig: tuple[bool, int, int, int, int, int] | None = None
        try:
            for step_spec, obs in zip(pol_obj["steps"], exec_res.steps):
                sig = (
                    obs.is_packed,
                    obs.queue_size,
                    obs.features,
                    obs.desc_gpa,
                    obs.driver_gpa,
                    obs.device_gpa,
                )
                if obs.reset_before_step or sid is None or sig != cur_sig:
                    if sid is not None:
                        oracle.free_session(sid)
                    sid = oracle.init_session(
                        is_packed=obs.is_packed,
                        queue_size=obs.queue_size,
                        features=obs.features,
                        desc_gpa=obs.desc_gpa,
                        driver_gpa=obs.driver_gpa,
                        device_gpa=obs.device_gpa,
                        ram_size=obs.ram_size,
                        policy_flags=pol_flags,
                    )
                    cur_sig = sig

                tail = format_oracle_step_tail(obs)
                verd = (
                    oracle.step_packed(sid, tail)
                    if obs.is_packed
                    else oracle.step_split(sid, tail)
                )
                oracle_steps += 1
                if verd.get("outcome") != "0":
                    raise ValueError(
                        f"{vec['id']} ({pol_name}) oracle rejected step: {verd}"
                    )
                exp_ob_code = ob_code_map[step_spec["notify_obligation"]]
                if verd.get("obligation") != exp_ob_code:
                    raise ValueError(
                        f"{vec['id']} ({pol_name}) obligation {verd.get('obligation')} != {exp_ob_code}"
                    )

                # If obligation is MAY under oasis_strict, also prove the opposite IRQ choice
                # is accepted by `lean_virtio_oracle`!
                if pol_name == "oasis_strict" and step_spec["notify_obligation"] == "MAY":
                    alt_sid = oracle.init_session(
                        is_packed=obs.is_packed,
                        queue_size=obs.queue_size,
                        features=obs.features,
                        desc_gpa=obs.desc_gpa,
                        driver_gpa=obs.driver_gpa,
                        device_gpa=obs.device_gpa,
                        ram_size=obs.ram_size,
                        policy_flags=pol_flags,
                    )
                    try:
                        # Replay any preceding steps since the last queue init on `alt_sid`
                        step_idx = step_spec["step_index"]
                        start_s = step_idx
                        while start_s > 0 and not exec_res.steps[start_s].reset_before_step:
                            start_s -= 1
                        for prev_s in range(start_s, step_idx):
                            ptail = format_oracle_step_tail(exec_res.steps[prev_s])
                            if exec_res.steps[prev_s].is_packed:
                                oracle.step_packed(alt_sid, ptail)
                            else:
                                oracle.step_split(alt_sid, ptail)
                        alt_tail = format_oracle_step_tail(
                            obs, irq_override=(not obs.irq_fired)
                        )
                        alt_verd = (
                            oracle.step_packed(alt_sid, alt_tail)
                            if obs.is_packed
                            else oracle.step_split(alt_sid, alt_tail)
                        )
                        oracle_steps += 1
                        if alt_verd.get("outcome") != "0":
                            raise ValueError(
                                f"{vec['id']}: MAY alternate IRQ rejected by oracle: {alt_verd}"
                            )
                    finally:
                        oracle.free_session(alt_sid)
        finally:
            if sid is not None:
                oracle.free_session(sid)

    return oracle_steps


def vector_required_features(vec: dict[str, Any]) -> int:
    """Optional feature bits a vector needs from the device (`VERSION_1` excluded).

    The union of `features_u64`, every `NegotiateFeatures` value in the trace,
    `RING_PACKED` for a packed `VTR1` header, and `INDIRECT_DESC` whenever the
    trace publishes an indirect chain. Malformed traces fall back to the JSON
    fields; they are rejected later by full validation.
    """
    req = 0
    try:
        req |= int(str(vec.get("features_u64", "0x0")), 16)
    except ValueError:
        pass
    try:
        raw = base64.b64decode(vec["vtrace_b64"], validate=True)
    except (KeyError, ValueError, TypeError):
        return req & ~VQ_F_VERSION_1
    if len(raw) >= 16 and raw[7] & HEADER_FLAG_RING_PACKED:
        req |= VQ_F_RING_PACKED
    pos = 16
    while pos + 4 <= len(raw):
        _, tag, plen = struct.unpack_from("<BBH", raw, pos)
        payload = raw[pos + 4 : pos + 4 + plen]
        if len(payload) != plen:
            break
        if tag == TAG_NEGOTIATE_FEATURES and plen == 8:
            req |= struct.unpack_from("<Q", payload, 0)[0]
        elif tag == TAG_PUBLISH_INDIRECT_CHAIN:
            req |= VQ_F_INDIRECT_DESC
        elif tag == TAG_PUBLISH_PACKED_CHAIN and plen >= 5 and payload[4] != 0:
            req |= VQ_F_INDIRECT_DESC
        pos += 4 + plen
    return req & ~VQ_F_VERSION_1


def resolve_supported_features(supported: int, no_indirect: bool) -> int:
    """Effective feature filter mask (0 = no filter), mirroring the C99 runner."""
    if no_indirect:
        base = supported if supported != 0 else VQ_F_ALL_KNOWN
        return base & ~VQ_F_INDIRECT_DESC
    return supported


def unsupported_features(vec: dict[str, Any], supported: int) -> int:
    """Required bits outside `supported` (always 0 when `supported == 0`)."""
    if supported == 0:
        return 0
    return vector_required_features(vec) & ~supported


def order_insensitive_used(
    elems: list[list[int]], steps: list[StepTraceObs], counts: list[int]
) -> list[list[int]]:
    """Normalize a flat `[id, len]` list of every step's completions.

    `counts[i]` completions belong to step `i`. Steps without
    VIRTIO_F_IN_ORDER may complete their buffers in any order, so their slice
    is sorted; IN_ORDER steps keep completion order.
    """
    out: list[list[int]] = []
    pos = 0
    for obs, n in zip(steps, counts):
        chunk = [list(e) for e in elems[pos : pos + n]]
        pos += n
        if not obs.features & VQ_F_IN_ORDER:
            chunk.sort()
        out.extend(chunk)
    out.extend(list(e) for e in elems[pos:])
    return out


def validate_vector_schema_and_execute(
    vec: dict[str, Any],
    oracle: LeanOracleProcess | None,
    *,
    structural_only: bool = False,
    reference_mutation: str = "none",
) -> tuple[VectorExecResult, int, int]:
    req_keys = {
        "id",
        "ring",
        "transport",
        "device_kind",
        "queue_size",
        "ram_size",
        "ring_layout",
        "features",
        "features_u64",
        "consumer_split_offset",
        "vtrace_b64",
        "vtrace_sha256",
        "clause_ids",
        "clauses",
        "allowed_outcomes",
        "projections",
        "note",
    }
    missing = req_keys - set(vec.keys())
    if missing:
        raise ValueError(f"vector missing required keys: {sorted(missing)}")
    vid = vec["id"]
    if not isinstance(vid, str) or not ID_RE.match(vid):
        raise ValueError(f"invalid vector id {vid!r}")
    if vec["ring"] not in ("split", "packed"):
        raise ValueError(f"{vid}: invalid ring {vec['ring']!r}")
    if vec["transport"] not in ("mmio_v2", "modern_pci"):
        raise ValueError(f"{vid}: invalid transport {vec['transport']!r}")
    if vec["device_kind"] != "queue_only":
        raise ValueError(
            f"{vid}: public conformance requires device_kind='queue_only', got {vec['device_kind']!r}"
        )
    if not HEX64_RE.match(vec["features_u64"]):
        raise ValueError(f"{vid}: invalid features_u64 {vec['features_u64']!r}")

    raw_vtr1 = base64.b64decode(vec["vtrace_b64"], validate=True)
    calc_sha = hashlib.sha256(raw_vtr1).hexdigest()
    if calc_sha != vec["vtrace_sha256"]:
        raise ValueError(f"{vid}: vtrace_sha256 mismatch ({calc_sha} != {vec['vtrace_sha256']})")

    hdr, records = decode_and_validate_vtr1(raw_vtr1)
    if reference_mutation not in REFERENCE_MUTATIONS:
        raise ValueError(f"unknown reference mutation {reference_mutation!r}")
    exec_res = execute_vtr1_reference(
        hdr, records, corrupt_payload=(reference_mutation == "payload")
    )

    s_steps = vec["allowed_outcomes"]["oasis_strict"]["steps"]
    p_steps = vec["allowed_outcomes"]["amb01_permissive"]["steps"]
    if len(exec_res.steps) != len(s_steps) or len(s_steps) != len(p_steps):
        raise ValueError(f"{vid}: step count mismatch")

    may_count = 0
    for idx, obs in enumerate(exec_res.steps):
        for pol_name, steps in (("oasis_strict", s_steps), ("amb01_permissive", p_steps)):
            try:
                is_may = validate_step_against_policy_spec(
                    steps[idx], obs, structural_only=structural_only
                )
            except ValueError as exc:
                raise ValueError(f"{vid}: step {idx} [{pol_name}]: {exc}") from exc
            if is_may and pol_name == "oasis_strict":
                may_count += 1

    qapi = vec["projections"]["queue_api"]
    for key, got in (
        ("total_kicks", exec_res.total_kicks),
        ("expected_pops", exec_res.total_pops),
        ("readable_bytes_len", exec_res.readable_bytes_len),
        ("writable_capacity", exec_res.writable_capacity),
    ):
        if got != qapi[key]:
            raise ValueError(
                f"{vid}: queue_api projection mismatch: {key} expected={qapi[key]} got={got}"
            )
    guest = vec["projections"]["guest"]
    counts = [len(s["expected_completions"]) for s in s_steps]
    obs_elems = order_insensitive_used(exec_res.used_elements, exec_res.steps, counts)
    if structural_only:
        # Used ids only (in completion order with IN_ORDER, as a per-step
        # multiset without it); `used.len <= max_writable_len` was already
        # enforced per completion above.
        obs_ids = [e[0] for e in obs_elems]
        canon = order_insensitive_used(qapi["canonical_used_elems"], exec_res.steps, counts)
        guest_elems = order_insensitive_used(guest["used_elements"], exec_res.steps, counts)
        if obs_ids != [e[0] for e in canon] or obs_ids != [e[0] for e in guest_elems]:
            raise ValueError(
                f"{vid}: used id projection mismatch: expected="
                f"{[e[0] for e in guest['used_elements']]} got={obs_ids}"
            )
    else:
        # Full mode checks the response digest for EVERY vector, including
        # multi-pop and multi-step vectors (one stream over all completions).
        canon = order_insensitive_used(qapi["canonical_used_elems"], exec_res.steps, counts)
        if obs_elems != canon:
            raise PayloadCheckError(
                f"{vid}: queue_api canonical payload projection mismatch: canonical_used_elems "
                f"expected={qapi['canonical_used_elems']} got={exec_res.used_elements}"
            )
        if exec_res.stream_fnv1a64 != qapi["response_stream_fnv1a64"]:
            raise PayloadCheckError(
                f"{vid}: queue_api canonical payload projection mismatch: response FNV-1a "
                f"(response_stream_fnv1a64) expected={qapi['response_stream_fnv1a64']} "
                f"got={exec_res.stream_fnv1a64} ({exec_res.total_pops} completions over "
                f"{exec_res.total_kicks} steps)"
            )
        if obs_elems != order_insensitive_used(guest["used_elements"], exec_res.steps, counts):
            raise PayloadCheckError(
                f"{vid}: guest used_elements projection mismatch: expected="
                f"{guest['used_elements']} got={exec_res.used_elements}"
            )

    for key, got in (
        ("final_used_idx", exec_res.final_used_idx),
        ("packed_wrap_counter", exec_res.packed_wrap_counter),
        ("needs_reset", exec_res.needs_reset),
    ):
        if got != guest[key]:
            raise ValueError(
                f"{vid}: guest projection mismatch: {key} expected={guest[key]} got={got}"
            )

    oracle_steps = 0
    if oracle is not None:
        oracle_steps = replay_vector_on_lean_oracle(oracle, vec, exec_res)

    return exec_res, may_count, oracle_steps


def run_negative_selftests(
    sample_vec: dict[str, Any], *, structural_only: bool = False
) -> int:
    """Prove the active detectors reject mutated synthetic reference behavior."""
    passed = 0
    so = structural_only
    raw = base64.b64decode(sample_vec["vtrace_b64"])
    hdr, records = decode_and_validate_vtr1(raw)
    s_step = sample_vec["allowed_outcomes"]["oasis_strict"]["steps"][0]

    # 1. Unauthorized read-only / canary modification must be rejected!
    bad_ro = execute_vtr1_reference(hdr, records, corrupt_ro_canary=True)
    try:
        validate_step_against_policy_spec(s_step, bad_ro.steps[0], structural_only=so)
        raise RuntimeError("negative self-test failed: RO canary overwrite accepted")
    except ValueError:
        passed += 1

    # 2. Inflated `used.len` > `max_writable_len` must be rejected!
    bad_len = execute_vtr1_reference(hdr, records, inflate_used_len=True)
    try:
        validate_step_against_policy_spec(s_step, bad_len.steps[0], structural_only=so)
        raise RuntimeError("negative self-test failed: inflated used.len accepted")
    except ValueError:
        passed += 1

    # 3. `VTR1` category spoofing (`category = 2` StateInjection) & non-`queue_only`
    #    device_kind (`0 = blk`) must both be rejected!
    spoof = raw[:16] + struct.pack("<BBHH", 2, 0x20, 2, 0xFFFF)
    try:
        decode_and_validate_vtr1(spoof)
        raise RuntimeError("negative self-test failed: StateInjection VTR1 accepted")
    except ValueError:
        passed += 1

    non_queue_dev = raw[:6] + b"\x00" + raw[7:]
    try:
        decode_and_validate_vtr1(non_queue_dev)
        raise RuntimeError("negative self-test failed: non-queue_only device_kind accepted")
    except ValueError:
        passed += 1

    # 4. Missed `MUST` interrupt must be rejected!
    good = execute_vtr1_reference(hdr, records)
    missed_obs = good.steps[0]
    missed_obs.irq_fired = False
    must_spec = dict(s_step, notify_obligation="MUST", allowed_irq=[True])
    try:
        validate_step_against_policy_spec(must_spec, missed_obs, structural_only=so)
        raise RuntimeError("negative self-test failed: missed MUST IRQ accepted")
    except ValueError:
        passed += 1

    # 5. Spurious `MUST_NOT` interrupt must be rejected!
    spur_obs = execute_vtr1_reference(hdr, records).steps[0]
    spur_obs.irq_fired = True
    mnot_spec = dict(s_step, notify_obligation="MUST_NOT", allowed_irq=[False])
    try:
        validate_step_against_policy_spec(mnot_spec, spur_obs, structural_only=so)
        raise RuntimeError("negative self-test failed: spurious MUST_NOT IRQ accepted")
    except ValueError:
        passed += 1

    # 6. `MAY` obligation must accept BOTH `irq_fired=False` and `irq_fired=True`!
    may_spec = dict(s_step, notify_obligation="MAY", allowed_irq=[False, True])
    obs_f = execute_vtr1_reference(hdr, records).steps[0]
    obs_f.irq_fired = False
    obs_t = execute_vtr1_reference(hdr, records).steps[0]
    obs_t.irq_fired = True
    assert validate_step_against_policy_spec(may_spec, obs_f, structural_only=so) is True
    assert validate_step_against_policy_spec(may_spec, obs_t, structural_only=so) is True
    passed += 1

    # 7. Full mode only: payload-only corruption of the synthetic reference
    #    device (structurally identical observations) must be rejected.
    if not structural_only:
        try:
            validate_vector_schema_and_execute(
                sample_vec, None, reference_mutation="payload"
            )
            raise RuntimeError("negative self-test failed: payload corruption accepted")
        except ValueError:
            passed += 1

    return passed


def build_arg_parser() -> argparse.ArgumentParser:
    default_dir = DEFAULT_VECTORS_DIR
    ap = argparse.ArgumentParser(
        description="Standalone Python 3 OASIS VIRTIO 1.4 queue conformance suite verifier."
    )
    ap.add_argument(
        "vectors_path",
        nargs="?",
        type=Path,
        default=default_dir,
        help="Directory of `*.json` conformance suites or a single JSON suite file "
        f"(default: {default_dir})",
    )
    ap.add_argument(
        "--structural-only",
        action="store_true",
        help="Skip the synthetic canonical payload checks (canonical_used_len, "
        "response/twin FNV-1a digests, dirty-bytes <= used.len accounting) and keep "
        "write confinement, used.len <= writable capacity, used id validity (FIFO "
        "order with VIRTIO_F_IN_ORDER), "
        "ring indices, and notification obligations",
    )
    ap.add_argument(
        "--verify-with-lean-oracle",
        nargs="?",
        type=Path,
        const=Path(""),
        default=None,
        metavar="ORACLE_BIN",
        help="Cross-verify every step against `lean_virtio_oracle`. The binary is "
        f"ORACLE_BIN if given, else --oracle, else ${ORACLE_ENV_VAR}, else "
        "<repo_root>/.lake/build/bin/lean_virtio_oracle",
    )
    ap.add_argument(
        "--oracle",
        type=Path,
        default=None,
        metavar="PATH",
        help="Path to `lean_virtio_oracle`; implies --verify-with-lean-oracle",
    )
    ap.add_argument(
        "--reference-mutation",
        choices=REFERENCE_MUTATIONS,
        default="none",
        help="Negative demo: mutate the built-in synthetic reference device "
        "(`payload` flips every response byte; structural behavior is unchanged)",
    )
    ap.add_argument(
        "--continue-on-error",
        action="store_true",
        help="Run every vector and report every failure instead of stopping at the "
        "first one (exit status is still 1 if any vector failed)",
    )
    ap.add_argument(
        "--supported-features",
        type=_parse_hex_u64,
        default=0,
        metavar="HEX",
        help="Feature bits the implementation supports (e.g. 0xd20000000); vectors "
        "needing other bits are skipped ([SKIP]), not failed. 0 = no filter; "
        "VERSION_1 is implied",
    )
    ap.add_argument(
        "--no-indirect",
        action="store_true",
        help="Skip vectors that need VIRTIO_F_INDIRECT_DESC (removes bit 28 from "
        "--supported-features, or from all known features when no mask is given)",
    )
    return ap


def _parse_hex_u64(text: str) -> int:
    try:
        val = int(text, 16)
    except ValueError:
        raise argparse.ArgumentTypeError(f"invalid hex feature mask {text!r}") from None
    if val < 0 or val >= (1 << 64):
        raise argparse.ArgumentTypeError(f"feature mask {text!r} out of u64 range")
    return val


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    structural_only: bool = args.structural_only

    t0 = time.perf_counter()
    target: Path = args.vectors_path
    if target.is_file():
        suite_files = [target]
    elif target.is_dir():
        suite_files = sorted(target.glob("*.json"))
    else:
        print(f"[FAIL] Vectors path not found: {target}", file=sys.stderr)
        return 1

    if not suite_files:
        print(f"[FAIL] No *.json suite files found in {target}", file=sys.stderr)
        return 1

    oracle: LeanOracleProcess | None = None
    use_oracle = args.verify_with_lean_oracle is not None or args.oracle is not None
    if use_oracle:
        explicit = args.verify_with_lean_oracle
        if explicit is None or explicit == Path(""):
            explicit = args.oracle
        oracle_path = resolve_oracle_path(explicit)
        if not oracle_path.is_file():
            print(
                f"[FAIL] Lean oracle binary not found: {oracle_path} (build it with "
                f"`lake build lean_virtio_oracle`, or pass --oracle PATH / set "
                f"{ORACLE_ENV_VAR})",
                file=sys.stderr,
            )
            return 1
        oracle = LeanOracleProcess(oracle_path)

    total_suites = 0
    total_vectors = 0
    total_steps = 0
    total_may = 0
    total_oracle_steps = 0
    skipped = 0
    failures: list[str] = []
    payload_failures = 0
    supported = resolve_supported_features(args.supported_features, args.no_indirect)
    continue_on_error: bool = args.continue_on_error
    mode = "structural-only" if structural_only else "full"
    runner_name = f"{RUNNER_NAME}{'-payload-mutant' if args.reference_mutation == 'payload' else ''}"
    twin_digests: dict[str, str] = {}
    sample_vec: dict[str, Any] | None = None
    where = "-"
    cur_vid = ""
    neg_passed = 0
    stop = False  # fail-fast: stop at the first failing vector

    def report(msg: str, note: str | None = None) -> None:
        # Same layout as the C runner: `[FAIL] vector <id>...` or `[FAIL] suite <file>: ...`.
        if cur_vid:
            if msg.startswith(f"{cur_vid}: "):
                msg = msg[len(cur_vid) + 2 :]
            print(f"[FAIL] vector {cur_vid}: {msg}", file=sys.stderr)
            if note:
                print(f"    spec: {note}", file=sys.stderr)
        else:
            print(f"[FAIL] suite {where}: {msg}", file=sys.stderr)
        failures.append(msg)

    try:
        for sf in suite_files:
            where = sf.name
            cur_vid = ""
            try:
                doc = json.loads(sf.read_text(encoding="utf-8"))
                if doc.get("format_version") != 2:
                    raise ValueError(
                        f"{sf.name}: unsupported format_version {doc.get('format_version')}"
                    )
                vecs = doc.get("vectors")
                if not isinstance(vecs, list) or not vecs or doc.get("vector_count") != len(vecs):
                    raise ValueError(f"{sf.name}: vector_count mismatch")
            except (ValueError, KeyError, TypeError) as exc:
                report(str(exc))
                if not continue_on_error:
                    break
                continue

            seen_ids: set[str] = set()
            for vec in vecs:
                cur_vid = str(vec.get("id", "")) if isinstance(vec, dict) else ""
                try:
                    if vec["id"] in seen_ids:
                        raise ValueError(f"{sf.name}: duplicate vector id {vec['id']}")
                    seen_ids.add(vec["id"])
                    if sample_vec is None:
                        sample_vec = vec

                    missing = unsupported_features(vec, supported)
                    if missing:
                        print(
                            f"[SKIP] vector {vec['id']} requires unsupported feature(s) "
                            f"0x{missing:x}",
                            file=sys.stderr,
                        )
                        skipped += 1
                        continue

                    exec_res, may_c, orc_c = validate_vector_schema_and_execute(
                        vec,
                        oracle,
                        structural_only=structural_only,
                        reference_mutation=args.reference_mutation,
                    )

                    if "twin_group" in vec and not structural_only:
                        tg = vec["twin_group"]
                        gid = tg["group_id"]
                        if exec_res.stream_fnv1a64 != tg["expected_stream_fnv1a64"]:
                            raise PayloadCheckError(
                                f"{vec['id']}: framing twin digest mismatch (group {gid}): "
                                f"stream digest expected={tg['expected_stream_fnv1a64']} "
                                f"got={exec_res.stream_fnv1a64}"
                            )
                        prev = twin_digests.get(gid)
                        if prev is not None and prev != exec_res.stream_fnv1a64:
                            raise PayloadCheckError(
                                f"twin group {gid} stream mismatch: {exec_res.stream_fnv1a64} != {prev}"
                            )
                        twin_digests[gid] = exec_res.stream_fnv1a64
                except (ValueError, KeyError, TypeError, RuntimeError, struct.error) as exc:
                    if isinstance(exc, PayloadCheckError):
                        payload_failures += 1
                    note = vec.get("note") if isinstance(vec, dict) else None
                    report(str(exc), note if isinstance(note, str) else None)
                    if not continue_on_error:
                        stop = True
                        break
                    continue
                total_vectors += 1
                total_steps += len(exec_res.steps)
                total_may += may_c
                total_oracle_steps += orc_c

            if stop:
                break
            total_suites += 1

        where = "negative self-tests"
        cur_vid = ""
        if sample_vec is None:
            report("no vectors found")
            return 1
        try:
            neg_passed = run_negative_selftests(sample_vec, structural_only=structural_only)
        except (ValueError, KeyError, TypeError, RuntimeError, struct.error) as exc:
            report(str(exc))
            return 1
    finally:
        if oracle is not None:
            oracle.close()

    elapsed = time.perf_counter() - t0

    # Summary wording is shared with the C runner (`conformance_runner.c` main).
    if failures:
        if not structural_only and payload_failures == len(failures):
            print(STRUCTURAL_ONLY_HINT, file=sys.stderr)
        print(
            f"[FAIL] {runner_name} ({mode} mode): {len(failures)} vector(s) failed, "
            f"{total_vectors} passed, {skipped} skipped; {total_steps} steps of passing "
            f"vectors checked, {neg_passed} negative self-tests passed.",
            file=sys.stderr,
        )
        return 1
    if total_vectors == 0:
        print(
            f"[FAIL] No vectors were checked ({skipped} skipped by the feature filter)",
            file=sys.stderr,
        )
        return 1

    oracle_msg = (
        f", {total_oracle_steps} Lean-oracle session verdicts cross-checked"
        if oracle is not None
        else ""
    )
    twin_msg = (
        "twin-group digests skipped"
        if structural_only
        else f"{len(twin_digests)} twin groups"
    )
    print(
        f"[PASS] {runner_name} ({mode} mode): checked {total_suites} suites, "
        f"{total_vectors} vectors, {total_steps} steps "
        f"({total_may} MAY dual-IRQ steps, {twin_msg}, "
        f"{neg_passed} negative self-tests{oracle_msg}) in {elapsed:.4f}s."
    )
    if skipped:
        print(
            f"[SKIP] {skipped} vectors skipped: they need features outside "
            f"--supported-features=0x{supported:x}."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
