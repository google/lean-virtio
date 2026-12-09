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

"""Clean-Room Independent OASIS VIRTIO 1.4 §5.4 Entropy Device Simulator & Differential Suite.

Independently implements OASIS VIRTIO 1.4 §5.4 Entropy Device semantics coupled with
§2.1-§2.8, §4.1 PCI, §4.2 MMIO, and §6 Reserved Feature Bits directly from the
specification and cross-validates bit-for-bit against the compiled native
`lean_virtio_oracle` binary across:
  - Exhaustive 136-bit feature-matrix sweep across PCI (sriovCap=0/1) & MMIO (408+ checks)
  - 0-byte configuration-space access sweep across offsets and widths
  - 80 randomized scatter-gather message-framing twin pairs (contiguous & disjoint GPAs)
    + 60 error-boundary & overlapping-range explicit-fill execution checks
  - 360 randomized bridged PCI/MMIO x Split/Packed entropy traces (90 per transport/ring
    quadrant) covering indirect chains, partial/full fills, maxChunk, MSI-X vs INT#x vs
    MMIO IRQ, EVENT_IDX suppression, VIRTIO_F_IN_ORDER FIFO/OOO, VIRTIO_F_RING_RESET
    mid-flight wipe, MMIO QueueReady pause/resume, fault propagation, and reset recovery
  - Targeted corner cases (Packed non-pow2 multi-revolution wrap flips, zero-length
    readable descriptor faults, post-fault freeze & full reset recovery)
"""

from __future__ import annotations

import random
import subprocess
import unittest
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Tuple

TESTS_DIR = Path(__file__).resolve().parent
SPEC_ROOT = TESTS_DIR.parents[1]
ORACLE_BIN = SPEC_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"

# ---------------- OASIS VIRTIO 1.4 Specification Constants ----------------

MOD16 = 1 << 16
MOD32 = 1 << 32
MOD64 = 1 << 64
VIRTIO_MSI_NO_VECTOR = 0xFFFF

# §5.4 Entropy Device architectural identity
ENTROPY_DEV_ID = 4
ENTROPY_QUEUES = 1
ENTROPY_REQ_Q = 0
ENTROPY_CFG_BYTES = 0

# §2.1 Device Status Bits
ST_ACK = 1 << 0
ST_DRV = 1 << 1
ST_DRV_OK = 1 << 2
ST_FEAT_OK = 1 << 3
ST_SUSPEND = 1 << 4
ST_NEEDS_RESET = 1 << 6
ST_FAILED = 1 << 7
ST_DEFINED = ST_ACK | ST_DRV | ST_DRV_OK | ST_FEAT_OK | ST_SUSPEND | ST_NEEDS_RESET | ST_FAILED

# §6 Reserved Feature Bits (24..49)
BIT_INDIRECT = 28
BIT_EVENT_IDX = 29
BIT_VERSION_1 = 32
BIT_ACCESS_PLATFORM = 33
BIT_RING_PACKED = 34
BIT_IN_ORDER = 35
BIT_ORDER_PLATFORM = 36
BIT_SR_IOV = 37
BIT_NOTIFICATION_DATA = 38
BIT_NOTIF_CONFIG_DATA = 39
BIT_RING_RESET = 40
BIT_ADMIN_VQ = 41
BIT_SUSPEND = 43

COMMON_TRANSPORT_BITS = frozenset(
    {
        BIT_INDIRECT,
        BIT_EVENT_IDX,
        BIT_VERSION_1,
        BIT_ACCESS_PLATFORM,
        BIT_RING_PACKED,
        BIT_IN_ORDER,
        BIT_ORDER_PLATFORM,
        BIT_NOTIFICATION_DATA,
        BIT_RING_RESET,
        BIT_SUSPEND,
    }
)
PCI_EXTRA_BITS = frozenset({BIT_NOTIF_CONFIG_DATA, BIT_ADMIN_VQ})

# §2.7 / §2.8 Descriptor flags
FL_NEXT = 0x0001
FL_WRITE = 0x0002
FL_INDIRECT = 0x0004
FL_AVAIL = 0x0080
FL_USED = 0x8000

# §4.1 PCI Common Config offsets & ISR bits
PCI_OFF_DFSEL = 0x00
PCI_OFF_GFSEL = 0x08
PCI_OFF_GF = 0x0C
PCI_OFF_MSIX_CFG = 0x10
PCI_OFF_NUMQ = 0x12
PCI_OFF_STATUS = 0x14
PCI_OFF_QSEL = 0x16
PCI_OFF_QSIZE = 0x18
PCI_OFF_QMSIX = 0x1A
PCI_OFF_QENABLE = 0x1C
PCI_OFF_DESCLO = 0x20
PCI_OFF_DESCHI = 0x24
PCI_OFF_DRVLO = 0x28
PCI_OFF_DRVHI = 0x2C
PCI_OFF_DEVLO = 0x30
PCI_OFF_DEVHI = 0x34
PCI_OFF_QRESET = 0x3A
PCI_ISR_Q = 1
PCI_ISR_CFG = 2

# §4.2 MMIO Register offsets & IRQ bits
MMIO_MAGIC = 0x74726976
MMIO_VERSION = 2
MMIO_OFF_MAGIC = 0x00
MMIO_OFF_VERSION = 0x04
MMIO_OFF_DEVID = 0x08
MMIO_OFF_VENDOR = 0x0C
MMIO_OFF_DF = 0x10
MMIO_OFF_DFSEL = 0x14
MMIO_OFF_GF = 0x20
MMIO_OFF_GFSEL = 0x24
MMIO_OFF_QSEL = 0x30
MMIO_OFF_QMAX = 0x34
MMIO_OFF_QSIZE = 0x38
MMIO_OFF_QREADY = 0x44
MMIO_OFF_QNOTIFY = 0x50
MMIO_OFF_INTSTAT = 0x60
MMIO_OFF_INTACK = 0x64
MMIO_OFF_STATUS = 0x70
MMIO_OFF_DESCLO = 0x80
MMIO_OFF_DESCHI = 0x84
MMIO_OFF_DRVLO = 0x90
MMIO_OFF_DRVHI = 0x94
MMIO_OFF_DEVLO = 0xA0
MMIO_OFF_DEVHI = 0xA4
MMIO_OFF_QRESET = 0xC0
MMIO_OFF_CFGGEN = 0xFC
MMIO_INT_USED = 1
MMIO_INT_CFG = 2


def run_oracle(cmds: List[str]) -> List[str]:
    if not ORACLE_BIN.is_file():
        raise FileNotFoundError(f"lean_virtio_oracle missing at {ORACLE_BIN}")
    res = subprocess.run(
        [str(ORACLE_BIN)],
        input="\n".join(cmds) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    out = [line.strip() for line in res.stdout.splitlines() if line.strip()]
    if len(out) != len(cmds):
        raise RuntimeError(f"Line count mismatch: sent {len(cmds)}, got {len(out)}")
    return out


def fnv1a_64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) & (MOD64 - 1)
    return h


def base_ram_byte(addr: int) -> int:
    return ((addr * 131) + 0x5A) & 0xFF


def entropy_allowed_feature_bits(transport: str, sriov_cap: bool) -> int:
    bits = set(COMMON_TRANSPORT_BITS)
    if transport == "pci":
        bits |= PCI_EXTRA_BITS
        if sriov_cap:
            bits.add(BIT_SR_IOV)
    mask = 0
    for b in bits:
        mask |= 1 << b
    return mask


# ---------------- Clean-Room §5.4.1–§5.4.4 Config Simulator ----------------


def sim_entropy_config(
    transport: str,
    sriov_cap: bool,
    offered: int,
    accepted: int,
    cfg_steps: List[Tuple],
) -> str:
    allowed = entropy_allowed_feature_bits(transport, sriov_cap)
    dev_ok = ((offered >> BIT_VERSION_1) & 1) == 1 and (offered & ~allowed) == 0
    drv_ok = (
        ((accepted >> BIT_VERSION_1) & 1) == 1
        and (accepted & ~offered) == 0
        and (accepted & ~allowed) == 0
    )
    both_ok = dev_ok and drv_ok
    # §5.4.4: Entropy device has 0-byte configuration space, so every R/W is OOB.
    tags = ["E:CFG_OOB" for _ in cfg_steps]
    tag_s = ",".join(tags) if tags else "-"
    return (
        f"RES|{ENTROPY_DEV_ID}|{ENTROPY_QUEUES}|{ENTROPY_CFG_BYTES}"
        f"|{int(dev_ok)}|{int(drv_ok)}|{int(both_ok)}|{tag_s}"
    )


# ---------------- Clean-Room §5.4.6 Request & ByteMem Simulator ----------------


def sim_entropy_request(
    readable: List[Tuple[int, int]],
    writable: List[Tuple[int, int]],
    payload: bytes,
    rep_used_len: int,
    do_exec: bool,
) -> str:
    w_cap = sum(l for _, l in writable)
    p_len = len(payload)

    # §5.4.6.1: strict driver conformance (no device-readable descriptors; >0 writable bytes)
    drv_ok = (len(readable) == 0) and (w_cap > 0)
    # §5.4.6.2 + §2.7.8.2: 1 <= written <= writableCap, fits in u32, exact used.len
    dev_ok = (1 <= p_len) and (p_len <= w_cap) and (p_len < MOD32) and (rep_used_len == p_len)
    both_ok = drv_ok and dev_ok
    written = p_len if both_ok else 0

    if len(readable) > 0:
        err = "READABLE_FORBIDDEN"
    elif w_cap == 0:
        err = "ZERO_WRITABLE_CAP"
    elif p_len == 0:
        err = "EMPTY_ENTROPY"
    elif rep_used_len == 0:
        err = "ZERO_USED_LEN"
    elif rep_used_len > w_cap or p_len > w_cap:
        err = "USED_LEN_GT_CAP"
    elif rep_used_len >= MOD32 or p_len >= MOD32:
        err = "USED_LEN_OVERFLOW32"
    elif rep_used_len != p_len:
        err = "USED_LEN_NE_WRITTEN"
    else:
        err = "OK"

    if not do_exec:
        return f"RES|{int(drv_ok)}|{int(dev_ok)}|{int(both_ok)}|{w_cap}|{written}|{err}"

    # Execute byte stream against deterministic baseline Guest RAM
    ram_overlay: Dict[int, int] = {}
    w_stream = [a for base, ln in writable for a in range(base, base + ln)]
    r_stream = [a for base, ln in readable for a in range(base, base + ln)]

    if both_ok:
        for addr, bval in zip(w_stream, payload):
            ram_overlay[addr] = bval
        received = bytes(ram_overlay.get(a, base_ram_byte(a)) for a in w_stream[:rep_used_len])
    else:
        received = b""

    written_set = set(w_stream[:written])
    w_set = set(w_stream)
    ro_ok = all(
        (a in written_set) or (ram_overlay.get(a, base_ram_byte(a)) == base_ram_byte(a))
        for a in r_stream
    )
    sentinels = [0, 0xFFFF_FFF0]
    for base, ln in writable:
        if base > 0:
            sentinels.append(base - 1)
        sentinels.append(base + ln)
    out_ok = all(
        (a in written_set) or (ram_overlay.get(a, base_ram_byte(a)) == base_ram_byte(a))
        for a in w_stream[written:]
    ) and all(
        (a in w_set) or (ram_overlay.get(a, base_ram_byte(a)) == base_ram_byte(a))
        for a in sentinels
    )
    recv_hex = received.hex() if received else "-"
    return (
        f"RES|{int(drv_ok)}|{int(dev_ok)}|{int(both_ok)}|{w_cap}|{written}|{err}"
        f"|{fnv1a_64(received)}|{int(ro_ok)}|{int(out_ok)}|{recv_hex}"
    )


# ---------------- Clean-Room Bridged PCI/MMIO §5.4 Entropy Simulator ----------------


@dataclass
class PendingReq:
    req_id: int
    readable: List[Tuple[int, int]]
    writable: List[Tuple[int, int]]
    slots: int = 1
    owned_slots: List[int] = field(default_factory=list)


@dataclass
class SimEntropyDevice:
    transport: str
    offered: int
    q_max: int
    ram: List[Tuple[int, int]]
    msix_en: bool = False
    msix_cnt: int = 0
    sriov_cap: bool = False
    vendor_id: int = 0
    max_chunk: Optional[int] = None

    status: int = 0
    drv_feats: int = 0
    feats_locked: bool = False
    activated: bool = False
    df_sel: int = 0
    gf_sel: int = 0
    q_sel: int = 0
    irq_reg: int = 0
    cfg_gen: int = 0
    cfg_msix_vec: int = VIRTIO_MSI_NO_VECTOR

    q_size: int = 0
    q_enabled: bool = False
    q_resetting: bool = False
    q_desc: int = 0
    q_drv: int = 0
    q_dev: int = 0
    q_msix_vec: int = VIRTIO_MSI_NO_VECTOR

    # Active queue runtime (None when uninitialized or wiped)
    aq_live: bool = False
    aq_packed: bool = False
    aq_size: int = 0
    aq_event_idx: bool = False
    aq_indirect: bool = False
    aq_in_order: bool = False
    aq_needs_reset: bool = False
    s_next_avail: int = 0
    s_next_used: int = 0
    s_last_chk_used: int = 0
    p_av_idx: int = 0
    p_av_wrap: bool = True
    p_us_idx: int = 0
    p_us_wrap: bool = True
    p_last_chk_idx: int = 0
    p_last_chk_wrap: bool = True
    completed_since_chk: int = 0
    in_flight: List[PendingReq] = field(default_factory=list)
    device_owned_slots: List[int] = field(default_factory=list)

    total_bytes: int = 0
    suspend_transition: str = "none"
    deferred_cfg: bool = False
    trace_tags: List[str] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.q_size = self.q_max if self.transport == "pci" else 0

    def _in_ram(self, addr: int, ln: int) -> bool:
        if ln == 0:
            return True
        if addr + ln > MOD64:
            return False
        return any(ra <= addr and addr + ln <= ra + rl for ra, rl in self.ram)

    @staticmethod
    def _ov(a1: int, l1: int, a2: int, l2: int) -> bool:
        return l1 > 0 and l2 > 0 and a1 < a2 + l2 and a2 < a1 + l1

    def _ring_wf(self) -> bool:
        packed = ((self.drv_feats >> BIT_RING_PACKED) & 1) == 1
        sz = self.q_size
        if sz == 0 or sz > 32768:
            return False
        if not packed and (sz & (sz - 1)) != 0:
            return False
        if self.q_desc % 16 != 0:
            return False
        if packed:
            if self.q_drv % 4 != 0 or self.q_dev % 4 != 0:
                return False
            dl, drl, dvl = 16 * sz, 4, 4
        else:
            if self.q_drv % 2 != 0 or self.q_dev % 4 != 0:
                return False
            dl, drl, dvl = 16 * sz, 6 + 2 * sz, 6 + 8 * sz
        if not (
            self._in_ram(self.q_desc, dl)
            and self._in_ram(self.q_drv, drl)
            and self._in_ram(self.q_dev, dvl)
        ):
            return False
        return not (
            self._ov(self.q_desc, dl, self.q_drv, drl)
            or self._ov(self.q_desc, dl, self.q_dev, dvl)
            or self._ov(self.q_drv, drl, self.q_dev, dvl)
        )

    def _live(self) -> bool:
        return (
            (self.status & ST_DRV_OK) != 0
            and (self.status & (ST_SUSPEND | ST_NEEDS_RESET | ST_FAILED)) == 0
        )

    def _can_drain(self) -> bool:
        return self._live() or (
            self.suspend_transition == "suspending"
            and (self.status & ST_DRV_OK) != 0
            and (self.status & ST_SUSPEND) != 0
            and (self.status & (ST_NEEDS_RESET | ST_FAILED)) == 0
        )

    def _can_qcfg(self) -> bool:
        if (self.status & ST_FEAT_OK) == 0:
            return False
        if (self.status & (ST_SUSPEND | ST_NEEDS_RESET | ST_FAILED)) != 0:
            return False
        if (self.status & ST_DRV_OK) != 0:
            return ((self.drv_feats >> BIT_RING_RESET) & 1) == 1
        return True

    def _can_reset_q_status(self) -> bool:
        return (self.status & (ST_SUSPEND | ST_NEEDS_RESET | ST_FAILED)) == 0

    def _reset_all(self) -> None:
        self.status = 0
        self.drv_feats = 0
        self.feats_locked = False
        self.activated = False
        self.df_sel = 0
        self.gf_sel = 0
        self.q_sel = 0
        self.irq_reg = 0
        self.cfg_msix_vec = VIRTIO_MSI_NO_VECTOR
        self.q_size = self.q_max if self.transport == "pci" else 0
        self.q_enabled = False
        self.q_resetting = False
        self.q_desc = 0
        self.q_drv = 0
        self.q_dev = 0
        self.q_msix_vec = VIRTIO_MSI_NO_VECTOR
        self.aq_live = False
        self.in_flight.clear()
        self.device_owned_slots.clear()
        self.total_bytes = 0
        self.suspend_transition = "none"
        self.deferred_cfg = False

    def _spawn_aq_if_absent(self) -> None:
        if self.aq_live:
            return
        self.aq_live = True
        self.aq_packed = ((self.drv_feats >> BIT_RING_PACKED) & 1) == 1
        self.aq_size = self.q_size
        self.aq_event_idx = ((self.drv_feats >> BIT_EVENT_IDX) & 1) == 1
        self.aq_indirect = ((self.drv_feats >> BIT_INDIRECT) & 1) == 1
        self.aq_in_order = ((self.drv_feats >> BIT_IN_ORDER) & 1) == 1
        self.aq_needs_reset = False
        self.s_next_avail = 0
        self.s_next_used = 0
        self.s_last_chk_used = 0
        self.p_av_idx = 0
        self.p_av_wrap = True
        self.p_us_idx = 0
        self.p_us_wrap = True
        self.p_last_chk_idx = 0
        self.p_last_chk_wrap = True
        self.completed_since_chk = 0
        self.in_flight = []
        self.device_owned_slots = []

    def _deliver_used_irq(self) -> bool:
        if self.transport == "pci":
            if self.msix_en:
                return self.q_msix_vec != VIRTIO_MSI_NO_VECTOR and self.q_msix_vec < self.msix_cnt
            self.irq_reg |= PCI_ISR_Q
            return True
        self.irq_reg |= MMIO_INT_USED
        return True

    def _latch_fault(self) -> bool:
        if self.aq_live:
            self.aq_needs_reset = True
        self.suspend_transition = "none"
        self.deferred_cfg = False
        fresh = (self.status & ST_NEEDS_RESET) == 0
        if not fresh:
            return False
        was_live = (self.status & ST_DRV_OK) != 0
        self.status |= ST_NEEDS_RESET
        if not was_live:
            return False
        if self.transport == "pci":
            if self.msix_en:
                return self.cfg_msix_vec != VIRTIO_MSI_NO_VECTOR and self.cfg_msix_vec < self.msix_cnt
            self.irq_reg |= PCI_ISR_CFG
            return True
        self.irq_reg |= MMIO_INT_CFG
        return True

    def _write_status(self, new_s: int) -> str:
        if new_s == 0:
            self._reset_all()
            return "OK"
        if new_s >= 256 or (new_s & ~ST_DEFINED) != 0:
            return "E:UNDEF_BITS"
        if not (self.status & ST_NEEDS_RESET) and (new_s & ST_NEEDS_RESET):
            return "E:DRIVER_WROTE_NEEDS_RESET"
        if (new_s & self.status) != self.status:
            return "E:CLEARED_BITS"
        if self.status & ST_FAILED:
            return "E:AFTER_FAILED"
        if new_s & ST_FAILED:
            if new_s == (self.status | ST_FAILED):
                self.status = new_s
                self.suspend_transition = "none"
                return "OK"
            return "E:BAD_TRANS"
        if self.status & ST_NEEDS_RESET:
            return "E:AFTER_NEEDS_RESET"
        if self.status == 0 and new_s == ST_ACK:
            self.status = new_s
            return "OK"
        if self.status == ST_ACK and new_s == (ST_ACK | ST_DRV):
            self.status = new_s
            return "OK"
        if self.status == (ST_ACK | ST_DRV) and new_s == (ST_ACK | ST_DRV | ST_FEAT_OK):
            allowed = entropy_allowed_feature_bits(self.transport, self.sriov_cap)
            off_ok = ((self.offered >> BIT_VERSION_1) & 1) == 1 and (self.offered & ~allowed) == 0
            acc_ok = (
                ((self.drv_feats >> BIT_VERSION_1) & 1) == 1
                and (self.drv_feats & ~self.offered) == 0
                and (self.drv_feats & ~allowed) == 0
            )
            if off_ok and acc_ok:
                self.status = new_s
                self.feats_locked = True
                return "OK"
            return "FOK_REJ"
        if self.status == (ST_ACK | ST_DRV | ST_FEAT_OK) and new_s == (
            ST_ACK | ST_DRV | ST_FEAT_OK | ST_DRV_OK
        ):
            self.status = new_s
            self.activated = True
            return "OK"
        st_drv_ok = ST_ACK | ST_DRV | ST_FEAT_OK | ST_DRV_OK
        st_suspending = st_drv_ok | ST_SUSPEND
        st_suspended = ST_ACK | ST_DRV | ST_FEAT_OK | ST_SUSPEND
        if self.status == st_drv_ok and new_s == st_suspending:
            if ((self.drv_feats >> BIT_SUSPEND) & 1) == 0:
                return "E:SUSPEND_UNNEGOTIATED"
            self.status = new_s
            self.suspend_transition = "suspending"
            return "OK"
        if self.status == st_suspended and new_s == st_suspending:
            if ((self.drv_feats >> BIT_SUSPEND) & 1) == 0:
                return "E:SUSPEND_UNNEGOTIATED"
            self.status = new_s
            self.suspend_transition = "resuming"
            return "OK"
        return "E:BAD_TRANS"

    def _ring_areas(self) -> List[Tuple[int, int]]:
        sz = self.aq_size
        if self.aq_packed:
            return [(self.q_desc, 16 * sz), (self.q_drv, 4), (self.q_dev, 4)]
        return [(self.q_desc, 16 * sz), (self.q_drv, 6 + 2 * sz), (self.q_dev, 6 + 8 * sz)]

    def _no_ring_or_self_alias(
        self,
        rd: List[Tuple[int, int]],
        wr: List[Tuple[int, int]],
        ind_reg: Optional[Tuple[int, int]],
    ) -> bool:
        rings = self._ring_areas()
        for r in rd + wr:
            if any(self._ov(r[0], r[1], ra, rl) for ra, rl in rings):
                return False
        if ind_reg is not None:
            if any(self._ov(ind_reg[0], ind_reg[1], ra, rl) for ra, rl in rings):
                return False
            if any(self._ov(ind_reg[0], ind_reg[1], r[0], r[1]) for r in rd + wr):
                return False
        # Writable self-aliasing & writable-vs-readable aliasing within chain
        for i, w1 in enumerate(wr):
            for w2 in wr[i + 1 :]:
                if self._ov(w1[0], w1[1], w2[0], w2[1]):
                    return False
            for r1 in rd:
                if self._ov(w1[0], w1[1], r1[0], r1[1]):
                    return False
        # Cross-request aliasing against active in-flight chains
        for req in self.in_flight:
            for w in wr:
                if any(self._ov(w[0], w[1], o[0], o[1]) for o in req.readable + req.writable):
                    return False
            for ow in req.writable:
                if any(self._ov(ow[0], ow[1], o[0], o[1]) for o in rd + wr):
                    return False
                if ind_reg is not None and self._ov(ow[0], ow[1], ind_reg[0], ind_reg[1]):
                    return False
        return True

    def _walk_split(
        self,
        head: int,
        direct: Dict[int, Tuple[int, int, int, int]],
        ind: Dict[int, Tuple[int, int, int, int]],
    ) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Optional[Tuple[int, int]]]]:
        if head >= self.aq_size or head not in direct:
            return None
        a0, l0, f0, _ = direct[head]
        if f0 & FL_INDIRECT:
            if (not self.aq_indirect) or (f0 & FL_NEXT) or (f0 & FL_WRITE):
                return None
            if l0 == 0 or (l0 % 16) != 0 or not self._in_ram(a0, l0):
                return None
            limit = l0 // 16
            cur, seen_w, tot, rd, wr = 0, False, 0, [], []
            for _ in range(limit + 1):
                if cur >= limit or cur not in ind:
                    return None
                ia, il, ifl, inxt = ind[cur]
                if (ifl & FL_INDIRECT) or (il > 0 and not self._in_ram(ia, il)):
                    return None
                is_w = (ifl & FL_WRITE) != 0
                if seen_w and not is_w:
                    return None
                if is_w:
                    seen_w = True
                    if il > 0:
                        wr.append((ia, il))
                else:
                    if il > 0:
                        rd.append((ia, il))
                tot += il
                if tot > MOD32:
                    return None
                if not (ifl & FL_NEXT):
                    return rd, wr, (a0, l0)
                cur = inxt
            return None

        cur, seen_w, tot, rd, wr = head, False, 0, [], []
        for _ in range(self.aq_size + 1):
            if cur >= self.aq_size or cur not in direct:
                return None
            da, dl, dfl, dnxt = direct[cur]
            if (dfl & FL_INDIRECT) or (dl > 0 and not self._in_ram(da, dl)):
                return None
            is_w = (dfl & FL_WRITE) != 0
            if seen_w and not is_w:
                return None
            if is_w:
                seen_w = True
                if dl > 0:
                    wr.append((da, dl))
            else:
                if dl > 0:
                    rd.append((da, dl))
            tot += dl
            if tot > MOD32:
                return None
            if not (dfl & FL_NEXT):
                return rd, wr, None
            cur = dnxt
        return None

    @staticmethod
    def _p_adv(idx: int, wrap: bool, delta: int, sz: int) -> Tuple[int, bool]:
        t = idx + delta
        return t % sz, (wrap if (t // sz) % 2 == 0 else not wrap)

    def _walk_packed(
        self,
        direct: Dict[int, Tuple[int, int, int, int]],
        ind: Dict[int, Tuple[int, int, int, int]],
    ) -> Tuple[
        str,
        Optional[Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], int, Optional[Tuple[int, int]]]],
    ]:
        ci, cw = self.p_av_idx, self.p_av_wrap
        if ci not in direct:
            return "IDLE", None
        a0, l0, bid0, f0 = direct[ci]
        if ((f0 & FL_AVAIL) != 0) != cw or ((f0 & FL_USED) != 0) == cw:
            return "IDLE", None
        if f0 & FL_INDIRECT:
            if (not self.aq_indirect) or (f0 & FL_NEXT) or (f0 & FL_WRITE):
                return "FAULT", None
            if l0 == 0 or (l0 % 16) != 0 or not self._in_ram(a0, l0):
                return "FAULT", None
            cnt = l0 // 16
            seen_w, tot, rd, wr = False, 0, [], []
            for k in range(cnt):
                if k not in ind:
                    return "FAULT", None
                ia, il, _ib, ifl = ind[k]
                if (ifl & (FL_INDIRECT | FL_NEXT)) or (il > 0 and not self._in_ram(ia, il)):
                    return "FAULT", None
                is_w = (ifl & FL_WRITE) != 0
                if seen_w and not is_w:
                    return "FAULT", None
                if is_w:
                    seen_w = True
                    if il > 0:
                        wr.append((ia, il))
                else:
                    if il > 0:
                        rd.append((ia, il))
                tot += il
                if tot > MOD32:
                    return "FAULT", None
            return "OK", (bid0, rd, wr, 1, (a0, l0))

        seen_w, tot, rd, wr, slots = False, 0, [], [], 0
        for _ in range(self.aq_size):
            if ci not in direct:
                return "FAULT", None
            da, dl, dbid, dfl = direct[ci]
            if dfl & FL_INDIRECT:
                return "FAULT", None
            if ((dfl & FL_AVAIL) != 0) != cw or ((dfl & FL_USED) != 0) == cw:
                return "FAULT", None
            if dl > 0 and not self._in_ram(da, dl):
                return "FAULT", None
            is_w = (dfl & FL_WRITE) != 0
            if seen_w and not is_w:
                return "FAULT", None
            if is_w:
                seen_w = True
                if dl > 0:
                    wr.append((da, dl))
            else:
                if dl > 0:
                    rd.append((da, dl))
            tot += dl
            if tot > MOD32:
                return "FAULT", None
            slots += 1
            ci, cw = self._p_adv(ci, cw, 1, self.aq_size)
            if not (dfl & FL_NEXT):
                return "OK", (dbid, rd, wr, slots, None)
        return "FAULT", None

    def _pop_split(self, q: int, av_idx: int, head: int, d_map, i_map) -> Tuple[str, Optional[int]]:
        if not self._live():
            return "D_BLOCKED_NOT_LIVE", None
        if q != ENTROPY_REQ_Q:
            return "D_INVALID", None
        if not self.q_enabled or self.q_resetting:
            return "D_BLOCKED_DISABLED", None
        if not self.aq_live or self.aq_packed:
            return "D_INVALID", None
        if self.aq_needs_reset:
            return "D_BLOCKED_NOT_LIVE", None
        pending = (av_idx - self.s_next_avail) & 0xFFFF
        if pending > self.aq_size:
            return f"D_QFAULT:C{int(self._latch_fault())}", None
        if pending == 0:
            return "D_IDLE", None
        if (
            head >= self.aq_size
            or len(self.in_flight) >= self.aq_size
            or any(r.req_id == head for r in self.in_flight)
        ):
            return f"D_QFAULT:C{int(self._latch_fault())}", None
        chain = self._walk_split(head, d_map, i_map)
        if chain is None:
            return f"D_QFAULT:C{int(self._latch_fault())}", None
        rd, wr, ind_reg = chain
        if not self._no_ring_or_self_alias(rd, wr, ind_reg):
            return f"D_QFAULT:C{int(self._latch_fault())}", None
        self.s_next_avail = (self.s_next_avail + 1) & 0xFFFF
        self.in_flight.append(PendingReq(head, rd, wr, 1))
        return f"D_POP_S:{head}:{sum(l for _, l in wr)}", head

    def _pop_packed(self, q: int, d_map, i_map) -> Tuple[str, Optional[int]]:
        if not self._live():
            return "D_BLOCKED_NOT_LIVE", None
        if q != ENTROPY_REQ_Q:
            return "D_INVALID", None
        if not self.q_enabled or self.q_resetting:
            return "D_BLOCKED_DISABLED", None
        if not self.aq_live or not self.aq_packed:
            return "D_INVALID", None
        if self.aq_needs_reset:
            return "D_BLOCKED_NOT_LIVE", None
        st, info = self._walk_packed(d_map, i_map)
        if st == "IDLE":
            return "D_IDLE", None
        if st == "FAULT" or info is None:
            return f"D_QFAULT:C{int(self._latch_fault())}", None
        bid, rd, wr, slots, ind_reg = info
        new_slots = [(self.p_av_idx + k) % self.aq_size for k in range(slots)]
        if (
            len(self.in_flight) >= self.aq_size
            or any(r.req_id == bid for r in self.in_flight)
            or any(s in self.device_owned_slots for s in new_slots)
            or not self._no_ring_or_self_alias(rd, wr, ind_reg)
        ):
            return f"D_QFAULT:C{int(self._latch_fault())}", None
        self.p_av_idx, self.p_av_wrap = self._p_adv(self.p_av_idx, self.p_av_wrap, slots, self.aq_size)
        self.device_owned_slots.extend(new_slots)
        self.in_flight.append(PendingReq(bid, rd, wr, slots, new_slots))
        return f"D_POP_P:{bid}:{sum(l for _, l in wr)}", bid

    def _complete_proto(self, q: int, packed: bool, req_id: int) -> Tuple[str, Optional[Tuple]]:
        if not self._can_drain():
            return "D_BLOCKED_NOT_LIVE", None
        if q != ENTROPY_REQ_Q:
            return "D_INVALID", None
        if not self.q_enabled or self.q_resetting:
            return "D_BLOCKED_DISABLED", None
        if not self.aq_live or self.aq_packed != packed:
            return "D_INVALID", None
        req = next((r for r in self.in_flight if r.req_id == req_id), None)
        if req is None:
            return f"D_QFAULT:C{int(self._latch_fault())}", None
        if self.aq_in_order and self.in_flight[0].req_id != req_id:
            return f"D_QFAULT:C{int(self._latch_fault())}", None
        if len(req.readable) > 0:
            return f"D_DFAULT:READABLE_FORBIDDEN:C{int(self._latch_fault())}", None
        w_cap = sum(l for _, l in req.writable)
        if w_cap == 0:
            return f"D_DFAULT:ZERO_WRITABLE_CAP:C{int(self._latch_fault())}", None
        n = min(w_cap, self.max_chunk) if self.max_chunk is not None else w_cap
        n = min(n, MOD32 - 1)
        if n == 0:
            return f"D_DFAULT:EMPTY_ENTROPY:C{int(self._latch_fault())}", None
        self.in_flight.remove(req)
        self.total_bytes += n
        if not packed:
            self.s_next_used = (self.s_next_used + 1) & 0xFFFF
            self.completed_since_chk += 1
            return f"D_COMP_S:{req_id}:{n}", (req_id, n)
        ui, uw = self.p_us_idx, self.p_us_wrap
        released = [(ui + k) % self.aq_size for k in range(req.slots)]
        self.device_owned_slots = [s for s in self.device_owned_slots if s not in released]
        self.p_us_idx, self.p_us_wrap = self._p_adv(ui, uw, req.slots, self.aq_size)
        self.completed_since_chk += req.slots
        return f"D_COMP_P:{req_id}:{n}:{ui}.{int(uw)}", (req_id, n, ui, uw)

    def _notify_split(self, q: int, av_fl: int, used_ev: int) -> Tuple[str, bool]:
        if not self._can_drain():
            return "D_BLOCKED_NOT_LIVE", False
        if q != ENTROPY_REQ_Q:
            return "D_INVALID", False
        if not self.q_enabled or self.q_resetting:
            return "D_BLOCKED_DISABLED", False
        if not self.aq_live or self.aq_packed:
            return "D_INVALID", False
        if (av_fl & ~1) != 0:
            return f"D_QFAULT:C{int(self._latch_fault())}", False
        if self.completed_since_chk == 0:
            sent = False
        elif self.aq_event_idx:
            sent = self.completed_since_chk >= MOD16 or (
                ((self.s_next_used - used_ev - 1) & 0xFFFF)
                < ((self.s_next_used - self.s_last_chk_used) & 0xFFFF)
            )
        else:
            sent = (av_fl & 1) == 0
        self.s_last_chk_used = self.s_next_used
        self.completed_since_chk = 0
        irq = self._deliver_used_irq() if sent else False
        return f"D_NOTIFY:{int(sent)}:{int(irq)}", irq

    def _notify_packed(self, q: int, mode: int, ev_i: int, ev_w: bool) -> Tuple[str, bool]:
        if not self._can_drain():
            return "D_BLOCKED_NOT_LIVE", False
        if q != ENTROPY_REQ_Q:
            return "D_INVALID", False
        if not self.q_enabled or self.q_resetting:
            return "D_BLOCKED_DISABLED", False
        if not self.aq_live or not self.aq_packed:
            return "D_INVALID", False
        if mode == 3 or (mode == 2 and (not self.aq_event_idx or ev_i >= self.aq_size)):
            return f"D_QFAULT:C{int(self._latch_fault())}", False
        if self.completed_since_chk == 0:
            sent = False
        elif mode == 0:
            sent = True
        elif mode == 1:
            sent = False
        elif mode == 2 and self.aq_event_idx:
            if self.completed_since_chk >= 2 * self.aq_size:
                sent = True
            else:
                if self.p_last_chk_wrap == ev_w:
                    dist = (
                        ev_i - self.p_last_chk_idx
                        if ev_i >= self.p_last_chk_idx
                        else 2 * self.aq_size - (self.p_last_chk_idx - ev_i)
                    )
                else:
                    dist = self.aq_size - self.p_last_chk_idx + ev_i
                sent = dist < self.completed_since_chk
        else:
            sent = True
        self.p_last_chk_idx, self.p_last_chk_wrap = self.p_us_idx, self.p_us_wrap
        self.completed_since_chk = 0
        irq = self._deliver_used_irq() if sent else False
        return f"D_NOTIFY:{int(sent)}:{int(irq)}", irq

    def _efill(self, req_id: int, payload: bytes, rep_len: int) -> str:
        if not self._can_drain():
            return "EF_BLOCKED_NOT_LIVE"
        if not self.q_enabled or self.q_resetting:
            return "EF_BLOCKED_DISABLED"
        if not self.aq_live:
            return "EF_INVALID"
        req = next((r for r in self.in_flight if r.req_id == req_id), None)
        if req is None:
            return f"EF_QFAULT:C{int(self._latch_fault())}"
        if self.aq_in_order and self.in_flight[0].req_id != req_id:
            return f"EF_QFAULT:C{int(self._latch_fault())}"
        w_cap = sum(l for _, l in req.writable)
        if len(req.readable) > 0:
            err = "READABLE_FORBIDDEN"
        elif w_cap == 0:
            err = "ZERO_WRITABLE_CAP"
        elif len(payload) == 0:
            err = "EMPTY_ENTROPY"
        elif rep_len == 0:
            err = "ZERO_USED_LEN"
        elif rep_len > w_cap or len(payload) > w_cap:
            err = "USED_LEN_GT_CAP"
        elif rep_len >= MOD32 or len(payload) >= MOD32:
            err = "USED_LEN_OVERFLOW32"
        elif rep_len != len(payload):
            err = "USED_LEN_NE_WRITTEN"
        else:
            err = None
        if err is not None:
            return f"EF_FAULT:{err}:C{int(self._latch_fault())}"
        self.in_flight.remove(req)
        self.total_bytes += rep_len
        if not self.aq_packed:
            self.s_next_used = (self.s_next_used + 1) & 0xFFFF
            self.completed_since_chk += 1
            return f"EF_COMP_S:{req_id}:{rep_len}"
        ui, uw = self.p_us_idx, self.p_us_wrap
        released = [(ui + k) % self.aq_size for k in range(req.slots)]
        self.device_owned_slots = [s for s in self.device_owned_slots if s not in released]
        self.p_us_idx, self.p_us_wrap = self._p_adv(ui, uw, req.slots, self.aq_size)
        self.completed_since_chk += req.slots
        return f"EF_COMP_P:{req_id}:{rep_len}:{ui}.{int(uw)}"

    def apply_step(self, tok: str) -> None:
        sp = tok.split(":")
        op = sp[0]

        def p_int(s: str) -> int:
            return int(s, 16) if s.startswith(("0x", "0X")) else int(s, 10)

        def p_split_map(s: str) -> Dict[int, Tuple[int, int, int, int]]:
            if s in ("-", "NONE", ""):
                return {}
            out = {}
            for item in s.split("+"):
                i, a, l, fl, nx = (p_int(x) for x in item.split(","))
                out[i] = (a, l, fl, nx)
            return out

        def p_packed_map(s: str) -> Dict[int, Tuple[int, int, int, int]]:
            if s in ("-", "NONE", ""):
                return {}
            out = {}
            for item in s.split("+"):
                i, a, l, bid, fl = (p_int(x) for x in item.split(","))
                out[i] = (a, l, bid, fl)
            return out

        if op == "EPOP_S":
            q, av, hd, a, l, fl = (p_int(x) for x in sp[1:])
            tag, _ = self._pop_split(q, av, hd, {hd: (a, l, fl, 0)}, {})
            self.trace_tags.append(tag)
        elif op == "EPOP_SM":
            q, av, hd = p_int(sp[1]), p_int(sp[2]), p_int(sp[3])
            tag, _ = self._pop_split(q, av, hd, p_split_map(sp[4]), p_split_map(sp[5]))
            self.trace_tags.append(tag)
        elif op == "EPOP_P":
            q, idx, a, l, bid, fl = (p_int(x) for x in sp[1:])
            tag, _ = self._pop_packed(q, {idx: (a, l, bid, fl)}, {})
            self.trace_tags.append(tag)
        elif op == "EPOP_PM":
            q = p_int(sp[1])
            tag, _ = self._pop_packed(q, p_packed_map(sp[2]), p_packed_map(sp[3]))
            self.trace_tags.append(tag)
        elif op == "ECOMP_S":
            tag, _ = self._complete_proto(p_int(sp[1]), False, p_int(sp[2]))
            self.trace_tags.append(tag)
        elif op == "ECOMP_P":
            tag, _ = self._complete_proto(p_int(sp[1]), True, p_int(sp[2]))
            self.trace_tags.append(tag)
        elif op == "ENOTIFY_S":
            tag, _ = self._notify_split(p_int(sp[1]), p_int(sp[2]), p_int(sp[3]))
            self.trace_tags.append(tag)
        elif op == "ENOTIFY_P":
            tag, _ = self._notify_packed(p_int(sp[1]), int(sp[2]), p_int(sp[3]), sp[4] == "1")
            self.trace_tags.append(tag)
        elif op == "ESERVE_S":
            q, av, hd, a, l, fl, av_fl, ue = (p_int(x) for x in sp[1:])
            ptag, phd = self._pop_split(q, av, hd, {hd: (a, l, fl, 0)}, {})
            if phd is None:
                self.trace_tags.append(ptag)
            else:
                ctag, comp = self._complete_proto(q, False, phd)
                if comp is None:
                    self.trace_tags.append(ctag)
                else:
                    ntag, irq = self._notify_split(q, av_fl, ue)
                    self.trace_tags.append(
                        ntag if ntag.startswith("D_QFAULT") else f"D_SERVE_S:{comp[0]}:{comp[1]}:{int(irq)}"
                    )
        elif op == "ESERVE_P":
            q, idx, a, l, bid, fl = (p_int(x) for x in sp[1:7])
            mode, ev_i, ev_w = int(sp[7]), p_int(sp[8]), sp[9] == "1"
            ptag, pbid = self._pop_packed(q, {idx: (a, l, bid, fl)}, {})
            if pbid is None:
                self.trace_tags.append(ptag)
            else:
                ctag, comp = self._complete_proto(q, True, pbid)
                if comp is None:
                    self.trace_tags.append(ctag)
                else:
                    ntag, irq = self._notify_packed(q, mode, ev_i, ev_w)
                    self.trace_tags.append(
                        ntag
                        if ntag.startswith("D_QFAULT")
                        else f"D_SERVE_P:{comp[0]}:{comp[1]}:{comp[2]}.{int(comp[3])}:{int(irq)}"
                    )
        elif op == "EFILL":
            payload = b"" if sp[2] in ("-", "NONE", "") else bytes.fromhex(sp[2])
            self.trace_tags.append(self._efill(p_int(sp[1]), payload, p_int(sp[3])))
        elif op == "CQR":
            q = p_int(sp[1])
            if not self._can_reset_q_status():
                self.trace_tags.append("E:QCFG_DISALLOWED")
            elif q != 0 or not self.q_resetting:
                self.trace_tags.append("E:BAD_QSEL")
            else:
                self.q_size = self.q_max if self.transport == "pci" else 0
                self.q_enabled = False
                self.q_resetting = False
                self.q_desc = self.q_drv = self.q_dev = 0
                self.aq_live = False
                self.in_flight.clear()
                self.device_owned_slots.clear()
                self.trace_tags.append("OK")
        elif op == "CS":
            ok_flag = sp[1] == "1"
            st_suspending = ST_ACK | ST_DRV | ST_FEAT_OK | ST_DRV_OK | ST_SUSPEND
            if self.suspend_transition != "suspending" or self.status != st_suspending:
                self.trace_tags.append("E:SUSPEND_NOT_PENDING")
            elif ok_flag:
                if self.aq_live and (len(self.in_flight) > 0 or self.completed_since_chk > 0):
                    self.trace_tags.append("E:SUSPEND_DRAIN_INCOMPLETE")
                else:
                    self.status = (self.status & ~ST_DRV_OK) | ST_SUSPEND
                    self.suspend_transition = "none"
                    self.trace_tags.append("OK")
            else:
                self.suspend_transition = "none"
                self._latch_fault()
                self.trace_tags.append("OK")
        elif op == "CR":
            ok_flag = sp[1] == "1"
            st_suspending = ST_ACK | ST_DRV | ST_FEAT_OK | ST_DRV_OK | ST_SUSPEND
            if self.suspend_transition != "resuming" or self.status != st_suspending:
                self.trace_tags.append("E:SUSPEND_NOT_PENDING")
            elif ok_flag:
                self.status = (self.status & ~ST_SUSPEND) | ST_DRV_OK
                self.suspend_transition = "none"
                if self.deferred_cfg:
                    self.deferred_cfg = False
                    if self.transport == "pci":
                        if not self.msix_en:
                            self.irq_reg |= PCI_ISR_CFG
                    else:
                        self.irq_reg |= MMIO_INT_CFG
                self.trace_tags.append("OK")
            else:
                self.suspend_transition = "none"
                self._latch_fault()
                self.trace_tags.append("OK")
        elif op == "NR":
            self._latch_fault()
            self.trace_tags.append("OK")
        elif op == "UC":
            # §2.5, §5.4.4: 0-byte config space forbids all device config updates (including 0-byte UC:0:-)
            self.trace_tags.append("E:CFG_OOB")
        elif self.transport == "pci":
            self._step_pci_reg(op, sp)
        else:
            self._step_mmio_reg(op, sp)

    def _run_doorbell_kick(self, raw_val: int) -> str:
        nd = ((self.drv_feats >> BIT_NOTIFICATION_DATA) & 1) == 1
        if not self.aq_live:
            return "OK:KINVALID"
        if not self.aq_packed:
            if nd:
                av_i = (raw_val >> 16) & 0xFFFF
                if ((av_i - self.s_next_avail) & 0xFFFF) > self.aq_size:
                    return f"OK:KFAULT:C{int(self._latch_fault())}"
            return "OK"
        if nd:
            noff = (raw_val >> 16) & 0x7FFF
            nwrap = ((raw_val >> 31) & 1) == 1
            if noff >= self.aq_size:
                return f"OK:KFAULT:C{int(self._latch_fault())}"
            if self.p_us_wrap == nwrap:
                dist = (
                    noff - self.p_us_idx
                    if noff >= self.p_us_idx
                    else 2 * self.aq_size - (self.p_us_idx - noff)
                )
            else:
                dist = self.aq_size - self.p_us_idx + noff
            if dist > self.aq_size:
                return f"OK:KFAULT:C{int(self._latch_fault())}"
        return "OK"

    def _step_pci_reg(self, op: str, sp: List[str]) -> None:
        p_int = lambda s: int(s, 16) if s.startswith(("0x", "0X")) else int(s, 10)
        if op == "ISR":
            v = self.irq_reg
            self.irq_reg = 0
            self.trace_tags.append(f"R:{v}")
        elif op == "N":
            w, raw_val = p_int(sp[1]), p_int(sp[2])
            if not self._live():
                self.trace_tags.append("E:NOTIFY_BEFORE_DRIVER_OK")
            else:
                nd = ((self.drv_feats >> BIT_NOTIFICATION_DATA) & 1) == 1
                exp_w = 4 if nd else 2
                if w != exp_w:
                    self.trace_tags.append("E:NOTIFY_WIDTH_MISMATCH")
                else:
                    vq_id = raw_val & 0xFFFF
                    if vq_id != 0 or not self.q_enabled or self.q_resetting:
                        self.trace_tags.append("E:NOTIFY_INACTIVE_Q")
                    else:
                        self.trace_tags.append(self._run_doorbell_kick(raw_val))
        elif op == "RDC":
            self.trace_tags.append("E:CFG_OOB")
        elif op == "WDC":
            if (
                (self.status & ST_FEAT_OK) == 0
                or (self.status & (ST_SUSPEND | ST_FAILED | ST_NEEDS_RESET)) != 0
            ):
                self.trace_tags.append("E:CFG_DISALLOWED")
            else:
                self.trace_tags.append("E:CFG_OOB")
        elif op == "RC":
            off, w = p_int(sp[1]), p_int(sp[2])
            if off == PCI_OFF_NUMQ and w == 2:
                self.trace_tags.append(f"R:{ENTROPY_QUEUES}")
            elif off == PCI_OFF_STATUS and w == 1:
                self.trace_tags.append(f"R:{self.status}")
            elif off == PCI_OFF_QSIZE and w == 2:
                self.trace_tags.append(f"R:{self.q_size if self.q_sel == 0 else 0}")
            elif off == PCI_OFF_QENABLE and w == 2:
                self.trace_tags.append(f"R:{int(self.q_sel == 0 and self.q_enabled)}")
            elif off == PCI_OFF_QRESET and w == 2:
                if ((self.drv_feats >> BIT_RING_RESET) & 1) == 1 and self.feats_locked:
                    self.trace_tags.append(f"R:{int(self.q_sel == 0 and self.q_resetting)}")
                else:
                    self.trace_tags.append("E:INVALID_ACCESS")
            else:
                self.trace_tags.append("E:INVALID_ACCESS")
        elif op == "WC":
            off, w, val = p_int(sp[1]), p_int(sp[2]), p_int(sp[3])
            if off == PCI_OFF_DFSEL and w == 4:
                if self.status & ST_SUSPEND:
                    self.trace_tags.append("E:CFG_DISALLOWED")
                else:
                    self.df_sel = val % MOD32
                    self.trace_tags.append("OK")
            elif off == PCI_OFF_GFSEL and w == 4:
                if self.status & ST_SUSPEND:
                    self.trace_tags.append("E:CFG_DISALLOWED")
                else:
                    self.gf_sel = val % MOD32
                    self.trace_tags.append("OK")
            elif off == PCI_OFF_GF and w == 4:
                if self.feats_locked or (self.status & ST_DRV) == 0 or (self.status & ST_SUSPEND) != 0:
                    self.trace_tags.append("E:FEAT_WRITE_DISALLOWED")
                else:
                    if self.gf_sel < 4:
                        sh = self.gf_sel * 32
                        self.drv_feats = (self.drv_feats & ~((MOD32 - 1) << sh)) | (
                            (val % MOD32) << sh
                        )
                    self.trace_tags.append("OK")
            elif off == PCI_OFF_MSIX_CFG and w == 2:
                if self.status & ST_SUSPEND:
                    self.trace_tags.append("E:CFG_DISALLOWED")
                else:
                    v16 = val % MOD16
                    self.cfg_msix_vec = v16 if (self.msix_en and v16 < self.msix_cnt) else VIRTIO_MSI_NO_VECTOR
                    self.trace_tags.append("OK")
            elif off == PCI_OFF_STATUS and w == 1:
                self.trace_tags.append(self._write_status(val))
            elif off == PCI_OFF_QSEL and w == 2:
                if self.status & ST_SUSPEND:
                    self.trace_tags.append("E:CFG_DISALLOWED")
                else:
                    self.q_sel = val % MOD16
                    self.trace_tags.append("OK")
            elif off == PCI_OFF_QSIZE and w == 2:
                packed = ((self.drv_feats >> BIT_RING_PACKED) & 1) == 1
                if self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                elif not self._can_qcfg():
                    self.trace_tags.append("E:QCFG_DISALLOWED")
                elif self.q_enabled:
                    self.trace_tags.append("E:Q_ALREADY_ENABLED")
                elif val == 0 or val > self.q_max or (not packed and (val & (val - 1)) != 0):
                    self.trace_tags.append("E:BAD_QSIZE")
                else:
                    self.q_size = val
                    self.trace_tags.append("OK")
            elif off == PCI_OFF_QMSIX and w == 2:
                v16 = val % MOD16
                if self.status & ST_SUSPEND:
                    self.trace_tags.append("E:CFG_DISALLOWED")
                elif self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                else:
                    self.q_msix_vec = v16 if (self.msix_en and v16 < self.msix_cnt) else VIRTIO_MSI_NO_VECTOR
                    self.trace_tags.append("OK")
            elif off == PCI_OFF_QENABLE and w == 2:
                if val == 0:
                    self.trace_tags.append("E:QENABLE_ZERO_FORBIDDEN")
                elif val != 1:
                    self.trace_tags.append("E:BAD_QENABLE_VAL")
                elif self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                elif self.q_enabled:
                    self.trace_tags.append("E:Q_ALREADY_ENABLED")
                elif not self._can_qcfg():
                    self.trace_tags.append("E:QCFG_DISALLOWED")
                elif not self._ring_wf():
                    self.trace_tags.append("E:BAD_QLAYOUT")
                else:
                    self.q_enabled = True
                    self._spawn_aq_if_absent()
                    self.trace_tags.append("OK")
            elif off in (PCI_OFF_DESCLO, PCI_OFF_DESCHI, PCI_OFF_DRVLO, PCI_OFF_DRVHI, PCI_OFF_DEVLO, PCI_OFF_DEVHI) and w == 4:
                if self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                elif not self._can_qcfg():
                    self.trace_tags.append("E:QCFG_DISALLOWED")
                elif self.q_enabled:
                    self.trace_tags.append("E:Q_ALREADY_ENABLED")
                else:
                    w32 = val % MOD32
                    if off == PCI_OFF_DESCLO:
                        self.q_desc = (self.q_desc & ~0xFFFFFFFF) | w32
                    elif off == PCI_OFF_DESCHI:
                        self.q_desc = (self.q_desc & 0xFFFFFFFF) | (w32 << 32)
                    elif off == PCI_OFF_DRVLO:
                        self.q_drv = (self.q_drv & ~0xFFFFFFFF) | w32
                    elif off == PCI_OFF_DRVHI:
                        self.q_drv = (self.q_drv & 0xFFFFFFFF) | (w32 << 32)
                    elif off == PCI_OFF_DEVLO:
                        self.q_dev = (self.q_dev & ~0xFFFFFFFF) | w32
                    else:
                        self.q_dev = (self.q_dev & 0xFFFFFFFF) | (w32 << 32)
                    self.trace_tags.append("OK")
            elif off == PCI_OFF_QRESET and w == 2:
                if ((self.drv_feats >> BIT_RING_RESET) & 1) == 0 or not self.feats_locked:
                    self.trace_tags.append("E:RING_RESET_UNNEGOTIATED")
                elif val != 1:
                    self.trace_tags.append("E:BAD_QRESET_VAL")
                elif not self._can_reset_q_status():
                    self.trace_tags.append("E:QCFG_DISALLOWED")
                elif self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                else:
                    self.q_resetting = True
                    self.q_enabled = False
                    self.trace_tags.append("OK")
            else:
                self.trace_tags.append("E:INVALID_ACCESS")

    def _step_mmio_reg(self, op: str, sp: List[str]) -> None:
        p_int = lambda s: int(s, 16) if s.startswith(("0x", "0X")) else int(s, 10)
        if op == "R":
            off, w = p_int(sp[1]), p_int(sp[2])
            if off >= 0x100:
                self.trace_tags.append("E:CFG_OOB")
            elif w != 4 or off % 4 != 0:
                self.trace_tags.append("E:BAD_WIDTH_OR_ALIGN")
            elif off == MMIO_OFF_MAGIC:
                self.trace_tags.append(f"R:{MMIO_MAGIC}")
            elif off == MMIO_OFF_VERSION:
                self.trace_tags.append(f"R:{MMIO_VERSION}")
            elif off == MMIO_OFF_DEVID:
                self.trace_tags.append(f"R:{ENTROPY_DEV_ID}")
            elif off == MMIO_OFF_VENDOR:
                self.trace_tags.append(f"R:{self.vendor_id}")
            elif off == MMIO_OFF_QMAX:
                self.trace_tags.append(f"R:{self.q_max if self.q_sel == 0 else 0}")
            elif off == MMIO_OFF_QREADY:
                self.trace_tags.append(f"R:{int(self.q_sel == 0 and self.q_enabled)}")
            elif off == MMIO_OFF_INTSTAT:
                self.trace_tags.append(f"R:{self.irq_reg}")
            elif off == MMIO_OFF_STATUS:
                self.trace_tags.append(f"R:{self.status}")
            elif off == MMIO_OFF_QRESET:
                if ((self.drv_feats >> BIT_RING_RESET) & 1) == 1 and self.feats_locked:
                    self.trace_tags.append(f"R:{int(self.q_sel == 0 and self.q_resetting)}")
                else:
                    self.trace_tags.append("E:RING_RESET_UNNEGOTIATED")
            elif off == MMIO_OFF_CFGGEN:
                self.trace_tags.append("R:0")
            else:
                self.trace_tags.append("E:UNKNOWN_REG")
        elif op == "W":
            off, w, val = p_int(sp[1]), p_int(sp[2]), p_int(sp[3])
            if off >= 0x100:
                if (
                    (self.status & ST_FEAT_OK) == 0
                    or (self.status & (ST_SUSPEND | ST_FAILED | ST_NEEDS_RESET)) != 0
                ):
                    self.trace_tags.append("E:CFG_DISALLOWED")
                else:
                    self.trace_tags.append("E:CFG_OOB")
            elif w != 4 or off % 4 != 0:
                self.trace_tags.append("E:BAD_WIDTH_OR_ALIGN")
            elif off == MMIO_OFF_DFSEL:
                if self.status & ST_SUSPEND:
                    self.trace_tags.append("E:CFG_DISALLOWED")
                else:
                    self.df_sel = val % MOD32
                    self.trace_tags.append("OK")
            elif off == MMIO_OFF_GFSEL:
                if self.status & ST_SUSPEND:
                    self.trace_tags.append("E:CFG_DISALLOWED")
                else:
                    self.gf_sel = val % MOD32
                    self.trace_tags.append("OK")
            elif off == MMIO_OFF_GF:
                if self.feats_locked or (self.status & ST_DRV) == 0 or (self.status & ST_SUSPEND) != 0:
                    self.trace_tags.append("E:FEAT_WRITE_DISALLOWED")
                else:
                    if self.gf_sel < 4:
                        sh = self.gf_sel * 32
                        self.drv_feats = (self.drv_feats & ~((MOD32 - 1) << sh)) | (
                            (val % MOD32) << sh
                        )
                    self.trace_tags.append("OK")
            elif off == MMIO_OFF_QSEL:
                if self.status & ST_SUSPEND:
                    self.trace_tags.append("E:CFG_DISALLOWED")
                else:
                    self.q_sel = val % MOD32
                    self.trace_tags.append("OK")
            elif off == MMIO_OFF_QSIZE:
                v32 = val % MOD32
                packed = ((self.drv_feats >> BIT_RING_PACKED) & 1) == 1
                if self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                elif not self._can_qcfg():
                    self.trace_tags.append("E:QCFG_DISALLOWED")
                elif self.q_enabled:
                    self.trace_tags.append("E:Q_ALREADY_READY")
                elif v32 == 0 or v32 > self.q_max or (not packed and (v32 & (v32 - 1)) != 0):
                    self.trace_tags.append("E:BAD_QSIZE")
                else:
                    self.q_size = v32
                    self.trace_tags.append("OK")
            elif off == MMIO_OFF_QREADY:
                v32 = val % MOD32
                if self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                elif v32 == 0:
                    if (
                        self.q_max == 0
                        or self.q_resetting
                        or (self.status & ST_FEAT_OK) == 0
                        or (self.status & (ST_SUSPEND | ST_FAILED | ST_NEEDS_RESET)) != 0
                    ):
                        self.trace_tags.append("E:QCFG_DISALLOWED")
                    else:
                        self.q_enabled = False
                        self.trace_tags.append("OK")
                elif v32 != 1:
                    self.trace_tags.append("E:BAD_QREADY_VAL")
                elif not self._can_qcfg():
                    self.trace_tags.append("E:QCFG_DISALLOWED")
                elif self.q_enabled:
                    self.trace_tags.append("E:Q_ALREADY_READY")
                elif not self._ring_wf():
                    self.trace_tags.append("E:BAD_QLAYOUT")
                else:
                    self.q_enabled = True
                    self._spawn_aq_if_absent()
                    self.trace_tags.append("OK")
            elif off == MMIO_OFF_QNOTIFY:
                v32 = val % MOD32
                if not self._live():
                    self.trace_tags.append("E:NOTIFY_BEFORE_DRIVER_OK")
                else:
                    nd = ((self.drv_feats >> BIT_NOTIFICATION_DATA) & 1) == 1
                    q_idx = (v32 & 0xFFFF) if nd else v32
                    if q_idx != 0 or not self.q_enabled or self.q_resetting:
                        self.trace_tags.append("E:NOTIFY_INACTIVE_Q")
                    else:
                        self.trace_tags.append(self._run_doorbell_kick(v32))
            elif off == MMIO_OFF_INTACK:
                v32 = val % MOD32
                if (v32 & ~3) != 0:
                    self.trace_tags.append("E:BAD_INT_ACK")
                else:
                    self.irq_reg &= ~v32
                    self.trace_tags.append("OK")
            elif off == MMIO_OFF_STATUS:
                self.trace_tags.append(self._write_status(val % MOD32))
            elif off in (MMIO_OFF_DESCLO, MMIO_OFF_DESCHI, MMIO_OFF_DRVLO, MMIO_OFF_DRVHI, MMIO_OFF_DEVLO, MMIO_OFF_DEVHI):
                if self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                elif not self._can_qcfg():
                    self.trace_tags.append("E:QCFG_DISALLOWED")
                elif self.q_enabled:
                    self.trace_tags.append("E:Q_ALREADY_READY")
                else:
                    w32 = val % MOD32
                    if off == MMIO_OFF_DESCLO:
                        self.q_desc = (self.q_desc & ~0xFFFFFFFF) | w32
                    elif off == MMIO_OFF_DESCHI:
                        self.q_desc = (self.q_desc & 0xFFFFFFFF) | (w32 << 32)
                    elif off == MMIO_OFF_DRVLO:
                        self.q_drv = (self.q_drv & ~0xFFFFFFFF) | w32
                    elif off == MMIO_OFF_DRVHI:
                        self.q_drv = (self.q_drv & 0xFFFFFFFF) | (w32 << 32)
                    elif off == MMIO_OFF_DEVLO:
                        self.q_dev = (self.q_dev & ~0xFFFFFFFF) | w32
                    else:
                        self.q_dev = (self.q_dev & 0xFFFFFFFF) | (w32 << 32)
                    self.trace_tags.append("OK")
            elif off == MMIO_OFF_QRESET:
                v32 = val % MOD32
                if ((self.drv_feats >> BIT_RING_RESET) & 1) == 0 or not self.feats_locked:
                    self.trace_tags.append("E:RING_RESET_UNNEGOTIATED")
                elif v32 != 1:
                    self.trace_tags.append("E:BAD_QRESET_VAL")
                elif not self._can_reset_q_status():
                    self.trace_tags.append("E:QCFG_DISALLOWED")
                elif self.q_sel != 0:
                    self.trace_tags.append("E:BAD_QSEL")
                else:
                    self.q_resetting = True
                    self.q_enabled = False
                    self.trace_tags.append("OK")
            else:
                self.trace_tags.append("E:UNKNOWN_REG")

    def summary(self) -> str:
        exp_gen = (self.cfg_gen % 256) if self.transport == "pci" else (self.cfg_gen % MOD32)
        tags = ",".join(self.trace_tags) if self.trace_tags else "-"
        return (
            f"RES|{self.status}|{hex(self.drv_feats)}|{int(self.feats_locked)}"
            f"|{int(self.activated)}|{self.irq_reg}|{exp_gen}|{len(self.in_flight)}|{self.total_bytes}|{tags}"
        )


def build_init_steps(
    transport: str,
    feats: int,
    q_size: int,
    is_packed: bool,
    msix_en: bool,
    desc_base: int = 0x1000,
) -> List[str]:
    drv_base = desc_base + 0x1000
    dev_base = drv_base + (0x10 if is_packed else 0x1000)
    w0 = feats & 0xFFFFFFFF
    w1 = (feats >> 32) & 0xFFFFFFFF
    steps: List[str] = []
    if transport == "pci":
        steps += ["RC:0x12:2", "WC:0x14:1:1", "WC:0x14:1:3"]
        if w0:
            steps += ["WC:0x08:4:0", f"WC:0x0C:4:{hex(w0)}"]
        steps += ["WC:0x08:4:1", f"WC:0x0C:4:{hex(w1)}", "WC:0x14:1:11"]
        if msix_en:
            steps += ["WC:0x10:2:0", "WC:0x1A:2:1"]
        steps += [
            f"WC:0x18:2:{q_size}",
            f"WC:0x20:4:{hex(desc_base)}",
            f"WC:0x28:4:{hex(drv_base)}",
            f"WC:0x30:4:{hex(dev_base)}",
            "WC:0x1C:2:1",
            "WC:0x14:1:15",
        ]
    else:
        steps += ["R:0x08:4", "W:0x70:4:1", "W:0x70:4:3"]
        if w0:
            steps += ["W:0x24:4:0", f"W:0x20:4:{hex(w0)}"]
        steps += ["W:0x24:4:1", f"W:0x20:4:{hex(w1)}", "W:0x70:4:11"]
        steps += [
            f"W:0x38:4:{q_size}",
            f"W:0x80:4:{hex(desc_base)}",
            f"W:0x90:4:{hex(drv_base)}",
            f"W:0xA0:4:{hex(dev_base)}",
            "W:0x44:4:1",
            "W:0x70:4:15",
        ]
    return steps


def generate_random_trace(
    rng: random.Random, transport: str, is_packed: bool
) -> Tuple[str, str]:
    q_max = 16
    q_size = rng.choice([3, 5, 6, 7, 10, 12] if is_packed else [4, 8, 16])
    use_indirect = rng.random() < 0.45
    use_event_idx = rng.random() < 0.5
    use_in_order = rng.random() < 0.4
    use_ring_reset = rng.random() < 0.5
    msix_en = (transport == "pci") and (rng.random() < 0.35)
    msix_cnt = rng.choice([2, 4, 8]) if msix_en else 0
    max_chunk = rng.choice([None, None, 1, 4, 8, 16])
    vendor_id = rng.choice([0, 0x1AF4, 0x12345678]) if transport == "mmio" else 0

    offered = 1 << BIT_VERSION_1
    if is_packed:
        offered |= 1 << BIT_RING_PACKED
    if use_indirect:
        offered |= 1 << BIT_INDIRECT
    if use_event_idx:
        offered |= 1 << BIT_EVENT_IDX
    if use_in_order:
        offered |= 1 << BIT_IN_ORDER
    if use_ring_reset:
        offered |= 1 << BIT_RING_RESET

    ram = [(0, 0x1000000)]
    sim = SimEntropyDevice(
        transport=transport,
        offered=offered,
        q_max=q_max,
        ram=ram,
        msix_en=msix_en,
        msix_cnt=msix_cnt,
        sriov_cap=False,
        vendor_id=vendor_id,
        max_chunk=max_chunk,
    )

    steps = build_init_steps(transport, offered, q_size, is_packed, msix_en)
    # Occasional 0-byte config space probe and queue-1 rejection probe
    if rng.random() < 0.4:
        if transport == "pci":
            steps.append(rng.choice(["RDC:0:1", "RDC:0:4", "WDC:0:4:0x1234"]))
        else:
            steps.append(rng.choice(["R:0x100:4", "W:0x100:4:0x1234"]))
    if rng.random() < 0.25:
        if is_packed:
            steps.append("EPOP_P:1:0:0x20000:8:1:0x82")
        else:
            steps.append("EPOP_S:1:1:0:0x20000:8:2")

    for s in steps:
        sim.apply_step(s)

    n_ops = rng.randint(6, 14)
    next_bid = 1
    next_s_head = 0
    next_s_av = 1
    next_buf_slot = 0

    def alloc_buf_base() -> int:
        nonlocal next_buf_slot
        base = 0x20000 + next_buf_slot * 0x4000
        next_buf_slot += 1
        return base

    for _ in range(n_ops):
        if not sim._live():
            # Occasionally test halted rejection or full Status=0 reset recovery
            if rng.random() < 0.5:
                st = (
                    "EPOP_P:0:0:0x20000:8:99:0x82"
                    if is_packed
                    else f"EPOP_S:0:{next_s_av}:0:0x20000:8:2"
                )
                steps.append(st)
                sim.apply_step(st)
            if rng.random() < 0.55:
                rst = "WC:0x14:1:0" if transport == "pci" else "W:0x70:4:0"
                steps.append(rst)
                sim.apply_step(rst)
                reinit = build_init_steps(transport, offered, q_size, is_packed, msix_en)
                for s in reinit:
                    steps.append(s)
                    sim.apply_step(s)
                next_s_head = 0
                next_s_av = 1
            continue

        choice = rng.random()
        if not is_packed:
            # Split requestq operations
            if choice < 0.30 and len(sim.in_flight) < min(3, q_size - 1):
                hd = next_s_head % q_size
                next_s_head += 1
                av = next_s_av & 0xFFFF
                next_s_av = (next_s_av + 1) & 0xFFFF
                buf_base = alloc_buf_base()
                if use_indirect and rng.random() < 0.4:
                    n_d = rng.randint(1, 3)
                    ind_addr = buf_base + 0x3000
                    ind_parts = []
                    for j in range(n_d):
                        fl = FL_WRITE | (FL_NEXT if j + 1 < n_d else 0)
                        nxt = j + 1 if j + 1 < n_d else 0
                        ind_parts.append(f"{j},{hex(buf_base + j * 0x400)},{rng.randint(1, 16)},{fl},{nxt}")
                    tok = f"EPOP_SM:0:{av}:{hd}:{hd},{hex(ind_addr)},{16 * n_d},{FL_INDIRECT},0:{'+'.join(ind_parts)}"
                elif rng.random() < 0.35:
                    n_d = rng.randint(2, min(3, q_size))
                    dir_parts = []
                    for j in range(n_d):
                        idx = (hd + j) % q_size
                        nxt = (hd + j + 1) % q_size if j + 1 < n_d else 0
                        fl = FL_WRITE | (FL_NEXT if j + 1 < n_d else 0)
                        dir_parts.append(f"{idx},{hex(buf_base + j * 0x400)},{rng.randint(1, 16)},{fl},{nxt}")
                    tok = f"EPOP_SM:0:{av}:{hd}:{'+'.join(dir_parts)}:-"
                else:
                    # Occasional fault injection: device-readable descriptor (flags=0) or 0B writable
                    bad_r = rng.random() < 0.08
                    fl = 0 if bad_r else FL_WRITE
                    ln = 0 if (not bad_r and rng.random() < 0.05) else rng.randint(1, 24)
                    tok = f"EPOP_S:0:{av}:{hd}:{hex(buf_base)}:{ln}:{fl}"
                steps.append(tok)
                sim.apply_step(tok)
            elif choice < 0.55 and sim.in_flight:
                if use_in_order and rng.random() < 0.15 and len(sim.in_flight) >= 2:
                    req = sim.in_flight[-1]  # deliberate OOO fault
                else:
                    req = sim.in_flight[0]
                if rng.random() < 0.6:
                    w_cap = sum(l for _, l in req.writable)
                    if w_cap > 0 and rng.random() < 0.85:
                        p_len = rng.randint(1, min(w_cap, 12))
                        rep = p_len
                    else:
                        # Deliberate explicit-fill error injection
                        err_kind = rng.choice(["empty", "zero_used", "gt_cap", "mismatch"])
                        if err_kind == "empty":
                            p_len, rep = 0, 0
                        elif err_kind == "zero_used":
                            p_len, rep = 2, 0
                        elif err_kind == "gt_cap":
                            p_len, rep = 2, w_cap + 1
                        else:
                            p_len, rep = 3, 2
                    hex_s = bytes(rng.randrange(256) for _ in range(p_len)).hex() if p_len > 0 else "-"
                    tok = f"EFILL:{req.req_id}:{hex_s}:{rep}"
                else:
                    tok = f"ECOMP_S:0:{req.req_id}"
                steps.append(tok)
                sim.apply_step(tok)
            elif choice < 0.72:
                hd = next_s_head % q_size
                next_s_head += 1
                av = next_s_av & 0xFFFF
                next_s_av = (next_s_av + 1) & 0xFFFF
                buf_base = alloc_buf_base()
                fl = 0 if rng.random() < 0.06 else FL_WRITE
                ln = rng.randint(1, 20)
                av_fl = rng.choice([0, 1])
                ue = (sim.s_next_used + rng.choice([0, 1, 3])) & 0xFFFF
                tok = f"ESERVE_S:0:{av}:{hd}:{hex(buf_base)}:{ln}:{fl}:{av_fl}:{ue}"
                steps.append(tok)
                sim.apply_step(tok)
            elif choice < 0.84:
                av_fl = rng.choice([0, 1])
                ue = (sim.s_last_chk_used + rng.choice([0, 1, 5])) & 0xFFFF
                tok = f"ENOTIFY_S:0:{av_fl}:{ue}"
                steps.append(tok)
                sim.apply_step(tok)
            elif choice < 0.92 and use_ring_reset:
                # Per-queue reset wiping mid-flight entries & re-enabling
                if transport == "pci":
                    seq = [
                        "WC:0x3A:2:1",
                        "CQR:0",
                        f"WC:0x18:2:{q_size}",
                        "WC:0x20:4:0x4000",
                        "WC:0x28:4:0x5000",
                        "WC:0x30:4:0x6000",
                        "WC:0x1C:2:1",
                    ]
                else:
                    seq = [
                        "W:0xC0:4:1",
                        "CQR:0",
                        f"W:0x38:4:{q_size}",
                        "W:0x80:4:0x4000",
                        "W:0x90:4:0x5000",
                        "W:0xA0:4:0x6000",
                        "W:0x44:4:1",
                    ]
                for s in seq:
                    steps.append(s)
                    sim.apply_step(s)
                next_s_head = 0
                next_s_av = 1
            else:
                if transport == "mmio" and use_ring_reset and rng.random() < 0.5:
                    for s in ["W:0x44:4:0", "ENOTIFY_S:0:0:0", "W:0x44:4:1"]:
                        steps.append(s)
                        sim.apply_step(s)
                elif transport == "pci":
                    steps.append("ISR")
                    sim.apply_step("ISR")
                else:
                    for s in ["R:0x60:4", "W:0x64:4:3"]:
                        steps.append(s)
                        sim.apply_step(s)
        else:
            # Packed requestq operations
            if choice < 0.32 and len(sim.in_flight) < min(2, q_size - 1):
                bid = next_bid
                next_bid += 1
                ci, cw = sim.p_av_idx, sim.p_av_wrap
                av_bit = FL_AVAIL if cw else FL_USED
                buf_base = alloc_buf_base()
                if use_indirect and rng.random() < 0.4:
                    n_d = rng.randint(1, 3)
                    ind_addr = buf_base + 0x3000
                    ind_parts = [
                        f"{j},{hex(buf_base + j * 0x400)},{rng.randint(1, 16)},0,{FL_WRITE}"
                        for j in range(n_d)
                    ]
                    tok = f"EPOP_PM:0:{ci},{hex(ind_addr)},{16 * n_d},{bid},{hex(av_bit | FL_INDIRECT)}:{'+'.join(ind_parts)}"
                elif rng.random() < 0.35 and q_size >= 3:
                    n_d = 2
                    p_parts = []
                    ti, tw = ci, cw
                    for j in range(n_d):
                        ab = FL_AVAIL if tw else FL_USED
                        fl = ab | FL_WRITE | (FL_NEXT if j + 1 < n_d else 0)
                        p_parts.append(f"{ti},{hex(buf_base + j * 0x400)},{rng.randint(1, 12)},{bid},{hex(fl)}")
                        ti, tw = SimEntropyDevice._p_adv(ti, tw, 1, q_size)
                    tok = f"EPOP_PM:0:{'+'.join(p_parts)}:-"
                else:
                    bad_r = rng.random() < 0.08
                    fl = av_bit if bad_r else (av_bit | FL_WRITE)
                    ln = rng.randint(1, 20)
                    tok = f"EPOP_P:0:{ci}:{hex(buf_base)}:{ln}:{bid}:{hex(fl)}"
                steps.append(tok)
                sim.apply_step(tok)
            elif choice < 0.56 and sim.in_flight:
                if use_in_order and rng.random() < 0.15 and len(sim.in_flight) >= 2:
                    req = sim.in_flight[-1]
                else:
                    req = sim.in_flight[0]
                if rng.random() < 0.6:
                    w_cap = sum(l for _, l in req.writable)
                    if w_cap > 0 and rng.random() < 0.85:
                        p_len = rng.randint(1, min(w_cap, 12))
                        rep = p_len
                    else:
                        p_len, rep = 2, w_cap + 2
                    hex_s = bytes(rng.randrange(256) for _ in range(p_len)).hex() if p_len > 0 else "-"
                    tok = f"EFILL:{req.req_id}:{hex_s}:{rep}"
                else:
                    tok = f"ECOMP_P:0:{req.req_id}"
                steps.append(tok)
                sim.apply_step(tok)
            elif choice < 0.74:
                bid = next_bid
                next_bid += 1
                ci, cw = sim.p_av_idx, sim.p_av_wrap
                av_bit = FL_AVAIL if cw else FL_USED
                buf_base = alloc_buf_base()
                fl = av_bit if rng.random() < 0.06 else (av_bit | FL_WRITE)
                mode = rng.choice([0, 1, 2] if use_event_idx else [0, 1])
                ev_i = rng.randrange(q_size)
                ev_w = rng.choice([0, 1])
                tok = f"ESERVE_P:0:{ci}:{hex(buf_base)}:{rng.randint(1, 16)}:{bid}:{hex(fl)}:{mode}:{ev_i}:{ev_w}"
                steps.append(tok)
                sim.apply_step(tok)
            elif choice < 0.86:
                mode = rng.choice([0, 1, 2])
                ev_i = rng.randrange(q_size)
                ev_w = rng.choice([0, 1])
                tok = f"ENOTIFY_P:0:{mode}:{ev_i}:{ev_w}"
                steps.append(tok)
                sim.apply_step(tok)
            elif choice < 0.94 and use_ring_reset:
                if transport == "pci":
                    seq = [
                        "WC:0x3A:2:1",
                        "CQR:0",
                        f"WC:0x18:2:{q_size}",
                        "WC:0x20:4:0x4000",
                        "WC:0x28:4:0x5000",
                        "WC:0x30:4:0x5010",
                        "WC:0x1C:2:1",
                    ]
                else:
                    seq = [
                        "W:0xC0:4:1",
                        "CQR:0",
                        f"W:0x38:4:{q_size}",
                        "W:0x80:4:0x4000",
                        "W:0x90:4:0x5000",
                        "W:0xA0:4:0x5010",
                        "W:0x44:4:1",
                    ]
                for s in seq:
                    steps.append(s)
                    sim.apply_step(s)
            else:
                if transport == "pci":
                    steps.append("ISR")
                    sim.apply_step("ISR")
                else:
                    for s in ["R:0x60:4", "W:0x64:4:3"]:
                        steps.append(s)
                        sim.apply_step(s)

    chunk_s = "-" if max_chunk is None else str(max_chunk)
    if transport == "pci":
        ext_s = f"{int(msix_en)}:{msix_cnt}:0:{chunk_s}"
    else:
        ext_s = f"{hex(vendor_id)}:{chunk_s}"
    cmd = f"DEVICE_ENTROPY_TRACE|{transport}|{hex(offered)}|{q_max}|0,0x1000000|{';'.join(steps)}|{ext_s}"
    return cmd, sim.summary()


class TestIndependentDeviceEntropySim(unittest.TestCase):
    def test_exhaustive_feature_bit_and_zero_cfg_sweep(self) -> None:
        cmds: List[str] = []
        expected: List[str] = []

        # Every feature bit 0..135 across pci(sriov=0), pci(sriov=1), and mmio
        for transport, sriov in [("pci", False), ("pci", True), ("mmio", False)]:
            for bit in range(136):
                offered = (1 << BIT_VERSION_1) | (1 << bit)
                accepted = offered
                cmds.append(
                    f"DEVICE_ENTROPY_CONFIG|{transport}|{int(sriov)}|{hex(offered)}|{hex(accepted)}|NONE"
                )
                expected.append(sim_entropy_config(transport, sriov, offered, accepted, []))

        # Missing VERSION_1, unoffered driver accept, and 0-byte config R/W sweep
        cfg_probes = [
            ("R", 0, 1),
            ("R", 0, 2),
            ("R", 0, 4),
            ("R", 0, 0),
            ("R", 0, 8),
            ("R", 1, 2),
            ("R", 4, 4),
            ("W", 0, 1, 0xAB),
            ("W", 0, 4, 0x12345678),
            ("W", 8, 2, 0xBEEF),
        ]
        probe_wire = ";".join(
            f"R:{p[1]}:{p[2]}" if p[0] == "R" else f"W:{p[1]}:{p[2]}:{hex(p[3])}"
            for p in cfg_probes
        )
        for transport in ("pci", "mmio"):
            cmds.append(
                f"DEVICE_ENTROPY_CONFIG|{transport}|0|0x100000000|0x100000000|{probe_wire}"
            )
            expected.append(
                sim_entropy_config(transport, False, 1 << BIT_VERSION_1, 1 << BIT_VERSION_1, cfg_probes)
            )
            cmds.append(f"DEVICE_ENTROPY_CONFIG|{transport}|0|0x0|0x0|NONE")
            expected.append(sim_entropy_config(transport, False, 0, 0, []))
            cmds.append(f"DEVICE_ENTROPY_CONFIG|{transport}|0|0x100000000|0x110000000|NONE")
            expected.append(
                sim_entropy_config(
                    transport, False, 1 << BIT_VERSION_1, (1 << BIT_VERSION_1) | (1 << BIT_INDIRECT), []
                )
            )

        actual = run_oracle(cmds)
        for cmd, got, exp in zip(cmds, actual, expected):
            self.assertEqual(got, exp, f"Config sweep mismatch on {cmd}")

    def test_randomized_framing_twins_partial_fills_and_errors(self) -> None:
        rng = random.Random(0x2026_0504_E1)
        cmds: List[str] = []
        expected: List[str] = []
        twin_indices: List[Tuple[int, int]] = []

        # 80 randomized message-framing twin pairs (160 exec queries)
        for i in range(80):
            p_len = rng.randint(1, 48)
            extra_tail = rng.randint(0, 24)
            cap = p_len + extra_tail
            payload = bytes(rng.randrange(256) for _ in range(p_len))
            hex_p = payload.hex()

            # Twin A: single descriptor
            base_a = 0x10000 + i * 0x200
            r_a = [(base_a, cap)]
            cmd_a = f"DEVICE_ENTROPY_REQUEST|-|{hex(base_a)},{cap}|{hex_p}|{p_len}|exec"
            exp_a = sim_entropy_request([], r_a, payload, p_len, True)

            # Twin B: 2..6 disjoint GPA descriptors summing to `cap` (with occasional 0B desc)
            n_parts = rng.randint(2, 6)
            cuts = sorted(rng.randint(0, cap) for _ in range(n_parts - 1))
            lens = [b - a for a, b in zip([0] + cuts, cuts + [cap])]
            r_b = [(0x80000 + i * 0x1000 + j * 0x100, ln) for j, ln in enumerate(lens)]
            w_str_b = ";".join(f"{hex(a)},{ln}" for a, ln in r_b)
            cmd_b = f"DEVICE_ENTROPY_REQUEST|-|{w_str_b}|{hex_p}|{p_len}|exec"
            exp_b = sim_entropy_request([], r_b, payload, p_len, True)

            idx_a = len(cmds)
            cmds.extend([cmd_a, cmd_b])
            expected.extend([exp_a, exp_b])
            twin_indices.append((idx_a, idx_a + 1))

        # 60 randomized error-boundary and overlapping-range queries
        for i in range(60):
            mode = i % 10
            if mode == 0:
                rd, wr, pay, rep, ex = [(0x10000, rng.randint(1, 16))], [(0x20000, 16)], b"\xaa\xbb", 2, True
            elif mode == 1:
                rd, wr, pay, rep, ex = [(0x10000, 0)], [(0x20000, 16)], b"\xaa", 1, True
            elif mode == 2:
                rd, wr, pay, rep, ex = [], [(0x20000, 0), (0x21000, 0)], b"\xaa", 1, False
            elif mode == 3:
                rd, wr, pay, rep, ex = [], [(0x20000, 16)], b"", 0, True
            elif mode == 4:
                rd, wr, pay, rep, ex = [], [(0x20000, 16)], b"\x11\x22\x33", 0, True
            elif mode == 5:
                rd, wr, pay, rep, ex = [], [(0x20000, 4)], b"\x11\x22\x33\x44", 5, False
            elif mode == 6:
                rd, wr, pay, rep, ex = [], [(0x20000, MOD32 + 8)], b"\xaa", MOD32 + (i % 4), False
            elif mode == 7:
                rd, wr, pay, rep, ex = [], [(0x20000, 16)], b"\x11\x22\x33\x44", 3, True
            elif mode == 8:
                # Overlapping writable descriptors
                pay = bytes(rng.randrange(256) for _ in range(6))
                rd, wr, rep, ex = [], [(0x30000, 4), (0x30002, 4)], 6, True
            else:
                # Overlapping readable + writable rejected without touching memory
                rd, wr, pay, rep, ex = [(0x30000, 4)], [(0x30000, 8)], b"\xde\xad\xbe\xef", 4, True

            r_s = ";".join(f"{hex(a)},{ln}" for a, ln in rd) if rd else "-"
            w_s = ";".join(f"{hex(a)},{ln}" for a, ln in wr) if wr else "-"
            p_s = pay.hex() if pay else "-"
            tail = "|exec" if ex else ""
            cmds.append(f"DEVICE_ENTROPY_REQUEST|{r_s}|{w_s}|{p_s}|{rep}{tail}")
            expected.append(sim_entropy_request(rd, wr, pay, rep, ex))

        actual = run_oracle(cmds)
        for cmd, got, exp in zip(cmds, actual, expected):
            self.assertEqual(got, exp, f"Request sim mismatch on {cmd}")
        for idx_a, idx_b in twin_indices:
            self.assertEqual(
                actual[idx_a],
                actual[idx_b],
                f"Framing twin divergence:\n  A: {cmds[idx_a]} -> {actual[idx_a]}\n  B: {cmds[idx_b]} -> {actual[idx_b]}",
            )

    def test_360_randomized_bridged_entropy_traces(self) -> None:
        rng = random.Random(0x2026_0504_72AC)
        cmds: List[str] = []
        expected: List[str] = []

        for transport in ("pci", "mmio"):
            for is_packed in (False, True):
                for _ in range(90):
                    cmd, exp = generate_random_trace(rng, transport, is_packed)
                    cmds.append(cmd)
                    expected.append(exp)

        self.assertEqual(len(cmds), 360)
        actual = run_oracle(cmds)
        for idx, (cmd, got, exp) in enumerate(zip(cmds, actual, expected)):
            self.assertEqual(
                got,
                exp,
                f"Randomized trace #{idx} mismatch:\n  cmd={cmd}\n  got={got}\n  exp={exp}",
            )

    def test_corner_case_invariants(self) -> None:
        cmds: List[str] = []
        expected: List[str] = []

        # 1. Packed size=3 multi-revolution wrap-counter flip (10 consecutive ESERVE_P ops)
        offered = (1 << BIT_VERSION_1) | (1 << BIT_RING_PACKED) | (1 << BIT_EVENT_IDX)
        sim = SimEntropyDevice("pci", offered, 16, [(0, 0x1000000)])
        steps = build_init_steps("pci", offered, 3, True, False)
        for s in steps:
            sim.apply_step(s)
        for i in range(10):
            ci, cw = sim.p_av_idx, sim.p_av_wrap
            fl = (FL_AVAIL if cw else FL_USED) | FL_WRITE
            # Alternate Enable (0), Disable (1), and Desc (2) matching current slot
            mode = i % 3
            ev_i = ci
            ev_w = int(cw)
            tok = f"ESERVE_P:0:{ci}:{hex(0x20000 + i * 0x100)}:{(i % 7) + 1}:{i + 1}:{hex(fl)}:{mode}:{ev_i}:{ev_w}"
            steps.append(tok)
            sim.apply_step(tok)
        steps.append("ISR")
        sim.apply_step("ISR")
        cmds.append(f"DEVICE_ENTROPY_TRACE|pci|{hex(offered)}|16|0,0x1000000|{';'.join(steps)}")
        expected.append(sim.summary())

        # 2. Mixed non-zero readable+writable Split chain faults -> halts -> full reset recovery
        offered2 = 1 << BIT_VERSION_1
        sim2 = SimEntropyDevice("mmio", offered2, 16, [(0, 0x1000000)])
        steps2 = build_init_steps("mmio", offered2, 8, False, False)
        steps2 += [
            "EPOP_SM:0:1:0:0,0x10000,4,1,1+1,0x20000,8,2,0:-",
            "ECOMP_S:0:0",
            "EPOP_S:0:2:2:0x21000:8:2",
            "R:0x60:4",
            "W:0x70:4:0",
        ]
        steps2 += build_init_steps("mmio", offered2, 8, False, False)
        steps2.append("ESERVE_S:0:1:0:0x22000:12:2:0:0")
        for s in steps2:
            sim2.apply_step(s)
        cmds.append(f"DEVICE_ENTROPY_TRACE|mmio|{hex(offered2)}|16|0,0x1000000|{';'.join(steps2)}")
        expected.append(sim2.summary())

        # 3. 0-byte readable descriptor stripped by Phase 1a Split chain walk completes writable tail cleanly
        sim3 = SimEntropyDevice("mmio", offered2, 16, [(0, 0x1000000)])
        steps3 = build_init_steps("mmio", offered2, 8, False, False)
        steps3 += [
            "EPOP_SM:0:1:0:0,0x10000,0,1,1+1,0x20000,8,2,0:-",
            "ECOMP_S:0:0",
            "ENOTIFY_S:0:0:0",
        ]
        for s in steps3:
            sim3.apply_step(s)
        cmds.append(f"DEVICE_ENTROPY_TRACE|mmio|{hex(offered2)}|16|0,0x1000000|{';'.join(steps3)}")
        expected.append(sim3.summary())

        # 4. PCI & MMIO doorbell kicks (valid + faulting NOTIFICATION_DATA), UC OOB, & PCI non-truncating writes
        offered_nd = (1 << BIT_VERSION_1) | (1 << BIT_NOTIFICATION_DATA) | (1 << BIT_RING_PACKED)
        sim4 = SimEntropyDevice("pci", offered_nd, 16, [(0, 0x1000000)])
        steps4 = ["WC:0x14:1:256"] + build_init_steps("pci", offered_nd, 5, True, False) + [
            "UC:0:deadbeef",
            "N:2:0",
            "N:4:0x80020000",  # Packed valid reachable offset=2 wrap=1
            "N:4:0x80050000",  # Packed out-of-range offset=5 >= size=5 -> KFAULT:C1
        ]
        for s in steps4:
            sim4.apply_step(s)
        cmds.append(f"DEVICE_ENTROPY_TRACE|pci|{hex(offered_nd)}|16|0,0x1000000|{';'.join(steps4)}")
        expected.append(sim4.summary())

        # 5. PCI & MMIO empty deviceUpdateConfig (UC:0:-) rejected on 0-byte config space (gen=0, irq=0)
        for tr_kind, probe_tail in [
            ("pci", ["UC:0:-", "ISR"]),
            ("mmio", ["UC:0:-", "R:0xFC:4", "R:0x60:4"]),
        ]:
            sim_uc = SimEntropyDevice(tr_kind, offered2, 16, [(0, 0x1000000)])
            steps_uc = build_init_steps(tr_kind, offered2, 8, False, False) + probe_tail
            for s in steps_uc:
                sim_uc.apply_step(s)
            self.assertEqual(sim_uc.cfg_gen, 0)
            self.assertEqual(sim_uc.irq_reg, 0)
            cmds.append(
                f"DEVICE_ENTROPY_TRACE|{tr_kind}|{hex(offered2)}|16|0,0x1000000|{';'.join(steps_uc)}"
            )
            expected.append(sim_uc.summary())

        # 6. PCI & MMIO FEATURES_OK rejects undefined device-specific bits (0, 23, 50, 127) with FOK_REJ
        for tr_kind in ("pci", "mmio"):
            for bad_bit, drv_accepts_bad in [(0, True), (23, False), (50, True), (127, False)]:
                bad_offered = (1 << BIT_VERSION_1) | (1 << bad_bit)
                drv_mask = bad_offered if drv_accepts_bad else (1 << BIT_VERSION_1)
                sim_f = SimEntropyDevice(tr_kind, bad_offered, 16, [(0, 0x1000000)])
                if tr_kind == "pci":
                    f_steps = ["WC:0x14:1:1", "WC:0x14:1:3"]
                    for w_idx in range(4):
                        word = (drv_mask >> (32 * w_idx)) & 0xFFFFFFFF
                        if word:
                            f_steps += [f"WC:0x08:4:{w_idx}", f"WC:0x0C:4:{hex(word)}"]
                    f_steps.append("WC:0x14:1:11")
                else:
                    f_steps = ["W:0x70:4:1", "W:0x70:4:3"]
                    for w_idx in range(4):
                        word = (drv_mask >> (32 * w_idx)) & 0xFFFFFFFF
                        if word:
                            f_steps += [f"W:0x24:4:{w_idx}", f"W:0x20:4:{hex(word)}"]
                    f_steps.append("W:0x70:4:11")
                for s in f_steps:
                    sim_f.apply_step(s)
                self.assertEqual(sim_f.trace_tags[-1], "FOK_REJ")
                self.assertEqual(sim_f.status, ST_ACK | ST_DRV)
                self.assertFalse(sim_f.feats_locked)
                cmds.append(
                    f"DEVICE_ENTROPY_TRACE|{tr_kind}|{hex(bad_offered)}|16|0,0x1000000|{';'.join(f_steps)}"
                )
                expected.append(sim_f.summary())

        # 7. §3.4 Device Suspend + Drain + CS/CR roundtrip and unnegotiated rejection (PCI & MMIO)
        offered_susp = (1 << BIT_VERSION_1) | (1 << BIT_SUSPEND)
        for tr_kind, status_wr, qsel_wr in [
            ("pci", "WC:0x14:1", "WC:0x16:2:0"),
            ("mmio", "W:0x70:4", "W:0x30:4:0"),
        ]:
            # Negotiated suspend with in-flight drain gate + resume
            sim_s = SimEntropyDevice(tr_kind, offered_susp, 16, [(0, 0x1000000)])
            s_steps = build_init_steps(tr_kind, offered_susp, 8, False, False) + [
                "EPOP_S:0:1:0:0x4000:16:2",
                f"{status_wr}:31",
                "CS:1",                       # Blocked while in-flight buffer undrained
                "EPOP_S:0:2:1:0x4100:16:2",   # New pop blocked during suspending
                "ECOMP_S:0:0",                # Drain completion allowed during suspending
                "ENOTIFY_S:0:0:0",            # Used-buffer notification allowed during suspending
                "CS:1",                       # Now succeeds -> STATUS_SUSPENDED (27)
                qsel_wr,                      # Selector write rejected while suspended
                f"{status_wr}:31",            # Driver initiates resume
                "CR:1",                       # Device completes resume -> STATUS_DRIVER_OK (15)
            ]
            for s in s_steps:
                sim_s.apply_step(s)
            self.assertEqual(sim_s.status, ST_ACK | ST_DRV | ST_FEAT_OK | ST_DRV_OK)
            cmds.append(
                f"DEVICE_ENTROPY_TRACE|{tr_kind}|{hex(offered_susp)}|16|0,0x1000000|{';'.join(s_steps)}"
            )
            expected.append(sim_s.summary())

            # Unnegotiated suspend -> E:SUSPEND_UNNEGOTIATED and CS:1 -> E:SUSPEND_NOT_PENDING
            sim_u = SimEntropyDevice(tr_kind, offered2, 16, [(0, 0x1000000)])
            u_steps = build_init_steps(tr_kind, offered2, 8, False, False) + [
                f"{status_wr}:31",
                "CS:1",
            ]
            for s in u_steps:
                sim_u.apply_step(s)
            self.assertEqual(sim_u.trace_tags[-2:], ["E:SUSPEND_UNNEGOTIATED", "E:SUSPEND_NOT_PENDING"])
            cmds.append(
                f"DEVICE_ENTROPY_TRACE|{tr_kind}|{hex(offered2)}|16|0,0x1000000|{';'.join(u_steps)}"
            )
            expected.append(sim_u.summary())

        # 8. Regression suite for pre-DRIVER_OK SUSPEND, NR clearing suspend_transition,
        #    WDC/W:0x100 & MMIO QueueReady=0 while suspended, and pre-FEATURES_OK QueueReset reads/writes
        offered_rr = (1 << BIT_VERSION_1) | (1 << BIT_RING_RESET)
        reg_cases = [
            ("pci", offered2, ["WC:0x14:1:1", "WC:0x14:1:0x11"]),
            (
                "pci",
                offered_susp,
                build_init_steps("pci", offered_susp, 8, False, False)
                + ["WC:0x14:1:31", "NR", "CS:1"],
            ),
            (
                "pci",
                offered_susp,
                build_init_steps("pci", offered_susp, 8, False, False)
                + ["WC:0x14:1:31", "CS:1", "WC:0x14:1:31", "NR", "CR:1"],
            ),
            (
                "pci",
                offered_susp,
                build_init_steps("pci", offered_susp, 8, False, False)
                + ["WC:0x14:1:31", "WDC:0:1:0"],
            ),
            (
                "mmio",
                offered_susp,
                build_init_steps("mmio", offered_susp, 8, False, False)
                + ["W:0x70:4:31", "W:0x100:4:0", "W:0x44:4:0"],
            ),
            (
                "mmio",
                offered_rr,
                ["W:0x70:4:1", "W:0x70:4:3", "W:0x24:4:1", "W:0x20:4:0x101", "R:0xC0:4", "W:0xC0:4:1", "W:0x70:4:11", "R:0xC0:4"],
            ),
            (
                "pci",
                offered_rr,
                ["WC:0x14:1:1", "WC:0x14:1:3", "WC:0x08:4:1", "WC:0x0C:4:0x101", "RC:0x3A:2", "WC:0x14:1:11", "RC:0x3A:2"],
            ),
        ]
        for tr_kind, off_mask, r_steps in reg_cases:
            sim_r = SimEntropyDevice(tr_kind, off_mask, 16, [(0, 0x1000000)])
            for s in r_steps:
                sim_r.apply_step(s)
            cmds.append(
                f"DEVICE_ENTROPY_TRACE|{tr_kind}|{hex(off_mask)}|16|0,0x1000000|{';'.join(r_steps)}"
            )
            expected.append(sim_r.summary())

        actual = run_oracle(cmds)
        for cmd, got, exp in zip(cmds, actual, expected):
            self.assertEqual(got, exp, f"Corner-case mismatch:\n  cmd={cmd}\n  got={got}\n  exp={exp}")


if __name__ == "__main__":
    unittest.main()
