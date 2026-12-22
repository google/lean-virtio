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

"""Clean-Room Independent OASIS VIRTIO 1.4 Transport Simulator & Differential Test Suite.

Independently models OASIS VIRTIO 1.4 Transport rules directly from the specification
(§2.1-§2.9, §3.1-§3.4, §4.1 PCI, §4.2 MMIO, §6 Reserved Feature Bits) and cross-validates
all 6 `TRANSPORT_*` oracle opcodes across >= 520 randomized multi-queue PCI & MMIO traces
plus exhaustive feature negotiation (all 13 §6 bits including VIRTIO_F_SUSPEND),
§3.4 Device Suspend/Resume & deferred config-change IRQ corner cases, notification decoding,
configuration-generation / torn-read snapshot retries, DeviceID=0 placeholder, SHM*,
ADMIN_VQ, sriovCap, shared doorbell, selector-before-access, and bridged virtqueue corner
cases bit-for-bit against the compiled native `lean_virtio_oracle` binary.
"""

from __future__ import annotations

import os
import random
import subprocess
import unittest
from dataclasses import dataclass, field
from pathlib import Path
from typing import List, Optional, Tuple

TESTS_DIR = Path(__file__).resolve().parent
SPEC_ROOT = TESTS_DIR.parents[1]
ORACLE_BIN = SPEC_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"

# ---------------- OASIS VIRTIO 1.4 Architectural Constants ----------------

U16_MOD = 1 << 16
U32_MOD = 1 << 32
U64_MOD = 1 << 64
MAX_QUEUE_SIZE = 32768
ADMIN_QUEUE_MAX_SIZE = 64
VIRTIO_MSI_NO_VECTOR = 0xFFFF
MSIX_MAX_VECTORS = 0x800

# §2.1 Device Status Bits
STATUS_ACKNOWLEDGE = 1 << 0
STATUS_DRIVER = 1 << 1
STATUS_DRIVER_OK = 1 << 2
STATUS_FEATURES_OK = 1 << 3
STATUS_SUSPEND = 1 << 4
STATUS_DEVICE_NEEDS_RESET = 1 << 6
STATUS_FAILED = 1 << 7
STATUS_SUSPENDING = (
    STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_FEATURES_OK | STATUS_DRIVER_OK | STATUS_SUSPEND
)
STATUS_SUSPENDED = STATUS_ACKNOWLEDGE | STATUS_DRIVER | STATUS_FEATURES_OK | STATUS_SUSPEND
STATUS_DEFINED_MASK = (
    STATUS_ACKNOWLEDGE
    | STATUS_DRIVER
    | STATUS_DRIVER_OK
    | STATUS_FEATURES_OK
    | STATUS_SUSPEND
    | STATUS_DEVICE_NEEDS_RESET
    | STATUS_FAILED
)

# §6 Reserved Feature Bits
FEAT_BIT_INDIRECT_DESC = 28
FEAT_BIT_EVENT_IDX = 29
FEAT_BIT_VERSION_1 = 32
FEAT_BIT_ACCESS_PLATFORM = 33
FEAT_BIT_RING_PACKED = 34
FEAT_BIT_IN_ORDER = 35
FEAT_BIT_ORDER_PLATFORM = 36
FEAT_BIT_SR_IOV = 37
FEAT_BIT_NOTIFICATION_DATA = 38
FEAT_BIT_NOTIF_CONFIG_DATA = 39
FEAT_BIT_RING_RESET = 40
FEAT_BIT_ADMIN_VQ = 41
FEAT_BIT_SUSPEND = 43

FEAT_INDIRECT_DESC = 1 << FEAT_BIT_INDIRECT_DESC
FEAT_EVENT_IDX = 1 << FEAT_BIT_EVENT_IDX
FEAT_VERSION_1 = 1 << FEAT_BIT_VERSION_1
FEAT_ACCESS_PLATFORM = 1 << FEAT_BIT_ACCESS_PLATFORM
FEAT_RING_PACKED = 1 << FEAT_BIT_RING_PACKED
FEAT_IN_ORDER = 1 << FEAT_BIT_IN_ORDER
FEAT_ORDER_PLATFORM = 1 << FEAT_BIT_ORDER_PLATFORM
FEAT_SR_IOV = 1 << FEAT_BIT_SR_IOV
FEAT_NOTIFICATION_DATA = 1 << FEAT_BIT_NOTIFICATION_DATA
FEAT_NOTIF_CONFIG_DATA = 1 << FEAT_BIT_NOTIF_CONFIG_DATA
FEAT_RING_RESET = 1 << FEAT_BIT_RING_RESET
FEAT_ADMIN_VQ = 1 << FEAT_BIT_ADMIN_VQ
FEAT_SUSPEND = 1 << FEAT_BIT_SUSPEND

# §4.1.4.3 PCI Common Configuration Offsets
PCI_DFSELECT = 0x00
PCI_DF = 0x04
PCI_GFSELECT = 0x08
PCI_GF = 0x0C
PCI_MSIX_CONFIG = 0x10
PCI_NUM_QUEUES = 0x12
PCI_STATUS = 0x14
PCI_CFGGENERATION = 0x15
PCI_Q_SELECT = 0x16
PCI_Q_SIZE = 0x18
PCI_Q_MSIX = 0x1A
PCI_Q_ENABLE = 0x1C
PCI_Q_NOFF = 0x1E
PCI_Q_DESCLO = 0x20
PCI_Q_DESCHI = 0x24
PCI_Q_DRIVERLO = 0x28
PCI_Q_DRIVERHI = 0x2C
PCI_Q_DEVICELO = 0x30
PCI_Q_DEVICEHI = 0x34
PCI_Q_NOTIF_DATA = 0x38
PCI_Q_RESET = 0x3A
PCI_ADMIN_Q_IDX = 0x3C
PCI_ADMIN_Q_NUM = 0x3E

PCI_ISR_QUEUE = 1
PCI_ISR_CONFIG = 2

# §4.2.2 MMIO Register Offsets
MMIO_MAGIC_CONST = 0x74726976
MMIO_VERSION_MODERN = 2
MMIO_MAGIC = 0x000
MMIO_VERSION = 0x004
MMIO_DEVICE_ID = 0x008
MMIO_VENDOR_ID = 0x00C
MMIO_DEVICE_FEATURES = 0x010
MMIO_DEVICE_FEATURES_SEL = 0x014
MMIO_DRIVER_FEATURES = 0x020
MMIO_DRIVER_FEATURES_SEL = 0x024
MMIO_QUEUE_SEL = 0x030
MMIO_QUEUE_SIZE_MAX = 0x034
MMIO_QUEUE_SIZE = 0x038
MMIO_QUEUE_READY = 0x044
MMIO_QUEUE_NOTIFY = 0x050
MMIO_INTERRUPT_STATUS = 0x060
MMIO_INTERRUPT_ACK = 0x064
MMIO_STATUS = 0x070
MMIO_QUEUE_DESC_LOW = 0x080
MMIO_QUEUE_DESC_HIGH = 0x084
MMIO_QUEUE_DRIVER_LOW = 0x090
MMIO_QUEUE_DRIVER_HIGH = 0x094
MMIO_QUEUE_DEVICE_LOW = 0x0A0
MMIO_QUEUE_DEVICE_HIGH = 0x0A4
MMIO_SHM_SEL = 0x0AC
MMIO_SHM_LEN_LOW = 0x0B0
MMIO_SHM_LEN_HIGH = 0x0B4
MMIO_SHM_BASE_LOW = 0x0B8
MMIO_SHM_BASE_HIGH = 0x0BC
MMIO_QUEUE_RESET = 0x0C0
MMIO_CONFIG_GENERATION = 0x0FC
MMIO_CONFIG_BASE = 0x100

MMIO_INT_USED = 1
MMIO_INT_CONFIG = 2
MMIO_INT_KNOWN = 3
MMIO_SHM_UNIMPL = 0xFFFFFFFF


def is_pow2(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def has_bit(mask: int, idx: int) -> bool:
    return ((mask >> idx) & 1) != 0


def feature_word(mask: int, sel: int) -> int:
    if sel >= 4:
        return 0
    return (mask >> (sel * 32)) % U32_MOD


def write_feature_word(mask: int, sel: int, word: int) -> int:
    if sel >= 4:
        return mask
    shift = sel * 32
    lo = mask % (1 << shift)
    hi = (mask >> (shift + 32)) << (shift + 32)
    return lo + ((word % U32_MOD) << shift) + hi


def allowed_features_mask(kind: str, sriov_cap: bool = True) -> int:
    dev_low = (1 << 24) - 1
    dev_high = ((1 << 78) - 1) << 50
    common = (
        FEAT_INDIRECT_DESC
        | FEAT_EVENT_IDX
        | FEAT_VERSION_1
        | FEAT_ACCESS_PLATFORM
        | FEAT_RING_PACKED
        | FEAT_IN_ORDER
        | FEAT_ORDER_PLATFORM
        | FEAT_NOTIFICATION_DATA
        | FEAT_RING_RESET
        | FEAT_SUSPEND
    )
    if kind == "pci":
        pci_only = FEAT_NOTIF_CONFIG_DATA | FEAT_ADMIN_VQ
        if sriov_cap:
            pci_only |= FEAT_SR_IOV
        return dev_low | common | pci_only | dev_high
    return dev_low | common | dev_high


def cleanroom_features_deps_ok(mask: int, deps: List[Tuple[int, int]]) -> bool:
    return all((not has_bit(mask, req)) or has_bit(mask, dep) for req, dep in deps)


def cleanroom_device_offered_valid(
    kind: str, offered: int, deps: List[Tuple[int, int]] = [], sriov_cap: bool = True
) -> bool:
    allowed = allowed_features_mask(kind, sriov_cap)
    return (
        has_bit(offered, FEAT_BIT_VERSION_1)
        and ((offered & allowed) == offered)
        and cleanroom_features_deps_ok(offered, deps)
    )


def cleanroom_driver_accepted_valid(
    kind: str,
    offered: int,
    accepted: int,
    deps: List[Tuple[int, int]] = [],
    sriov_cap: bool = True,
) -> bool:
    allowed = allowed_features_mask(kind, sriov_cap)
    return (
        has_bit(accepted, FEAT_BIT_VERSION_1)
        and ((accepted & offered) == accepted)
        and ((accepted & allowed) == accepted)
        and cleanroom_features_deps_ok(accepted, deps)
    )


def cleanroom_validate_status_write(
    cur: int, new: int, acceptable: bool, suspend_negotiated: bool = False
) -> Tuple[str, Optional[int], Optional[str]]:
    if new == 0:
        return ("RESET", 0, None)
    if new >= 256 or (new & STATUS_DEFINED_MASK) != new:
        return ("REJ", None, "UNDEF_BITS")
    if not (cur & STATUS_DEVICE_NEEDS_RESET) and (new & STATUS_DEVICE_NEEDS_RESET):
        return ("REJ", None, "DRIVER_WROTE_NEEDS_RESET")
    if (new & cur) != cur:
        return ("REJ", None, "CLEARED_BITS")
    if cur & STATUS_FAILED:
        return ("REJ", None, "AFTER_FAILED")
    if new & STATUS_FAILED:
        if new == (cur | STATUS_FAILED):
            return ("FAILED", new, None)
        return ("REJ", None, "BAD_TRANS")
    if cur & STATUS_DEVICE_NEEDS_RESET:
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
        return ("SUSP_REQ", STATUS_SUSPENDING, None) if suspend_negotiated else ("REJ", None, "SUSPEND_UNNEGOTIATED")
    if cur == STATUS_SUSPENDED and new == STATUS_SUSPENDING:
        return ("RES_REQ", STATUS_SUSPENDING, None) if suspend_negotiated else ("REJ", None, "SUSPEND_UNNEGOTIATED")
    return ("REJ", None, "BAD_TRANS")


def cleanroom_is_live(status: int) -> bool:
    return (
        bool(status & STATUS_DRIVER_OK)
        and not bool(status & (STATUS_SUSPEND | STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET))
    )


def cleanroom_is_suspended(status: int) -> bool:
    return (
        bool(status & STATUS_SUSPEND)
        and not bool(status & (STATUS_DRIVER_OK | STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET))
    )


def cleanroom_is_suspending_drain(status: int, susp_trans: str) -> bool:
    return (
        bool(status & STATUS_DRIVER_OK)
        and bool(status & STATUS_SUSPEND)
        and not bool(status & (STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET))
        and susp_trans == "SUSPENDING"
    )


def cleanroom_is_cfg_change_deferred(status: int, susp_trans: str) -> bool:
    if bool(status & (STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET)):
        return False
    return cleanroom_is_suspended(status) or (
        bool(status & STATUS_SUSPEND) and susp_trans in ("SUSPENDING", "RESUMING")
    )


def cleanroom_can_reset_queue_status(status: int) -> bool:
    return not bool(status & (STATUS_SUSPEND | STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET))


def cleanroom_can_write_cfg(status: int) -> bool:
    return (
        bool(status & STATUS_FEATURES_OK)
        and not bool(status & (STATUS_SUSPEND | STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET))
    )


def ram_covers(ram: List[Tuple[int, int]], addr: int, length: int) -> bool:
    if length == 0:
        return True
    end = addr + length
    if end > U64_MOD:
        return False
    return any(
        rlen > 0 and raddr + rlen <= U64_MOD and raddr <= addr and end <= raddr + rlen
        for raddr, rlen in ram
    )


def intervals_disjoint(a0: int, l0: int, a1: int, l1: int) -> bool:
    if l0 == 0 or l1 == 0:
        return True
    return (a0 + l0 <= a1) or (a1 + l1 <= a0)


def cleanroom_layout_wf(
    size: int, desc: int, drv: int, dev: int, features: int, ram: List[Tuple[int, int]]
) -> bool:
    if size == 0 or size > MAX_QUEUE_SIZE:
        return False
    if has_bit(features, FEAT_BIT_RING_PACKED):
        if desc % 16 != 0 or drv % 4 != 0 or dev % 4 != 0:
            return False
        d_len, a_len, u_len = 16 * size, 4, 4
    else:
        if not is_pow2(size):
            return False
        if desc % 16 != 0 or drv % 2 != 0 or dev % 4 != 0:
            return False
        d_len, a_len, u_len = 16 * size, 6 + 2 * size, 6 + 8 * size
    if not (
        ram_covers(ram, desc, d_len)
        and ram_covers(ram, drv, a_len)
        and ram_covers(ram, dev, u_len)
    ):
        return False
    return (
        intervals_disjoint(desc, d_len, drv, a_len)
        and intervals_disjoint(desc, d_len, dev, u_len)
        and intervals_disjoint(drv, a_len, dev, u_len)
    )


def encode_driver_notify(
    token: int,
    has_notif_data: bool,
    is_packed: bool,
    split_avail_idx: int = 0,
    packed_next_off: int = 0,
    packed_next_wrap: bool = False,
) -> int:
    lo = token & 0xFFFF
    if not has_notif_data:
        return lo
    if is_packed:
        return lo | ((packed_next_off & 0x7FFF) << 16) | ((1 << 31) if packed_next_wrap else 0)
    return lo | ((split_avail_idx & 0xFFFF) << 16)


def cleanroom_eval_lifecycle(
    kind: str, offered: int, steps: List[str], sriov_cap: bool = True
) -> str:
    status = 0
    driver_feats = 0
    locked = False
    cfg_pend = False
    susp_trans = "NONE"
    def_cfg = False
    outs: List[str] = []
    for st in steps:
        sp = st.split(":")
        if sp[0] == "WS":
            v = int(sp[1], 0)
            acc = cleanroom_device_offered_valid(kind, offered, sriov_cap=sriov_cap) and (
                cleanroom_driver_accepted_valid(kind, offered, driver_feats, sriov_cap=sriov_cap)
            )
            susp_neg = locked and has_bit(driver_feats, FEAT_BIT_SUSPEND)
            tag, nxt, err = cleanroom_validate_status_write(status, v, acc, suspend_negotiated=susp_neg)
            if tag == "RESET":
                status = 0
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
        elif sp[0] == "WF":
            w, v = int(sp[1], 0), int(sp[2], 0)
            can_w = (
                bool(status & STATUS_DRIVER)
                and not bool(
                    status
                    & (STATUS_FEATURES_OK | STATUS_DRIVER_OK | STATUS_SUSPEND | STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET)
                )
                and not locked
            )
            if not can_w:
                outs.append("E:FEAT_WRITE_DISALLOWED")
            else:
                driver_feats = write_feature_word(driver_feats, w, v)
                outs.append("OK")
        elif sp[0] == "NR":
            if status & STATUS_DRIVER_OK:
                cfg_pend = True
            status |= STATUS_DEVICE_NEEDS_RESET
            susp_trans = "NONE"
            def_cfg = False
            outs.append("OK")
        elif sp[0] == "ACK":
            cfg_pend = False
            outs.append("OK")
        elif sp[0] == "DC":
            if cleanroom_is_live(status):
                cfg_pend = True
            elif cleanroom_is_cfg_change_deferred(status, susp_trans):
                def_cfg = True
            outs.append("OK")
        elif sp[0] == "CS":
            ok_b = sp[1] == "1"
            if susp_trans == "SUSPENDING" and status == STATUS_SUSPENDING:
                if ok_b:
                    status = STATUS_SUSPENDED
                    susp_trans = "NONE"
                else:
                    status |= STATUS_DEVICE_NEEDS_RESET
                    susp_trans = "NONE"
                    def_cfg = False
                    cfg_pend = True
                outs.append("OK")
            else:
                outs.append("E:SUSPEND_NOT_PENDING")
        elif sp[0] == "CR":
            ok_b = sp[1] == "1"
            if susp_trans == "RESUMING" and status == STATUS_SUSPENDING:
                if ok_b:
                    status = 15
                    susp_trans = "NONE"
                    if def_cfg:
                        cfg_pend = True
                    def_cfg = False
                else:
                    status |= STATUS_DEVICE_NEEDS_RESET
                    susp_trans = "NONE"
                    def_cfg = False
                    cfg_pend = True
                outs.append("OK")
            else:
                outs.append("E:SUSPEND_NOT_PENDING")
        else:
            raise ValueError(f"Unsupported lifecycle op: {st}")
    o_str = ",".join(outs) if outs else "-"
    return f"RES|{status}|{hex(driver_feats)}|{int(locked)}|{int(cfg_pend)}|{o_str}"


def cleanroom_eval_feature_negotiate(
    kind: str,
    sriov_cap: bool,
    deps: List[Tuple[int, int]],
    offered: int,
    accepted: int,
) -> str:
    dev_ok = cleanroom_device_offered_valid(kind, offered, deps, sriov_cap=sriov_cap)
    drv_ok = cleanroom_driver_accepted_valid(kind, offered, accepted, deps, sriov_cap=sriov_cap)
    both_ok = dev_ok and drv_ok
    vq_s = ":".join(
        str(int(has_bit(accepted, b)))
        for b in (FEAT_BIT_INDIRECT_DESC, FEAT_BIT_EVENT_IDX, FEAT_BIT_RING_PACKED, FEAT_BIT_IN_ORDER)
    )
    tr_s = ":".join(
        str(int(has_bit(accepted, b)))
        for b in (
            FEAT_BIT_NOTIFICATION_DATA,
            FEAT_BIT_NOTIF_CONFIG_DATA,
            FEAT_BIT_RING_RESET,
            FEAT_BIT_ADMIN_VQ,
        )
    )
    return f"RES|{int(dev_ok)}|{int(drv_ok)}|{int(both_ok)}|{vq_s}|{tr_s}"


def cleanroom_eval_notify_decode(
    kind: str,
    notif_data: bool,
    notif_cfg_data: bool,
    packed: bool,
    vq_idx: int,
    q_notif_cfg: int,
    width_bytes: int,
    raw_val: int,
) -> str:
    if kind == "mmio" and notif_cfg_data:
        return "RES|ERR|NOTIF_CFG_DATA_UNSUPPORTED_ON_MMIO"
    exp_w = (4 if notif_data else 2) if kind == "pci" else 4
    if width_bytes != exp_w:
        return f"RES|ERR|INVALID_WIDTH:{width_bytes}"
    if (not notif_data) and (raw_val >> 16) != 0:
        return "RES|ERR|HIGH_BITS_NONZERO"
    exp_tok = (q_notif_cfg if notif_cfg_data else vq_idx) % U16_MOD
    act_tok = raw_val % U16_MOD
    if act_tok != exp_tok:
        return f"RES|ERR|TOKEN_MISMATCH:{exp_tok}:{act_tok}"
    if not notif_data:
        return f"RES|OK|VQ_ONLY|{act_tok}"
    if not packed:
        return f"RES|OK|SPLIT_DATA|{act_tok}|{(raw_val >> 16) % U16_MOD}"
    return f"RES|OK|PACKED_DATA|{act_tok}|{(raw_val >> 16) & 0x7FFF}|{(raw_val >> 31) & 1}"


def cleanroom_eval_config_trace(kind: str, init_hex: str, steps: List[str]) -> str:
    cbytes = [] if init_hex in ("", "-", "NONE") else list(bytes.fromhex(init_hex))
    cgen = 0
    dirty = False
    outs: List[str] = []

    def exp_gen(g: int) -> int:
        return (g % 256) if kind == "pci" else (g % U32_MOD)

    def rd_le(bs: List[int], off: int, w: int) -> Optional[int]:
        if w not in (1, 2, 4) or off % w != 0 or off + w > len(bs):
            return None
        return sum(bs[off + i] << (8 * i) for i in range(w))

    for st in steps:
        sp = st.split(":")
        tag = sp[0]
        if tag == "R":
            v = rd_le(cbytes, int(sp[1], 0), int(sp[2], 0))
            if v is not None and dirty:
                cgen += 1
                dirty = False
            outs.append(f"R:{v}" if v is not None else "E:CFG_OOB")
        elif tag == "W":
            off, w, val = int(sp[1], 0), int(sp[2], 0), int(sp[3], 0)
            if w not in (1, 2, 4) or off % w != 0 or off + w > len(cbytes):
                outs.append("E:CFG_OOB")
            else:
                for i in range(w):
                    cbytes[off + i] = (val >> (8 * i)) & 0xFF
                outs.append("OK")
        elif tag == "UC":
            off = int(sp[1], 0)
            nbs = [] if sp[2] in ("", "-", "NONE") else list(bytes.fromhex(sp[2]))
            if off + len(nbs) > len(cbytes):
                outs.append("E:CFG_OOB")
            else:
                for i, b in enumerate(nbs):
                    cbytes[off + i] = b
                dirty = True
                outs.append(f"UC:{exp_gen(cgen)}")
        elif tag == "BUMP":
            cgen += int(sp[1], 0)
            outs.append(f"GEN:{exp_gen(cgen)}")
        elif tag == "GEN":
            outs.append(f"GEN:{exp_gen(cgen)}")
        elif tag == "SNAP64":
            off, fuel = int(sp[1], 0), int(sp[2], 0)
            muts: List[Tuple[int, int, List[int]]] = []
            if sp[3] not in ("", "-", "NONE"):
                for item in sp[3].split(","):
                    st_s, rhs = item.split("=")
                    moff_s, hex_s = rhs.split("@")
                    mbs = [] if hex_s in ("", "-", "NONE") else list(bytes.fromhex(hex_s))
                    muts.append((int(st_s, 0), int(moff_s, 0), mbs))

            # Two data reads cannot wrap even the PCI register. A pass succeeds
            # exactly when neither word read observes a pending device update.
            bs = list(cbytes)
            pending = dirty
            res = "SNAP_FAIL"
            for t in range(4 * fuel):
                for when, start, data in muts:
                    if when == t and start + len(data) <= len(bs):
                        bs[start:start + len(data)] = data
                        pending = True
                if t % 4 == 1:
                    lo = rd_le(bs, off, 4)
                    retry = pending
                    pending = False
                elif t % 4 == 2:
                    hi = rd_le(bs, off + 4, 4)
                    if lo is None or hi is None:
                        break
                    if not retry and not pending:
                        res = f"SNAP_OK:{hex(lo + hi * U32_MOD)}:{t - 2}:{t + 1}"
                        break
                    pending = False
            outs.append(res)
        else:
            raise ValueError(f"Unsupported config trace op: {st}")
    hb = bytes(cbytes).hex() if cbytes else "-"
    o_str = ",".join(outs) if outs else "-"
    return f"RES|{cgen}|{exp_gen(cgen)}|{hb}|{o_str}"


@dataclass
class CleanRoomBridgedQueue:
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
    in_flight: List[Tuple[int, int]] = field(default_factory=list)
    used_idx: int = 0
    used_wrap: bool = True
    needs_reset: bool = False


def cleanroom_mk_bridged(q: "CleanRoomQueueSlot", feats: int) -> CleanRoomBridgedQueue:
    return CleanRoomBridgedQueue(
        is_packed=has_bit(feats, FEAT_BIT_RING_PACKED),
        size=q.size,
        desc_addr=q.desc_addr,
        drv_addr=q.drv_addr,
        dev_addr=q.dev_addr,
        event_idx=has_bit(feats, FEAT_BIT_EVENT_IDX),
        in_order=has_bit(feats, FEAT_BIT_IN_ORDER),
    )


def cleanroom_bridged_drain_ready(active_queues: dict, lookup_slot) -> bool:
    for qi, aq in active_queues.items():
        q = lookup_slot(qi)
        if q is not None and not (q.max_size > 0 and q.enabled and not q.resetting):
            continue
        if not (len(aq.in_flight) == 0 and aq.completed_since_check == 0):
            return False
    return True


def cleanroom_fmt_kick_outcome(base_tag: str, k_out: Optional[str]) -> str:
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


def cleanroom_step_bridged(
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
) -> str:
    tag, qi, sub = sp[0], int(sp[1], 0), sp[2]
    is_raw_reset = sub == "R"
    live = cleanroom_is_live(status)
    status_ok = live or (cleanroom_is_suspending_drain(status, susp_trans) and sub in ("C", "N"))
    q = lookup_slot(qi)
    if q is None:
        return "B_INVALID" if (is_raw_reset or status_ok) else "B_BLOCKED_NOT_LIVE"
    if not (status_ok and q.max_size > 0 and q.enabled and (not q.resetting) and (not is_raw_reset)):
        if is_raw_reset:
            return "B_INVALID"
        return "B_BLOCKED_NOT_LIVE" if not status_ok else "B_BLOCKED_DISABLED"
    aq: Optional[CleanRoomBridgedQueue] = active_queues.get(qi)
    if aq is None:
        return "B_INVALID"
    if tag == "BS" and not aq.is_packed:
        if aq.needs_reset:
            return "B_SPLIT_HALTED_U0_F0_C0"
        out_tag = ""
        used_sent = False
        if sub == "K":
            av = int(sp[3], 0)
            if ((av - aq.next_avail) % U16_MOD) > aq.size:
                aq.needs_reset = True
                out_tag = "FAULT"
            else:
                out_tag = "SPURIOUS"
        elif sub == "P":
            av, head, d_addr, d_len, d_fl = (
                int(sp[3], 0),
                int(sp[4], 0),
                int(sp[5], 0),
                int(sp[6], 0),
                int(sp[7], 0),
            )
            pending = (av - aq.next_avail) % U16_MOD
            ring_ok = (
                d_len > 0
                and (d_fl & 0xFFFD) == 0
                and ram_covers(ram, d_addr, d_len)
                and intervals_disjoint(d_addr, d_len, aq.desc_addr, 16 * aq.size)
                and intervals_disjoint(d_addr, d_len, aq.drv_addr, 6 + 2 * aq.size)
                and intervals_disjoint(d_addr, d_len, aq.dev_addr, 6 + 8 * aq.size)
            )
            if pending > aq.size or head >= aq.size or len(aq.in_flight) >= aq.size or any(h == head for h, _ in aq.in_flight):
                aq.needs_reset = True
                out_tag = "FAULT"
            elif pending == 0:
                out_tag = "SPURIOUS"
            elif not ring_ok:
                aq.needs_reset = True
                out_tag = "FAULT"
            else:
                aq.next_avail = (aq.next_avail + 1) % U16_MOD
                aq.in_flight.append((head, d_len if (d_fl & 2) else 0))
                out_tag = "POPPED"
        elif sub == "C":
            head, wr = int(sp[3], 0), int(sp[4], 0)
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
            fl, ue = int(sp[3], 0), int(sp[4], 0)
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
        do_fault = aq.needs_reset and not bool(status & STATUS_DEVICE_NEEDS_RESET)
        cfg_sent = False
        if do_fault:
            cfg_sent = bool(status & STATUS_DRIVER_OK) and will_deliver_cfg_irq()
            signal_needs_reset()
        return f"B_SPLIT_{out_tag}_U{int(used_sent)}_F{int(do_fault)}_C{int(cfg_sent)}"
    if tag == "BP" and aq.is_packed:
        if aq.needs_reset:
            return "B_PACKED_HALTED_U0_F0_C0"
        noff, nwrap = int(sp[3], 0), (sp[4] == "1")
        if noff >= aq.size or (noff < aq.used_idx if nwrap == aq.used_wrap else noff > aq.used_idx):
            aq.needs_reset = True
            out_tag = "FAULT"
        else:
            out_tag = "SPURIOUS"
        do_fault = aq.needs_reset and not bool(status & STATUS_DEVICE_NEEDS_RESET)
        cfg_sent = False
        if do_fault:
            cfg_sent = bool(status & STATUS_DRIVER_OK) and will_deliver_cfg_irq()
            signal_needs_reset()
        return f"B_PACKED_{out_tag}_U0_F{int(do_fault)}_C{int(cfg_sent)}"
    return "B_INVALID"


@dataclass
class CleanRoomQueueSlot:
    kind: str
    idx: int
    max_size: int
    size: int = 0
    desc_lo: int = 0
    desc_hi: int = 0
    drv_lo: int = 0
    drv_hi: int = 0
    dev_lo: int = 0
    dev_hi: int = 0
    enabled: bool = False
    resetting: bool = False
    msix_vector: int = VIRTIO_MSI_NO_VECTOR
    notify_off: int = 0
    notif_config_data: int = 0

    def __post_init__(self) -> None:
        self.size = self.max_size if self.kind == "pci" else 0
        self.notify_off = self.idx
        self.notif_config_data = self.idx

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
            and not bool(status & STATUS_DEVICE_NEEDS_RESET)
            and (not bool(status & STATUS_DRIVER_OK) or has_bit(features, FEAT_BIT_RING_RESET))
        )

    def size_valid(self, features: int, sz: int) -> bool:
        return (
            0 < sz <= self.max_size <= MAX_QUEUE_SIZE
            and (has_bit(features, FEAT_BIT_RING_PACKED) or is_pow2(sz))
        )

    def reset_queue_only(self) -> None:
        self.size = self.max_size if self.kind == "pci" else 0
        self.desc_lo = self.desc_hi = 0
        self.drv_lo = self.drv_hi = 0
        self.dev_lo = self.dev_hi = 0
        self.enabled = False
        self.resetting = False


class CleanRoomPciTransport:
    """Clean-room OASIS VIRTIO 1.4 §4.1 PCI Transport State Machine."""

    def __init__(
        self,
        offered_features: int,
        max_sizes: List[int],
        ram: List[Tuple[int, int]],
        msix_enabled: bool = False,
        msix_table_size: int = 0,
        config_space_size: int = 64,
        sriov_cap: bool = True,
        admin_q_idx: int = 0,
        admin_q_num: int = 0,
        notify_mult: int = 4,
    ) -> None:
        self.offered = offered_features
        self.max_sizes = list(max_sizes)
        self.ram = list(ram)
        self.msix_enabled = msix_enabled
        self.msix_table_size = msix_table_size
        self.sriov_cap = sriov_cap
        self.admin_q_idx = admin_q_idx
        self.admin_q_num = admin_q_num
        self.notify_mult = notify_mult
        self.cfg_bytes = [0] * config_space_size
        self.cfg_gen = 0
        self.cfg_dirty = False
        self.has_bridged = False
        self._reset_dynamic()

    def _reset_dynamic(self) -> None:
        self.status = 0
        self.df_sel = 0
        self.gf_sel = 0
        self.driver_features = 0
        self.features_locked = False
        self.config_msix = VIRTIO_MSI_NO_VECTOR
        self.isr = 0
        self.q_sel = 0
        self.queues = [CleanRoomQueueSlot("pci", i, sz) for i, sz in enumerate(self.max_sizes)]
        self.admin_queues = [
            CleanRoomQueueSlot("pci", self.admin_q_idx + j, ADMIN_QUEUE_MAX_SIZE)
            for j in range(self.admin_q_num)
        ]
        self.active_queues: dict = {}
        self.activated = False
        self.suspend_transition = "NONE"
        self.deferred_cfg = False
        self.pending_cfg: Optional[List[int]] = None
        self.msix_delivered: List[int] = []

    def _admin_vq_active(self) -> bool:
        return (
            has_bit(self.driver_features, FEAT_BIT_ADMIN_VQ)
            and self.features_locked
            and (len(self.queues) <= self.admin_q_idx)
            and (self.admin_q_idx + self.admin_q_num <= U16_MOD)
        )

    def _lookup_queue(self, qi: int) -> Optional[CleanRoomQueueSlot]:
        if 0 <= qi < len(self.queues):
            return self.queues[qi]
        if self._admin_vq_active() and self.admin_q_idx <= qi < self.admin_q_idx + self.admin_q_num:
            return self.admin_queues[qi - self.admin_q_idx]
        return None

    def _all_queue_slots(self) -> List[Tuple[int, CleanRoomQueueSlot]]:
        slots = list(enumerate(self.queues))
        if self._admin_vq_active():
            slots.extend((self.admin_q_idx + j, q) for j, q in enumerate(self.admin_queues))
        return slots

    def _lookup_notify_token(self, vq_tok: int) -> Optional[Tuple[int, CleanRoomQueueSlot]]:
        tok = vq_tok % U16_MOD
        if not has_bit(self.driver_features, FEAT_BIT_NOTIF_CONFIG_DATA):
            q = self._lookup_queue(tok)
            return (tok, q) if (q is not None and q.max_size > 0) else None
        matches = [
            (qi, q)
            for qi, q in self._all_queue_slots()
            if q.max_size > 0 and (q.notif_config_data % U16_MOD) == tok
        ]
        return matches[0] if len(matches) == 1 else None

    @property
    def is_live(self) -> bool:
        return cleanroom_is_live(self.status)

    def _map_msix(self, val: int) -> int:
        v = val % U16_MOD
        if v == VIRTIO_MSI_NO_VECTOR:
            return VIRTIO_MSI_NO_VECTOR
        if v < self.msix_table_size and v < MSIX_MAX_VECTORS:
            return v
        return VIRTIO_MSI_NO_VECTOR

    def _deliver_cfg_irq(self) -> None:
        if self.msix_enabled:
            if self.config_msix != VIRTIO_MSI_NO_VECTOR:
                self.msix_delivered.append(self.config_msix)
        else:
            self.isr |= PCI_ISR_CONFIG

    def _deliver_q_irq(self, qi: int) -> None:
        if self.msix_enabled:
            q = self._lookup_queue(qi)
            if q is not None and q.msix_vector != VIRTIO_MSI_NO_VECTOR:
                self.msix_delivered.append(q.msix_vector)
        else:
            self.isr |= PCI_ISR_QUEUE

    def _read_cfg_le(self, off: int, w: int) -> Optional[int]:
        if w not in (1, 2, 4) or off % w != 0 or off + w > len(self.cfg_bytes):
            return None
        if self.cfg_dirty:
            self.cfg_gen += 1
            self.cfg_dirty = False
        return sum(self.cfg_bytes[off + i] << (8 * i) for i in range(w))

    def _write_cfg_le(self, off: int, w: int, val: int) -> bool:
        if w not in (1, 2, 4) or off % w != 0 or off + w > len(self.cfg_bytes):
            return False
        for i in range(w):
            self.cfg_bytes[off + i] = (val >> (8 * i)) & 0xFF
        return True

    def step(self, token: str) -> str:
        sp = token.split(":")
        op = sp[0]
        if op == "RC":
            off, w = int(sp[1], 0), int(sp[2], 0)
            q = self._lookup_queue(self.q_sel)
            if (off, w) == (PCI_DFSELECT, 4):
                return f"R:{self.df_sel}"
            if (off, w) == (PCI_DF, 4):
                return f"R:{feature_word(self.offered, self.df_sel)}"
            if (off, w) == (PCI_GFSELECT, 4):
                return f"R:{self.gf_sel}"
            if (off, w) == (PCI_GF, 4):
                return f"R:{feature_word(self.driver_features, self.gf_sel)}"
            if (off, w) == (PCI_MSIX_CONFIG, 2):
                return f"R:{self.config_msix}"
            if (off, w) == (PCI_NUM_QUEUES, 2):
                return f"R:{len(self.queues)}"
            if (off, w) == (PCI_STATUS, 1):
                return f"R:{self.status}"
            if (off, w) == (PCI_CFGGENERATION, 1):
                return f"R:{self.cfg_gen % 256}"
            if (off, w) == (PCI_Q_SELECT, 2):
                return f"R:{self.q_sel}"
            if (off, w) == (PCI_Q_SIZE, 2):
                return f"R:{q.size if q else 0}"
            if (off, w) == (PCI_Q_MSIX, 2):
                return f"R:{q.msix_vector if q else VIRTIO_MSI_NO_VECTOR}"
            if (off, w) == (PCI_Q_ENABLE, 2):
                return f"R:{1 if (q and q.enabled) else 0}"
            if (off, w) == (PCI_Q_NOFF, 2):
                return f"R:{q.notify_off if q else 0}"
            if (off, w) == (PCI_Q_DESCLO, 4):
                return f"R:{q.desc_lo if q else 0}"
            if (off, w) == (PCI_Q_DESCHI, 4):
                return f"R:{q.desc_hi if q else 0}"
            if (off, w) == (PCI_Q_DRIVERLO, 4):
                return f"R:{q.drv_lo if q else 0}"
            if (off, w) == (PCI_Q_DRIVERHI, 4):
                return f"R:{q.drv_hi if q else 0}"
            if (off, w) == (PCI_Q_DEVICELO, 4):
                return f"R:{q.dev_lo if q else 0}"
            if (off, w) == (PCI_Q_DEVICEHI, 4):
                return f"R:{q.dev_hi if q else 0}"
            if (off, w) == (PCI_Q_NOTIF_DATA, 2):
                if has_bit(self.driver_features, FEAT_BIT_NOTIF_CONFIG_DATA) and self.features_locked:
                    return f"R:{q.notif_config_data if q else 0}"
                return "E:INVALID_ACCESS"
            if (off, w) == (PCI_Q_RESET, 2):
                if has_bit(self.driver_features, FEAT_BIT_RING_RESET) and self.features_locked:
                    return f"R:{1 if (q and q.resetting) else 0}"
                return "E:INVALID_ACCESS"
            if (off, w) == (PCI_ADMIN_Q_IDX, 2):
                if has_bit(self.driver_features, FEAT_BIT_ADMIN_VQ) and self.features_locked:
                    return f"R:{self.admin_q_idx % U16_MOD}"
                return "E:INVALID_ACCESS"
            if (off, w) == (PCI_ADMIN_Q_NUM, 2):
                if has_bit(self.driver_features, FEAT_BIT_ADMIN_VQ) and self.features_locked:
                    return f"R:{self.admin_q_num % U16_MOD}"
                return "E:INVALID_ACCESS"
            return "E:INVALID_ACCESS"

        if op == "WC":
            off, w, val = int(sp[1], 0), int(sp[2], 0), int(sp[3], 0)
            if (off, w) in (
                (PCI_DF, 4),
                (PCI_NUM_QUEUES, 2),
                (PCI_CFGGENERATION, 1),
                (PCI_Q_NOFF, 2),
                (PCI_Q_NOTIF_DATA, 2),
                (PCI_ADMIN_Q_IDX, 2),
                (PCI_ADMIN_Q_NUM, 2),
            ):
                return "E:READ_ONLY"
            if (off, w) == (PCI_DFSELECT, 4):
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                self.df_sel = val % U32_MOD
                return "OK"
            if (off, w) == (PCI_GFSELECT, 4):
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                self.gf_sel = val % U32_MOD
                return "OK"
            if (off, w) == (PCI_GF, 4):
                can_w = (
                    bool(self.status & STATUS_DRIVER)
                    and not bool(
                        self.status
                        & (STATUS_FEATURES_OK | STATUS_DRIVER_OK | STATUS_SUSPEND | STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET)
                    )
                    and not self.features_locked
                )
                if not can_w:
                    return "E:FEAT_WRITE_DISALLOWED"
                self.driver_features = write_feature_word(self.driver_features, self.gf_sel, val)
                return "OK"
            if (off, w) == (PCI_MSIX_CONFIG, 2):
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                self.config_msix = self._map_msix(val)
                return "OK"
            if (off, w) == (PCI_STATUS, 1):
                acc = cleanroom_device_offered_valid("pci", self.offered, sriov_cap=self.sriov_cap) and cleanroom_driver_accepted_valid(
                    "pci", self.offered, self.driver_features, sriov_cap=self.sriov_cap
                )
                susp_neg = self.features_locked and has_bit(self.driver_features, FEAT_BIT_SUSPEND)
                kind, nxt, err = cleanroom_validate_status_write(self.status, val, acc, suspend_negotiated=susp_neg)
                if kind == "RESET":
                    self._reset_dynamic()
                    return "OK"
                if kind == "ADV":
                    assert nxt is not None
                    self.status = nxt
                    if self.status & STATUS_FEATURES_OK:
                        self.features_locked = True
                    if self.status & STATUS_DRIVER_OK:
                        self.activated = True
                    self.suspend_transition = "NONE"
                    return "OK"
                if kind == "SUSP_REQ":
                    assert nxt is not None
                    self.status = nxt
                    self.suspend_transition = "SUSPENDING"
                    return "OK"
                if kind == "RES_REQ":
                    assert nxt is not None
                    self.status = nxt
                    self.suspend_transition = "RESUMING"
                    return "OK"
                if kind == "FAILED":
                    assert nxt is not None
                    self.status = nxt
                    self.suspend_transition = "NONE"
                    self.deferred_cfg = False
                    self.pending_cfg = None
                    return "OK"
                if kind == "FOK_REJ":
                    return "FOK_REJ"
                return f"E:{err}"
            if (off, w) == (PCI_Q_SELECT, 2):
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                self.q_sel = val % U16_MOD
                return "OK"
            if (off, w) == (PCI_Q_SIZE, 2):
                q = self._lookup_queue(self.q_sel)
                if q is None:
                    return "E:BAD_QSEL"
                if q.enabled:
                    return "E:Q_ALREADY_ENABLED"
                if not q.can_mutate(self.status, self.driver_features):
                    return "E:QCFG_DISALLOWED"
                if not q.size_valid(self.driver_features, val):
                    return "E:BAD_QSIZE"
                q.size = val
                return "OK"
            if (off, w) == (PCI_Q_MSIX, 2):
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                q = self._lookup_queue(self.q_sel)
                if q is None or q.max_size == 0:
                    return "E:BAD_QSEL"
                q.msix_vector = self._map_msix(val)
                return "OK"
            if (off, w) == (PCI_Q_ENABLE, 2):
                if val == 0:
                    return "E:QENABLE_ZERO_FORBIDDEN"
                if val != 1:
                    return "E:BAD_QENABLE_VAL"
                q = self._lookup_queue(self.q_sel)
                if q is None:
                    return "E:BAD_QSEL"
                if q.enabled:
                    return "E:Q_ALREADY_ENABLED"
                if not q.can_mutate(self.status, self.driver_features):
                    return "E:QCFG_DISALLOWED"
                if not (
                    q.size_valid(self.driver_features, q.size)
                    and cleanroom_layout_wf(q.size, q.desc_addr, q.drv_addr, q.dev_addr, self.driver_features, self.ram)
                ):
                    return "E:BAD_QLAYOUT"
                q.enabled = True
                q.resetting = False
                self.active_queues[self.q_sel] = cleanroom_mk_bridged(q, self.driver_features)
                return "OK"
            addr_map = {
                PCI_Q_DESCLO: "desc_lo",
                PCI_Q_DESCHI: "desc_hi",
                PCI_Q_DRIVERLO: "drv_lo",
                PCI_Q_DRIVERHI: "drv_hi",
                PCI_Q_DEVICELO: "dev_lo",
                PCI_Q_DEVICEHI: "dev_hi",
            }
            if w == 4 and off in addr_map:
                q = self._lookup_queue(self.q_sel)
                if q is None:
                    return "E:BAD_QSEL"
                if q.enabled:
                    return "E:Q_ALREADY_ENABLED"
                if not q.can_mutate(self.status, self.driver_features):
                    return "E:QCFG_DISALLOWED"
                setattr(q, addr_map[off], val % U32_MOD)
                return "OK"
            if (off, w) == (PCI_Q_RESET, 2):
                if not has_bit(self.driver_features, FEAT_BIT_RING_RESET) or not self.features_locked:
                    return "E:RING_RESET_UNNEGOTIATED"
                if val != 1:
                    return "E:BAD_QRESET_VAL"
                if not cleanroom_can_reset_queue_status(self.status):
                    return "E:QCFG_DISALLOWED"
                q = self._lookup_queue(self.q_sel)
                if q is None or q.max_size == 0:
                    return "E:BAD_QSEL"
                q.resetting = True
                return "OK"
            return "E:INVALID_ACCESS"

        if op == "ISR":
            v = self.isr
            self.isr = 0
            return f"R:{v}"
        if op == "N":
            w, raw = int(sp[1], 0), int(sp[2], 0)
            if not self.is_live:
                return "E:NOTIFY_BEFORE_DRIVER_OK"
            nd = has_bit(self.driver_features, FEAT_BIT_NOTIFICATION_DATA)
            exp_w = 4 if nd else 2
            if w != exp_w:
                return "E:NOTIFY_WIDTH_MISMATCH"
            if (not nd) and (raw >> 16) != 0:
                return "E:NOTIFY_INACTIVE_Q"
            resolved = self._lookup_notify_token(raw % U16_MOD)
            if resolved is not None and resolved[1].enabled and not resolved[1].resetting:
                q_idx, _ = resolved
                if self.has_bridged:
                    def _sig_nr() -> None:
                        if self.status & STATUS_DRIVER_OK:
                            self._deliver_cfg_irq()
                        self.status |= STATUS_DEVICE_NEEDS_RESET
                        self.suspend_transition = "NONE"
                        self.deferred_cfg = False
                        self.pending_cfg = None

                    aq = self.active_queues.get(q_idx)
                    if aq is None:
                        k_out: Optional[str] = "B_INVALID"
                    elif not aq.is_packed:
                        av_idx = ((raw >> 16) % U16_MOD) if nd else aq.next_avail
                        k_out = cleanroom_step_bridged(
                            ["BS", str(q_idx), "K", str(av_idx)],
                            self.status,
                            self.suspend_transition,
                            self._lookup_queue,
                            self.active_queues,
                            self.ram,
                            self._deliver_q_irq,
                            lambda qslot: (not self.msix_enabled) or (qslot.msix_vector != VIRTIO_MSI_NO_VECTOR),
                            _sig_nr,
                            lambda: (not self.msix_enabled) or (self.config_msix != VIRTIO_MSI_NO_VECTOR),
                        )
                    else:
                        noff = ((raw >> 16) & 0x7FFF) if nd else aq.used_idx
                        nwrap = ("1" if ((raw >> 31) & 1) else "0") if nd else ("1" if aq.used_wrap else "0")
                        k_out = cleanroom_step_bridged(
                            ["BP", str(q_idx), "K", str(noff), nwrap],
                            self.status,
                            self.suspend_transition,
                            self._lookup_queue,
                            self.active_queues,
                            self.ram,
                            self._deliver_q_irq,
                            lambda qslot: (not self.msix_enabled) or (qslot.msix_vector != VIRTIO_MSI_NO_VECTOR),
                            _sig_nr,
                            lambda: (not self.msix_enabled) or (self.config_msix != VIRTIO_MSI_NO_VECTOR),
                        )
                    return cleanroom_fmt_kick_outcome("OK", k_out)
                return "OK"
            return "E:NOTIFY_INACTIVE_Q"
        if op == "RDC":
            off, w = int(sp[1], 0), int(sp[2], 0)
            if self.status & STATUS_FAILED:
                return "E:CFG_DISALLOWED"
            v = self._read_cfg_le(off, w)
            return f"R:{v}" if v is not None else "E:CFG_OOB"
        if op == "WDC":
            off, w, val = int(sp[1], 0), int(sp[2], 0), int(sp[3], 0)
            if not cleanroom_can_write_cfg(self.status):
                return "E:CFG_DISALLOWED"
            return "OK" if self._write_cfg_le(off, w, val) else "E:CFG_OOB"
        if op == "SU":
            qi = int(sp[1], 0)
            if not (self.is_live or cleanroom_is_suspending_drain(self.status, self.suspend_transition)):
                return "E:NOTIFY_BEFORE_DRIVER_OK"
            q = self._lookup_queue(qi)
            if q is not None and q.enabled and not q.resetting:
                self._deliver_q_irq(qi)
                return "OK"
            return "E:NOTIFY_INACTIVE_Q"
        if op == "UC":
            off = int(sp[1], 0)
            hs = sp[2].strip()
            bs = [] if hs in ("", "-", "NONE") else list(bytes.fromhex(hs))
            if cleanroom_is_cfg_change_deferred(self.status, self.suspend_transition):
                base_bytes = self.pending_cfg if self.pending_cfg is not None else self.cfg_bytes
                if off + len(bs) > len(base_bytes):
                    return "E:CFG_OOB"
                new_bytes = list(base_bytes)
                for i, b in enumerate(bs):
                    new_bytes[off + i] = b
                self.pending_cfg = new_bytes
                self.deferred_cfg = True
                return "OK"
            if off + len(bs) > len(self.cfg_bytes):
                return "E:CFG_OOB"
            for i, b in enumerate(bs):
                self.cfg_bytes[off + i] = b
            self.cfg_dirty = True
            if self.is_live:
                self._deliver_cfg_irq()
            return "OK"
        if op == "NR":
            if self.status & STATUS_DRIVER_OK:
                self._deliver_cfg_irq()
            self.status |= STATUS_DEVICE_NEEDS_RESET
            self.suspend_transition = "NONE"
            self.deferred_cfg = False
            self.pending_cfg = None
            return "OK"
        if op == "CQR":
            qi = int(sp[1], 0)
            if not cleanroom_can_reset_queue_status(self.status):
                return "E:QCFG_DISALLOWED"
            q = self._lookup_queue(qi)
            if q is not None and q.resetting:
                q.reset_queue_only()
                self.active_queues.pop(qi, None)
                return "OK"
            return "E:BAD_QSEL"
        if op == "CS":
            ok_b = sp[1] == "1"
            if self.suspend_transition == "SUSPENDING" and self.status == STATUS_SUSPENDING:
                if ok_b:
                    if self.has_bridged and not cleanroom_bridged_drain_ready(self.active_queues, self._lookup_queue):
                        return "E:SUSPEND_DRAIN_INCOMPLETE"
                    self.status = STATUS_SUSPENDED
                    self.suspend_transition = "NONE"
                else:
                    self.status |= STATUS_DEVICE_NEEDS_RESET
                    self.suspend_transition = "NONE"
                    self.deferred_cfg = False
                    self.pending_cfg = None
                    self._deliver_cfg_irq()
                return "OK"
            return "E:SUSPEND_NOT_PENDING"
        if op == "CR":
            ok_b = sp[1] == "1"
            if self.suspend_transition == "RESUMING" and self.status == STATUS_SUSPENDING:
                if ok_b:
                    self.status = 15
                    if self.pending_cfg is not None:
                        self.cfg_bytes = self.pending_cfg
                        self.cfg_dirty = True
                        self.pending_cfg = None
                    self.suspend_transition = "NONE"
                    if self.deferred_cfg:
                        self._deliver_cfg_irq()
                    self.deferred_cfg = False
                else:
                    self.status |= STATUS_DEVICE_NEEDS_RESET
                    self.suspend_transition = "NONE"
                    self.deferred_cfg = False
                    self.pending_cfg = None
                    self._deliver_cfg_irq()
                return "OK"
            return "E:SUSPEND_NOT_PENDING"
        if op == "NB":
            bar_off, w, rv = int(sp[1], 0), int(sp[2], 0), int(sp[3], 0)
            nd = has_bit(self.driver_features, FEAT_BIT_NOTIFICATION_DATA)
            exp_w = 4 if nd else 2
            tok = rv % U16_MOD
            if w != exp_w or (not nd and (rv >> 16) != 0) or bar_off + w > 4096:
                return "E:BAD_NOTIFY_BAR"
            if not has_bit(self.driver_features, FEAT_BIT_NOTIF_CONFIG_DATA):
                q = self._lookup_queue(tok)
                if q is not None and q.max_size > 0 and bar_off == q.notify_off * self.notify_mult:
                    return f"NB:{tok}"
                return "E:BAD_NOTIFY_BAR"
            matches = [
                qi
                for qi, q in self._all_queue_slots()
                if q.max_size > 0
                and (q.notif_config_data % U16_MOD) == tok
                and bar_off == q.notify_off * self.notify_mult
            ]
            return f"NB:{matches[0]}" if len(matches) == 1 else "E:BAD_NOTIFY_BAR"
        if op in ("BS", "BP"):
            def _sig_nr() -> None:
                if self.status & STATUS_DRIVER_OK:
                    self._deliver_cfg_irq()
                self.status |= STATUS_DEVICE_NEEDS_RESET
                self.suspend_transition = "NONE"
                self.deferred_cfg = False
                self.pending_cfg = None

            return cleanroom_step_bridged(
                sp,
                self.status,
                self.suspend_transition,
                self._lookup_queue,
                self.active_queues,
                self.ram,
                self._deliver_q_irq,
                lambda qslot: (not self.msix_enabled) or (qslot.msix_vector != VIRTIO_MSI_NO_VECTOR),
                _sig_nr,
                lambda: (not self.msix_enabled) or (self.config_msix != VIRTIO_MSI_NO_VECTOR),
            )
        raise ValueError(f"Unsupported PCI op: {token}")

    def run(self, steps: List[str]) -> str:
        self.has_bridged = any(st.split(":", 1)[0] in ("BS", "BP") for st in steps)
        outs = [self.step(st) for st in steps]
        q_str = (
            ",".join(
                f"{q.size}:{int(q.enabled)}:{int(q.resetting)}:{hex(q.desc_addr)}:{hex(q.drv_addr)}:{hex(q.dev_addr)}:{q.msix_vector}"
                for q in self.queues
            )
            if self.queues
            else "-"
        )
        m_str = ",".join(str(x) for x in self.msix_delivered) if self.msix_delivered else "-"
        o_str = ",".join(outs) if outs else "-"
        return (
            f"RES|{self.status}|{hex(self.driver_features)}|{int(self.features_locked)}|"
            f"{int(self.activated)}|{self.isr}|{self.cfg_gen % 256}|{self.config_msix}|"
            f"{q_str}|{m_str}|{o_str}"
        )


class CleanRoomMmioTransport:
    """Clean-room OASIS VIRTIO 1.4 §4.2 MMIO Transport State Machine."""

    def __init__(
        self,
        offered_features: int,
        max_sizes: List[int],
        ram: List[Tuple[int, int]],
        device_id: int = 1,
        vendor_id: int = 0,
        config_space_size: int = 64,
        shm_regions: Optional[List[Tuple[int, int]]] = None,
    ) -> None:
        self.offered = offered_features
        self.max_sizes = list(max_sizes)
        self.ram = list(ram)
        self.device_id = device_id
        self.vendor_id = vendor_id
        self.shm_regions = list(shm_regions or [])
        self.cfg_bytes = [0] * config_space_size
        self.cfg_gen = 0
        self.cfg_dirty = False
        self.has_bridged = False
        self._reset_dynamic()

    def _reset_dynamic(self) -> None:
        self.status = 0
        self.df_sel = 0
        self.df_sel_w = False
        self.gf_sel = 0
        self.gf_sel_w = False
        self.driver_features = 0
        self.features_locked = False
        self.int_status = 0
        self.q_sel = 0
        self.shm_sel = 0
        self.queues = [CleanRoomQueueSlot("mmio", i, sz) for i, sz in enumerate(self.max_sizes)]
        self.active_queues: dict = {}
        self.activated = False
        self.suspend_transition = "NONE"
        self.deferred_cfg = False
        self.pending_cfg: Optional[List[int]] = None

    def _lookup_queue(self, qi: int) -> Optional[CleanRoomQueueSlot]:
        return self.queues[qi] if 0 <= qi < len(self.queues) else None

    @property
    def is_live(self) -> bool:
        return cleanroom_is_live(self.status)

    def _read_cfg_le(self, off: int, w: int) -> Optional[int]:
        if w not in (1, 2, 4) or off % w != 0 or off + w > len(self.cfg_bytes):
            return None
        if self.cfg_dirty:
            self.cfg_gen += 1
            self.cfg_dirty = False
        return sum(self.cfg_bytes[off + i] << (8 * i) for i in range(w))

    def _write_cfg_le(self, off: int, w: int, val: int) -> bool:
        if w not in (1, 2, 4) or off % w != 0 or off + w > len(self.cfg_bytes):
            return False
        for i in range(w):
            self.cfg_bytes[off + i] = (val >> (8 * i)) & 0xFF
        return True

    def step(self, token: str) -> str:
        sp = token.split(":")
        op = sp[0]
        if op == "R":
            off, w = int(sp[1], 0), int(sp[2], 0)
            if self.device_id == 0:
                if off not in (MMIO_MAGIC, MMIO_VERSION, MMIO_DEVICE_ID):
                    return "E:PLACEHOLDER_DEVICE"
                if w != 4 or off % 4 != 0:
                    return "E:BAD_WIDTH_OR_ALIGN"
                if off == MMIO_MAGIC:
                    return f"R:{MMIO_MAGIC_CONST}"
                if off == MMIO_VERSION:
                    return f"R:{MMIO_VERSION_MODERN}"
                return "R:0"
            if off >= MMIO_CONFIG_BASE:
                if self.status & STATUS_FAILED:
                    return "E:CFG_DISALLOWED"
                v = self._read_cfg_le(off - MMIO_CONFIG_BASE, w)
                return f"R:{v}" if v is not None else "E:CFG_OOB"
            if w != 4 or off % 4 != 0:
                return "E:BAD_WIDTH_OR_ALIGN"
            q = self.queues[self.q_sel] if self.q_sel < len(self.queues) else None
            if off == MMIO_MAGIC:
                return f"R:{MMIO_MAGIC_CONST}"
            if off == MMIO_VERSION:
                return f"R:{MMIO_VERSION_MODERN}"
            if off == MMIO_DEVICE_ID:
                return f"R:{self.device_id}"
            if off == MMIO_VENDOR_ID:
                return f"R:{self.vendor_id}"
            if off == MMIO_DEVICE_FEATURES:
                return f"R:{feature_word(self.offered, self.df_sel)}"
            if off == MMIO_QUEUE_SIZE_MAX:
                return f"R:{q.max_size if q else 0}"
            if off == MMIO_QUEUE_READY:
                return f"R:{1 if (q and q.enabled) else 0}"
            if off == MMIO_INTERRUPT_STATUS:
                return f"R:{self.int_status}"
            if off == MMIO_STATUS:
                return f"R:{self.status}"
            if off in (MMIO_SHM_LEN_LOW, MMIO_SHM_LEN_HIGH, MMIO_SHM_BASE_LOW, MMIO_SHM_BASE_HIGH):
                if self.shm_sel >= len(self.shm_regions):
                    return f"R:{MMIO_SHM_UNIMPL}"
                base, length = self.shm_regions[self.shm_sel]
                if off == MMIO_SHM_LEN_LOW:
                    return f"R:{length % U32_MOD}"
                if off == MMIO_SHM_LEN_HIGH:
                    return f"R:{(length >> 32) % U32_MOD}"
                if off == MMIO_SHM_BASE_LOW:
                    return f"R:{base % U32_MOD}"
                return f"R:{(base >> 32) % U32_MOD}"
            if off == MMIO_QUEUE_RESET:
                if has_bit(self.driver_features, FEAT_BIT_RING_RESET) and self.features_locked:
                    return f"R:{1 if (q and q.resetting) else 0}"
                return "E:RING_RESET_UNNEGOTIATED"
            if off == MMIO_CONFIG_GENERATION:
                return f"R:{self.cfg_gen % U32_MOD}"
            if off in (
                MMIO_DEVICE_FEATURES_SEL,
                MMIO_DRIVER_FEATURES,
                MMIO_DRIVER_FEATURES_SEL,
                MMIO_QUEUE_SEL,
                MMIO_QUEUE_SIZE,
                MMIO_QUEUE_NOTIFY,
                MMIO_INTERRUPT_ACK,
                MMIO_QUEUE_DESC_LOW,
                MMIO_QUEUE_DESC_HIGH,
                MMIO_QUEUE_DRIVER_LOW,
                MMIO_QUEUE_DRIVER_HIGH,
                MMIO_QUEUE_DEVICE_LOW,
                MMIO_QUEUE_DEVICE_HIGH,
                MMIO_SHM_SEL,
            ):
                return "E:READ_WRITE_ONLY"
            return "E:UNKNOWN_REG"

        if op == "W":
            off, w, val = int(sp[1], 0), int(sp[2], 0), int(sp[3], 0)
            if self.device_id == 0:
                return "E:PLACEHOLDER_DEVICE"
            if off >= MMIO_CONFIG_BASE:
                if not cleanroom_can_write_cfg(self.status):
                    return "E:CFG_DISALLOWED"
                return "OK" if self._write_cfg_le(off - MMIO_CONFIG_BASE, w, val) else "E:CFG_OOB"
            if w != 4 or off % 4 != 0:
                return "E:BAD_WIDTH_OR_ALIGN"
            word = val % U32_MOD
            if off in (
                MMIO_MAGIC,
                MMIO_VERSION,
                MMIO_DEVICE_ID,
                MMIO_VENDOR_ID,
                MMIO_DEVICE_FEATURES,
                MMIO_QUEUE_SIZE_MAX,
                MMIO_INTERRUPT_STATUS,
                MMIO_SHM_LEN_LOW,
                MMIO_SHM_LEN_HIGH,
                MMIO_SHM_BASE_LOW,
                MMIO_SHM_BASE_HIGH,
                MMIO_CONFIG_GENERATION,
            ):
                return "E:WRITE_READ_ONLY"
            if off == MMIO_DEVICE_FEATURES_SEL:
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                self.df_sel = word
                self.df_sel_w = True
                return "OK"
            if off == MMIO_DRIVER_FEATURES:
                can_w = (
                    bool(self.status & STATUS_DRIVER)
                    and not bool(
                        self.status
                        & (STATUS_FEATURES_OK | STATUS_DRIVER_OK | STATUS_SUSPEND | STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET)
                    )
                    and not self.features_locked
                )
                if not can_w:
                    return "E:FEAT_WRITE_DISALLOWED"
                self.driver_features = write_feature_word(self.driver_features, self.gf_sel, word)
                return "OK"
            if off == MMIO_DRIVER_FEATURES_SEL:
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                self.gf_sel = word
                self.gf_sel_w = True
                return "OK"
            if off == MMIO_QUEUE_SEL:
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                self.q_sel = word
                return "OK"
            if off == MMIO_QUEUE_SIZE:
                if self.q_sel >= len(self.queues):
                    return "E:BAD_QSEL"
                q = self.queues[self.q_sel]
                if q.enabled:
                    return "E:Q_ALREADY_READY"
                if not q.can_mutate(self.status, self.driver_features):
                    return "E:QCFG_DISALLOWED"
                if not q.size_valid(self.driver_features, word):
                    return "E:BAD_QSIZE"
                q.size = word
                self.active_queues.pop(self.q_sel, None)
                return "OK"
            if off == MMIO_QUEUE_READY:
                if self.q_sel >= len(self.queues):
                    return "E:BAD_QSEL"
                q = self.queues[self.q_sel]
                if word == 0:
                    if (
                        q.max_size == 0
                        or q.resetting
                        or not (self.status & STATUS_FEATURES_OK)
                        or (self.status & (STATUS_SUSPEND | STATUS_FAILED | STATUS_DEVICE_NEEDS_RESET))
                    ):
                        return "E:QCFG_DISALLOWED"
                    q.enabled = False
                    return "OK"
                if word == 1:
                    if q.enabled:
                        return "E:Q_ALREADY_READY"
                    if not q.can_mutate(self.status, self.driver_features):
                        return "E:QCFG_DISALLOWED"
                    if not (
                        q.size_valid(self.driver_features, q.size)
                        and cleanroom_layout_wf(q.size, q.desc_addr, q.drv_addr, q.dev_addr, self.driver_features, self.ram)
                    ):
                        return "E:BAD_QLAYOUT"
                    q.enabled = True
                    q.resetting = False
                    ex = self.active_queues.get(self.q_sel)
                    if ex is None or not (
                        ex.is_packed == has_bit(self.driver_features, FEAT_BIT_RING_PACKED)
                        and ex.size == q.size
                        and ex.desc_addr == q.desc_addr
                        and ex.drv_addr == q.drv_addr
                        and ex.dev_addr == q.dev_addr
                        and ex.event_idx == has_bit(self.driver_features, FEAT_BIT_EVENT_IDX)
                        and ex.in_order == has_bit(self.driver_features, FEAT_BIT_IN_ORDER)
                    ):
                        self.active_queues[self.q_sel] = cleanroom_mk_bridged(q, self.driver_features)
                    return "OK"
                return "E:BAD_QREADY_VAL"
            if off == MMIO_QUEUE_NOTIFY:
                if not self.is_live:
                    return "E:NOTIFY_BEFORE_DRIVER_OK"
                nd = has_bit(self.driver_features, FEAT_BIT_NOTIFICATION_DATA)
                vq_id = (word % U16_MOD) if nd else word
                if (
                    (nd or (word >> 16) == 0)
                    and vq_id < len(self.queues)
                    and self.queues[vq_id].max_size > 0
                    and self.queues[vq_id].enabled
                    and not self.queues[vq_id].resetting
                ):
                    if self.has_bridged:
                        def _deliver_used(_qi: int) -> None:
                            self.int_status |= MMIO_INT_USED

                        def _sig_nr() -> None:
                            if self.status & STATUS_DRIVER_OK:
                                self.int_status |= MMIO_INT_CONFIG
                            self.status |= STATUS_DEVICE_NEEDS_RESET
                            self.suspend_transition = "NONE"
                            self.deferred_cfg = False
                            self.pending_cfg = None

                        aq = self.active_queues.get(vq_id)
                        if aq is None:
                            k_out_m: Optional[str] = "B_INVALID"
                        elif not aq.is_packed:
                            av_idx = ((word >> 16) % U16_MOD) if nd else aq.next_avail
                            k_out_m = cleanroom_step_bridged(
                                ["BS", str(vq_id), "K", str(av_idx)],
                                self.status,
                                self.suspend_transition,
                                self._lookup_queue,
                                self.active_queues,
                                self.ram,
                                _deliver_used,
                                lambda _qslot: True,
                                _sig_nr,
                                lambda: True,
                            )
                        else:
                            noff = ((word >> 16) & 0x7FFF) if nd else aq.used_idx
                            nwrap = ("1" if ((word >> 31) & 1) else "0") if nd else ("1" if aq.used_wrap else "0")
                            k_out_m = cleanroom_step_bridged(
                                ["BP", str(vq_id), "K", str(noff), nwrap],
                                self.status,
                                self.suspend_transition,
                                self._lookup_queue,
                                self.active_queues,
                                self.ram,
                                _deliver_used,
                                lambda _qslot: True,
                                _sig_nr,
                                lambda: True,
                            )
                        return cleanroom_fmt_kick_outcome("OK", k_out_m)
                    return "OK"
                return "E:NOTIFY_INACTIVE_Q"
            if off == MMIO_INTERRUPT_ACK:
                if (word & MMIO_INT_KNOWN) != word:
                    return "E:BAD_INT_ACK"
                self.int_status &= MMIO_INT_KNOWN ^ word
                return "OK"
            if off == MMIO_STATUS:
                acc = cleanroom_device_offered_valid("mmio", self.offered) and cleanroom_driver_accepted_valid(
                    "mmio", self.offered, self.driver_features
                )
                susp_neg = self.features_locked and has_bit(self.driver_features, FEAT_BIT_SUSPEND)
                kind, nxt, err = cleanroom_validate_status_write(self.status, word, acc, suspend_negotiated=susp_neg)
                if kind == "RESET":
                    self._reset_dynamic()
                    return "OK"
                if kind == "ADV":
                    assert nxt is not None
                    self.status = nxt
                    if self.status & STATUS_FEATURES_OK:
                        self.features_locked = True
                    if self.status & STATUS_DRIVER_OK:
                        self.activated = True
                    self.suspend_transition = "NONE"
                    return "OK"
                if kind == "SUSP_REQ":
                    assert nxt is not None
                    self.status = nxt
                    self.suspend_transition = "SUSPENDING"
                    return "OK"
                if kind == "RES_REQ":
                    assert nxt is not None
                    self.status = nxt
                    self.suspend_transition = "RESUMING"
                    return "OK"
                if kind == "FAILED":
                    assert nxt is not None
                    self.status = nxt
                    self.suspend_transition = "NONE"
                    self.deferred_cfg = False
                    self.pending_cfg = None
                    return "OK"
                if kind == "FOK_REJ":
                    return "FOK_REJ"
                return f"E:{err}"
            addr_map = {
                MMIO_QUEUE_DESC_LOW: "desc_lo",
                MMIO_QUEUE_DESC_HIGH: "desc_hi",
                MMIO_QUEUE_DRIVER_LOW: "drv_lo",
                MMIO_QUEUE_DRIVER_HIGH: "drv_hi",
                MMIO_QUEUE_DEVICE_LOW: "dev_lo",
                MMIO_QUEUE_DEVICE_HIGH: "dev_hi",
            }
            if off in addr_map:
                if self.q_sel >= len(self.queues):
                    return "E:BAD_QSEL"
                q = self.queues[self.q_sel]
                if q.enabled:
                    return "E:Q_ALREADY_READY"
                if not q.can_mutate(self.status, self.driver_features):
                    return "E:QCFG_DISALLOWED"
                setattr(q, addr_map[off], word)
                self.active_queues.pop(self.q_sel, None)
                return "OK"
            if off == MMIO_SHM_SEL:
                if self.status & STATUS_SUSPEND:
                    return "E:CFG_DISALLOWED"
                self.shm_sel = word
                return "OK"
            if off == MMIO_QUEUE_RESET:
                if not has_bit(self.driver_features, FEAT_BIT_RING_RESET) or not self.features_locked:
                    return "E:RING_RESET_UNNEGOTIATED"
                if word != 1:
                    return "E:BAD_QRESET_VAL"
                if not cleanroom_can_reset_queue_status(self.status):
                    return "E:QCFG_DISALLOWED"
                if self.q_sel >= len(self.queues) or self.queues[self.q_sel].max_size == 0:
                    return "E:BAD_QSEL"
                self.queues[self.q_sel].resetting = True
                return "OK"
            return "E:UNKNOWN_REG"

        if op == "SU":
            qi = int(sp[1], 0)
            if not (self.is_live or cleanroom_is_suspending_drain(self.status, self.suspend_transition)):
                return "E:NOTIFY_BEFORE_DRIVER_OK"
            if qi < len(self.queues) and self.queues[qi].enabled and not self.queues[qi].resetting:
                self.int_status |= MMIO_INT_USED
                return "OK"
            return "E:NOTIFY_INACTIVE_Q"
        if op == "UC":
            off = int(sp[1], 0)
            hs = sp[2].strip()
            bs = [] if hs in ("", "-", "NONE") else list(bytes.fromhex(hs))
            if self.device_id == 0:
                return "E:PLACEHOLDER_DEVICE"
            if cleanroom_is_cfg_change_deferred(self.status, self.suspend_transition):
                base_bytes = self.pending_cfg if self.pending_cfg is not None else self.cfg_bytes
                if off + len(bs) > len(base_bytes):
                    return "E:CFG_OOB"
                new_bytes = list(base_bytes)
                for i, b in enumerate(bs):
                    new_bytes[off + i] = b
                self.pending_cfg = new_bytes
                self.deferred_cfg = True
                return "OK"
            if off + len(bs) > len(self.cfg_bytes):
                return "E:CFG_OOB"
            for i, b in enumerate(bs):
                self.cfg_bytes[off + i] = b
            self.cfg_dirty = True
            if self.is_live:
                self.int_status |= MMIO_INT_CONFIG
            return "OK"
        if op == "NR":
            if self.status & STATUS_DRIVER_OK:
                self.int_status |= MMIO_INT_CONFIG
            self.status |= STATUS_DEVICE_NEEDS_RESET
            self.suspend_transition = "NONE"
            self.deferred_cfg = False
            self.pending_cfg = None
            return "OK"
        if op == "CQR":
            qi = int(sp[1], 0)
            if not cleanroom_can_reset_queue_status(self.status):
                return "E:QCFG_DISALLOWED"
            if qi < len(self.queues) and self.queues[qi].resetting:
                self.queues[qi].reset_queue_only()
                self.active_queues.pop(qi, None)
                return "OK"
            return "E:BAD_QSEL"
        if op == "CS":
            ok_b = sp[1] == "1"
            if self.suspend_transition == "SUSPENDING" and self.status == STATUS_SUSPENDING:
                if ok_b:
                    if self.has_bridged and not cleanroom_bridged_drain_ready(self.active_queues, self._lookup_queue):
                        return "E:SUSPEND_DRAIN_INCOMPLETE"
                    self.status = STATUS_SUSPENDED
                    self.suspend_transition = "NONE"
                else:
                    self.status |= STATUS_DEVICE_NEEDS_RESET
                    self.int_status |= MMIO_INT_CONFIG
                    self.suspend_transition = "NONE"
                    self.deferred_cfg = False
                    self.pending_cfg = None
                return "OK"
            return "E:SUSPEND_NOT_PENDING"
        if op == "CR":
            ok_b = sp[1] == "1"
            if self.suspend_transition == "RESUMING" and self.status == STATUS_SUSPENDING:
                if ok_b:
                    self.status = 15
                    if self.pending_cfg is not None:
                        self.cfg_bytes = self.pending_cfg
                        self.cfg_dirty = True
                        self.pending_cfg = None
                    if self.deferred_cfg:
                        self.int_status |= MMIO_INT_CONFIG
                    self.suspend_transition = "NONE"
                    self.deferred_cfg = False
                else:
                    self.status |= STATUS_DEVICE_NEEDS_RESET
                    self.int_status |= MMIO_INT_CONFIG
                    self.suspend_transition = "NONE"
                    self.deferred_cfg = False
                    self.pending_cfg = None
                return "OK"
            return "E:SUSPEND_NOT_PENDING"
        if op == "PROBE":
            mag, ver, did = int(sp[1], 0), int(sp[2], 0), int(sp[3], 0)
            if mag != MMIO_MAGIC_CONST:
                return "PROBE_BAD_MAGIC"
            if ver != MMIO_VERSION_MODERN:
                return "PROBE_BAD_VERSION"
            if did == 0:
                return "PROBE_PLACEHOLDER"
            return f"PROBE_OK:{did}"
        if op == "DCHK":
            is_w = sp[1] == "W"
            off, w = int(sp[2], 0), int(sp[3], 0)
            if self.device_id == 0:
                ok = (not is_w) and (off in (MMIO_MAGIC, MMIO_VERSION, MMIO_DEVICE_ID)) and w == 4
            elif off >= MMIO_CONFIG_BASE:
                ok = (
                    w in (1, 2, 4)
                    and off % w == 0
                    and (off - MMIO_CONFIG_BASE) + w <= len(self.cfg_bytes)
                    and (
                        cleanroom_can_write_cfg(self.status)
                        if is_w
                        else (not bool(self.status & STATUS_FAILED))
                    )
                )
            elif w != 4 or off % 4 != 0:
                ok = False
            else:
                sel_ok = (self.df_sel_w if (not is_w and off == MMIO_DEVICE_FEATURES) else True) and (
                    self.gf_sel_w if (is_w and off == MMIO_DRIVER_FEATURES) else True
                )
                if is_w:
                    if off in (MMIO_STATUS, MMIO_INTERRUPT_ACK):
                        dir_ok = True
                    elif bool(self.status & STATUS_SUSPEND):
                        dir_ok = False
                    elif off == MMIO_QUEUE_RESET:
                        dir_ok = (
                            cleanroom_can_reset_queue_status(self.status)
                            and has_bit(self.driver_features, FEAT_BIT_RING_RESET)
                            and self.features_locked
                        )
                    else:
                        dir_ok = off in (
                            MMIO_DEVICE_FEATURES_SEL, MMIO_DRIVER_FEATURES, MMIO_DRIVER_FEATURES_SEL,
                            MMIO_QUEUE_SEL, MMIO_QUEUE_SIZE, MMIO_QUEUE_READY, MMIO_QUEUE_NOTIFY,
                            MMIO_QUEUE_DESC_LOW, MMIO_QUEUE_DESC_HIGH,
                            MMIO_QUEUE_DRIVER_LOW, MMIO_QUEUE_DRIVER_HIGH, MMIO_QUEUE_DEVICE_LOW,
                            MMIO_QUEUE_DEVICE_HIGH, MMIO_SHM_SEL,
                        )
                else:
                    if off == MMIO_QUEUE_RESET:
                        dir_ok = has_bit(self.driver_features, FEAT_BIT_RING_RESET) and self.features_locked
                    else:
                        dir_ok = off in (
                            MMIO_MAGIC, MMIO_VERSION, MMIO_DEVICE_ID, MMIO_VENDOR_ID,
                            MMIO_DEVICE_FEATURES, MMIO_QUEUE_SIZE_MAX, MMIO_QUEUE_READY,
                            MMIO_INTERRUPT_STATUS, MMIO_STATUS, MMIO_SHM_LEN_LOW, MMIO_SHM_LEN_HIGH,
                            MMIO_SHM_BASE_LOW, MMIO_SHM_BASE_HIGH, MMIO_CONFIG_GENERATION,
                        )
                ok = dir_ok and sel_ok
            return f"DCHK:{int(ok)}"
        if op in ("BS", "BP"):
            def _deliver_used(_qi: int) -> None:
                self.int_status |= MMIO_INT_USED

            def _sig_nr() -> None:
                if self.status & STATUS_DRIVER_OK:
                    self.int_status |= MMIO_INT_CONFIG
                self.status |= STATUS_DEVICE_NEEDS_RESET
                self.suspend_transition = "NONE"
                self.deferred_cfg = False
                self.pending_cfg = None

            return cleanroom_step_bridged(
                sp,
                self.status,
                self.suspend_transition,
                self._lookup_queue,
                self.active_queues,
                self.ram,
                _deliver_used,
                lambda _qslot: True,
                _sig_nr,
                lambda: True,
            )
        raise ValueError(f"Unsupported MMIO op: {token}")

    def run(self, steps: List[str]) -> str:
        self.has_bridged = any(st.split(":", 1)[0] in ("BS", "BP") for st in steps)
        outs = [self.step(st) for st in steps]
        q_str = (
            ",".join(
                f"{q.size}:{int(q.enabled)}:{int(q.resetting)}:{hex(q.desc_addr)}:{hex(q.drv_addr)}:{hex(q.dev_addr)}"
                for q in self.queues
            )
            if self.queues
            else "-"
        )
        o_str = ",".join(outs) if outs else "-"
        return (
            f"RES|{self.status}|{hex(self.driver_features)}|{int(self.features_locked)}|"
            f"{int(self.activated)}|{self.int_status}|{self.cfg_gen % U32_MOD}|"
            f"{self.q_sel}|{q_str}|{o_str}"
        )


def _run_oracle_batch(lines: List[str]) -> List[str]:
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


class TestIndependentTransportSimulator(unittest.TestCase):
    DEFAULT_RAM: List[Tuple[int, int]] = [(0, 0x2000_0000), (0x1_0000_0000, 0x2000_0000)]

    def test_cleanroom_pci_notif_config_data_all_four_combinations(self) -> None:
        ram_str = ";".join(f"{hex(a)},{hex(l)}" for a, l in self.DEFAULT_RAM)
        queries: List[str] = []
        expected: List[str] = []
        for nd in (False, True):
            for ncd in (False, True):
                for packed in (False, True):
                    offered = (
                        FEAT_VERSION_1
                        | (FEAT_RING_PACKED if packed else 0)
                        | (FEAT_NOTIFICATION_DATA if nd else 0)
                        | (FEAT_NOTIF_CONFIG_DATA if ncd else 0)
                    )
                    feat_hi = (offered >> 32) & 0xFFFFFFFF
                    q_sz = 12 if packed else 8
                    dev_off = 0x2010 if packed else 0x3000
                    w_ok = 4 if nd else 2
                    w_bad = 2 if nd else 4
                    pay = encode_driver_notify(
                        token=0,
                        has_notif_data=nd,
                        is_packed=packed,
                        split_avail_idx=7,
                        packed_next_off=5,
                        packed_next_wrap=True,
                    )
                    steps = [
                        "WC:0x14:1:1",
                        "WC:0x14:1:3",
                        "WC:0x08:4:1",
                        f"WC:0x0C:4:{hex(feat_hi)}",
                        "WC:0x14:1:11",
                        "WC:0x16:2:0",
                        f"WC:0x18:2:{q_sz}",
                        "WC:0x24:4:1",
                        "WC:0x20:4:0x1000",
                        "WC:0x2C:4:1",
                        "WC:0x28:4:0x2000",
                        "WC:0x34:4:1",
                        f"WC:0x30:4:{hex(dev_off)}",
                        "WC:0x1C:2:1",
                        "RC:0x38:2",
                        "WC:0x14:1:15",
                        f"N:{w_bad}:{hex(pay)}",
                        f"N:{w_ok}:{hex(pay)}",
                    ]
                    sim = CleanRoomPciTransport(offered, [16, 8], self.DEFAULT_RAM, msix_enabled=False, msix_table_size=0)
                    expected.append(sim.run(steps))
                    queries.append(
                        f"TRANSPORT_PCI_TRACE|{hex(offered)}|16,8|{ram_str}|0|0|{';'.join(steps)}"
                    )
        actual = _run_oracle_batch(queries)
        self.assertEqual(actual, expected)

    def test_cleanroom_mmio_forbids_pci_only_features_and_enforces_w1c_and_ready_toggle(self) -> None:
        ram_str = ";".join(f"{hex(a)},{hex(l)}" for a, l in self.DEFAULT_RAM)
        queries: List[str] = []
        expected: List[str] = []
        for pci_feat in (FEAT_SR_IOV, FEAT_NOTIF_CONFIG_DATA, FEAT_ADMIN_VQ):
            offered = FEAT_VERSION_1 | pci_feat
            feat_hi = (offered >> 32) & 0xFFFFFFFF
            steps = ["W:0x70:4:1", "W:0x70:4:3", "W:0x24:4:1", f"W:0x20:4:{hex(feat_hi)}", "W:0x70:4:11"]
            sim = CleanRoomMmioTransport(offered, [16], self.DEFAULT_RAM)
            expected.append(sim.run(steps))
            queries.append(f"TRANSPORT_MMIO_TRACE|{hex(offered)}|16|{ram_str}|{';'.join(steps)}")

        # W1C InterruptACK + QueueReady=0 stop/reconfigure + 32-bit non-truncation
        offered = FEAT_VERSION_1 | FEAT_RING_RESET
        steps_w1c = [
            "W:0x70:4:1",
            "W:0x70:4:3",
            "W:0x24:4:1",
            "W:0x20:4:0x101",
            "W:0x70:4:11",
            "W:0x30:4:0",
            "W:0x38:4:0x10008",  # 32-bit non-truncation rejected
            "W:0x38:4:8",
            "W:0x84:4:1",
            "W:0x80:4:0x1000",
            "W:0x94:4:1",
            "W:0x90:4:0x2000",
            "W:0xA4:4:1",
            "W:0xA0:4:0x3000",
            "W:0x44:4:1",
            "W:0x70:4:15",
            "SU:0",
            "UC:0:deadbeef",
            "R:0x60:4",
            "W:0x64:4:4",  # undefined ACK bit rejected
            "W:0x64:4:1",  # clear bit 0 only
            "R:0x60:4",
            "W:0x44:4:0",  # pause queue 0
            "W:0x38:4:4",  # resize while stopped (RING_RESET negotiated)
            "W:0x44:4:1",  # resume queue 0
            "W:0x70:4:0x100",  # 32-bit status non-truncation rejected
            "W:0x30:4:0x10000",  # 32-bit queue_sel non-truncation -> OOB
            "R:0x34:4",
        ]
        sim_w1c = CleanRoomMmioTransport(offered, [16, 8], self.DEFAULT_RAM)
        expected.append(sim_w1c.run(steps_w1c))
        queries.append(f"TRANSPORT_MMIO_TRACE|{hex(offered)}|16,8|{ram_str}|{';'.join(steps_w1c)}")

        actual = _run_oracle_batch(queries)
        self.assertEqual(actual, expected)

    def test_cleanroom_520_randomized_multiqueue_pci_and_mmio_differential(self) -> None:
        """Cross-check >= 520 randomized multi-queue PCI & MMIO traces with 0 discrepancies."""
        ram_str = ";".join(f"{hex(a)},{hex(l)}" for a, l in self.DEFAULT_RAM)
        rng = random.Random(0x51A2_2026)
        queries: List[str] = []
        expected: List[str] = []
        num_traces = 540

        for idx in range(num_traces):
            is_pci = (idx % 2) == 0
            packed = rng.choice([False, True])
            ring_reset = rng.choice([False, True])
            notif_data = rng.choice([False, True])
            notif_cfg = rng.choice([False, True]) if is_pci else False
            offered = (
                FEAT_VERSION_1
                | FEAT_EVENT_IDX
                | (FEAT_RING_PACKED if packed else 0)
                | (FEAT_RING_RESET if ring_reset else 0)
                | (FEAT_NOTIFICATION_DATA if notif_data else 0)
                | (FEAT_NOTIF_CONFIG_DATA if notif_cfg else 0)
            )
            num_qs = rng.choice([2, 3])
            max_sizes = [rng.choice([8, 16, 32]) for _ in range(num_qs)]
            max_sz_str = ",".join(str(x) for x in max_sizes)
            feat_lo = offered & 0xFFFFFFFF
            feat_hi = (offered >> 32) & 0xFFFFFFFF

            if is_pci:
                msix_en = rng.choice([False, True])
                msix_cnt = rng.choice([2, 4]) if msix_en else 0
                steps: List[str] = ["WC:0x14:1:1", "WC:0x14:1:3"]
                if rng.random() < 0.92:
                    steps.extend([
                        "WC:0x08:4:0",
                        f"WC:0x0C:4:{hex(feat_lo)}",
                        "WC:0x08:4:1",
                        f"WC:0x0C:4:{hex(feat_hi)}",
                    ])
                steps.append("WC:0x14:1:11")
                if msix_en:
                    steps.append(f"WC:0x10:2:{rng.choice([0, 1, 9, 0xFFFF])}")
                # Configure each queue with randomized 32-bit Hi/Lo write order and high 64-bit GPAs
                for qi, msz in enumerate(max_sizes):
                    qsz = rng.choice([3, 6, 7, 8]) if packed else rng.choice([4, 8])
                    qsz = min(qsz, msz)
                    hi = rng.choice([0, 1])
                    base = 0x10000 + qi * 0x10000
                    drv_off = base + 0x2000
                    dev_off = base + (0x2010 if packed else 0x4000)
                    steps.append(f"WC:0x16:2:{qi}")
                    steps.append(f"WC:0x18:2:{qsz}")
                    if msix_en:
                        steps.append(f"WC:0x1A:2:{rng.choice([0, 1, 2, 7, 0xFFFF])}")
                    if rng.random() < 0.5:
                        # Hi-before-Lo
                        steps.extend([
                            f"WC:0x24:4:{hi}",
                            f"WC:0x20:4:{hex(base)}",
                            f"WC:0x2C:4:{hi}",
                            f"WC:0x28:4:{hex(drv_off)}",
                            f"WC:0x34:4:{hi}",
                            f"WC:0x30:4:{hex(dev_off)}",
                        ])
                    else:
                        # Lo-before-Hi
                        steps.extend([
                            f"WC:0x20:4:{hex(base)}",
                            f"WC:0x24:4:{hi}",
                            f"WC:0x28:4:{hex(drv_off)}",
                            f"WC:0x2C:4:{hi}",
                            f"WC:0x30:4:{hex(dev_off)}",
                            f"WC:0x34:4:{hi}",
                        ])
                    steps.append("WC:0x1C:2:1")
                steps.append("WC:0x14:1:15")

                # Randomized steady-state + adversarial multi-queue ops
                for _ in range(rng.randint(5, 11)):
                    act = rng.choice([
                        "notify",
                        "notify_bad_w",
                        "used_irq",
                        "cfg_update",
                        "isr",
                        "immut_viol",
                        "enable_zero",
                        "qreset",
                        "oob_qsel",
                        "cfg_rw",
                        "ro_write",
                        "needs_reset",
                    ])
                    qi = rng.randrange(num_qs)
                    if act == "notify":
                        w = 4 if notif_data else 2
                        pay = encode_driver_notify(
                            token=qi,
                            has_notif_data=notif_data,
                            is_packed=packed,
                            split_avail_idx=rng.randrange(16),
                            packed_next_off=rng.randrange(8),
                            packed_next_wrap=rng.choice([False, True]),
                        )
                        steps.append(f"N:{w}:{hex(pay)}")
                    elif act == "notify_bad_w":
                        w = 2 if notif_data else 4
                        steps.append(f"N:{w}:{qi}")
                    elif act == "used_irq":
                        steps.append(f"SU:{rng.choice([qi, num_qs])}")
                    elif act == "cfg_update":
                        steps.append(f"UC:{rng.choice([0, 4, 62])}:{rng.choice(['aa', 'deadbeef'])}")
                        steps.append("RC:0x15:1")
                    elif act == "isr":
                        steps.append("ISR")
                    elif act == "immut_viol":
                        steps.extend([f"WC:0x16:2:{qi}", "WC:0x18:2:4", "WC:0x20:4:0x4000"])
                    elif act == "enable_zero":
                        steps.extend([f"WC:0x16:2:{qi}", "WC:0x1C:2:0"])
                    elif act == "qreset":
                        steps.extend([f"WC:0x16:2:{qi}", "WC:0x3A:2:1", "RC:0x3A:2"])
                        if ring_reset and rng.random() < 0.7:
                            steps.extend([f"CQR:{qi}", "RC:0x3A:2"])
                            if rng.random() < 0.5:
                                base = 0x50000 + qi * 0x10000
                                steps.extend([
                                    "WC:0x18:2:4",
                                    f"WC:0x20:4:{hex(base)}",
                                    f"WC:0x28:4:{hex(base + 0x2000)}",
                                    f"WC:0x30:4:{hex(base + (0x2010 if packed else 0x4000))}",
                                    "WC:0x1C:2:1",
                                ])
                    elif act == "oob_qsel":
                        steps.extend(["WC:0x16:2:99", "RC:0x18:2", "RC:0x1A:2", "WC:0x18:2:4"])
                    elif act == "cfg_rw":
                        steps.extend(["WDC:0:4:0x12345678", "RDC:0:4", "RDC:1:2"])
                    elif act == "ro_write":
                        steps.append(rng.choice(["WC:0x04:4:1", "WC:0x12:2:1", "WC:0x15:1:1", "WC:0x1E:2:1"]))
                    elif act == "needs_reset":
                        steps.append("NR")
                        if rng.random() < 0.5:
                            steps.append("WC:0x14:1:0")
                        break

                sim = CleanRoomPciTransport(
                    offered, max_sizes, self.DEFAULT_RAM, msix_enabled=msix_en, msix_table_size=msix_cnt
                )
                expected.append(sim.run(steps))
                queries.append(
                    f"TRANSPORT_PCI_TRACE|{hex(offered)}|{max_sz_str}|{ram_str}|{int(msix_en)}|{msix_cnt}|{';'.join(steps)}"
                )
            else:
                steps = ["W:0x70:4:1", "W:0x70:4:3"]
                if rng.random() < 0.92:
                    steps.extend([
                        "W:0x24:4:0",
                        f"W:0x20:4:{hex(feat_lo)}",
                        "W:0x24:4:1",
                        f"W:0x20:4:{hex(feat_hi)}",
                    ])
                steps.append("W:0x70:4:11")
                for qi, msz in enumerate(max_sizes):
                    qsz = rng.choice([3, 6, 7, 8]) if packed else rng.choice([4, 8])
                    qsz = min(qsz, msz)
                    hi = rng.choice([0, 1])
                    base = 0x10000 + qi * 0x10000
                    drv_off = base + 0x2000
                    dev_off = base + (0x2010 if packed else 0x4000)
                    steps.append(f"W:0x30:4:{qi}")
                    steps.append(f"W:0x38:4:{qsz}")
                    if rng.random() < 0.5:
                        steps.extend([
                            f"W:0x84:4:{hi}",
                            f"W:0x80:4:{hex(base)}",
                            f"W:0x94:4:{hi}",
                            f"W:0x90:4:{hex(drv_off)}",
                            f"W:0xA4:4:{hi}",
                            f"W:0xA0:4:{hex(dev_off)}",
                        ])
                    else:
                        steps.extend([
                            f"W:0x80:4:{hex(base)}",
                            f"W:0x84:4:{hi}",
                            f"W:0x90:4:{hex(drv_off)}",
                            f"W:0x94:4:{hi}",
                            f"W:0xA0:4:{hex(dev_off)}",
                            f"W:0xA4:4:{hi}",
                        ])
                    steps.append("W:0x44:4:1")
                steps.append("W:0x70:4:15")

                for _ in range(rng.randint(5, 11)):
                    act = rng.choice([
                        "notify",
                        "used_irq",
                        "cfg_update",
                        "int_ack",
                        "ready_toggle",
                        "immut_viol",
                        "qreset",
                        "trunc32",
                        "dir_viol",
                        "cfg_rw",
                        "needs_reset",
                    ])
                    qi = rng.randrange(num_qs)
                    if act == "notify":
                        pay = encode_driver_notify(
                            token=qi,
                            has_notif_data=notif_data,
                            is_packed=packed,
                            split_avail_idx=rng.randrange(16),
                            packed_next_off=rng.randrange(8),
                            packed_next_wrap=rng.choice([False, True]),
                        )
                        steps.append(f"W:0x50:4:{hex(pay)}")
                    elif act == "used_irq":
                        steps.append(f"SU:{rng.choice([qi, num_qs])}")
                        steps.append("R:0x60:4")
                    elif act == "cfg_update":
                        steps.append(f"UC:{rng.choice([0, 4, 62])}:{rng.choice(['55', 'cafebabe'])}")
                        steps.append("R:0xFC:4")
                    elif act == "int_ack":
                        steps.append(f"W:0x64:4:{rng.choice([1, 2, 3, 4, 0x101])}")
                        steps.append("R:0x60:4")
                    elif act == "ready_toggle":
                        steps.extend([f"W:0x30:4:{qi}", "W:0x44:4:0", "R:0x44:4", "W:0x44:4:1"])
                    elif act == "immut_viol":
                        steps.extend([f"W:0x30:4:{qi}", "W:0x38:4:4", "W:0x80:4:0x4000"])
                    elif act == "qreset":
                        steps.extend([f"W:0x30:4:{qi}", "W:0xC0:4:1", "R:0xC0:4"])
                        if ring_reset and rng.random() < 0.7:
                            steps.extend([f"CQR:{qi}", "R:0xC0:4"])
                    elif act == "trunc32":
                        steps.append(rng.choice(["W:0x70:4:0x100", "W:0x38:4:0x10008", "W:0x30:4:0x10000", "W:0x44:4:0x10001"]))
                        steps.append("R:0x34:4")
                    elif act == "dir_viol":
                        steps.append(rng.choice(["R:0x30:4", "W:0x00:4:0", "W:0x60:4:0", "R:0x00:2", "R:0x02:4"]))
                    elif act == "cfg_rw":
                        steps.extend(["W:0x100:2:0xABCD", "R:0x100:2", "R:0x101:1"])
                    elif act == "needs_reset":
                        steps.append("NR")
                        if rng.random() < 0.5:
                            steps.append("W:0x70:4:0")
                        break

                sim = CleanRoomMmioTransport(offered, max_sizes, self.DEFAULT_RAM)
                expected.append(sim.run(steps))
                queries.append(
                    f"TRANSPORT_MMIO_TRACE|{hex(offered)}|{max_sz_str}|{ram_str}|{';'.join(steps)}"
                )

        actual = _run_oracle_batch(queries)
        self.assertEqual(len(actual), num_traces)
        for i, (q, got, exp) in enumerate(zip(queries, actual, expected)):
            self.assertEqual(
                got,
                exp,
                f"Discrepancy at trace {i}/{num_traces}:\n  query:    {q}\n  expected: {exp}\n  actual:   {got}",
            )

    def test_cleanroom_feature_negotiate_all_bits_and_randomized(self) -> None:
        """Exhaustively & randomly cross-validate TRANSPORT_FEATURE_NEGOTIATE across all 13 §6 bits."""
        queries: List[str] = []
        expected: List[str] = []
        rng = random.Random(0xFEA7_2026)

        all_sec6_bits = [
            FEAT_BIT_INDIRECT_DESC,
            FEAT_BIT_EVENT_IDX,
            FEAT_BIT_VERSION_1,
            FEAT_BIT_ACCESS_PLATFORM,
            FEAT_BIT_RING_PACKED,
            FEAT_BIT_IN_ORDER,
            FEAT_BIT_ORDER_PLATFORM,
            FEAT_BIT_SR_IOV,
            FEAT_BIT_NOTIFICATION_DATA,
            FEAT_BIT_NOTIF_CONFIG_DATA,
            FEAT_BIT_RING_RESET,
            FEAT_BIT_ADMIN_VQ,
            FEAT_BIT_SUSPEND,
        ]
        # Single-bit polarity sweep for all 13 §6 bits + reserved bits across PCI/MMIO & sriovCap=0/1
        for kind in ("pci", "mmio"):
            for sriov in (False, True):
                for bit in all_sec6_bits + [24, 30, 42, 44, 49, 128]:
                    offered = FEAT_VERSION_1 | (1 << bit)
                    accepted = offered
                    expected.append(cleanroom_eval_feature_negotiate(kind, sriov, [], offered, accepted))
                    queries.append(
                        f"TRANSPORT_FEATURE_NEGOTIATE|{kind}|{int(sriov)}|-|{hex(offered)}|{hex(accepted)}"
                    )

        # Randomized subsets + dependency chains
        for _ in range(96):
            kind = rng.choice(["pci", "mmio"])
            sriov = rng.choice([False, True])
            offered = FEAT_VERSION_1 if rng.random() < 0.9 else 0
            for bit in all_sec6_bits + [0, 1, 2, 50, 24, 42]:
                if rng.random() < 0.3:
                    offered |= 1 << bit
            accepted = FEAT_VERSION_1 if rng.random() < 0.85 else 0
            for bit in all_sec6_bits + [0, 1, 2, 50]:
                if rng.random() < 0.35:
                    accepted |= 1 << bit
            deps = rng.choice([[], [(0, 1)], [(0, 1), (1, 2)], [(2, 50)]])
            deps_str = ";".join(f"{r}:{d}" for r, d in deps) if deps else "-"
            expected.append(cleanroom_eval_feature_negotiate(kind, sriov, deps, offered, accepted))
            queries.append(
                f"TRANSPORT_FEATURE_NEGOTIATE|{kind}|{int(sriov)}|{deps_str}|{hex(offered)}|{hex(accepted)}"
            )

        actual = _run_oracle_batch(queries)
        self.assertEqual(actual, expected)

    def test_cleanroom_notify_decode_all_combos_and_randomized(self) -> None:
        """Cross-validate TRANSPORT_NOTIFY_DECODE across all 4 feature combos, PCI/MMIO, Split/Packed."""
        queries: List[str] = []
        expected: List[str] = []
        rng = random.Random(0xD00B_2026)

        for kind in ("pci", "mmio"):
            for nd in (False, True):
                for ncd in (False, True):
                    for packed in (False, True):
                        vq_idx = rng.randrange(0, 64)
                        q_cfg = rng.randrange(0x100, 0x200)
                        tok = q_cfg if ncd else vq_idx
                        exp_w = (4 if nd else 2) if kind == "pci" else 4
                        for w in (exp_w, 2 if exp_w == 4 else 4):
                            raw_ok = encode_driver_notify(
                                token=tok,
                                has_notif_data=nd,
                                is_packed=packed,
                                split_avail_idx=rng.randrange(0, U16_MOD),
                                packed_next_off=rng.randrange(0, 32768),
                                packed_next_wrap=rng.choice([False, True]),
                            )
                            # Valid payload
                            expected.append(
                                cleanroom_eval_notify_decode(kind, nd, ncd, packed, vq_idx, q_cfg, w, raw_ok)
                            )
                            queries.append(
                                f"TRANSPORT_NOTIFY_DECODE|{kind}|{int(nd)}|{int(ncd)}|{int(packed)}|{vq_idx}|{q_cfg}|{w}|{hex(raw_ok)}"
                            )
                            # Token mismatch or non-zero upper bits without NOTIFICATION_DATA
                            raw_bad = (raw_ok ^ 1) if nd else (tok | 0x00010000)
                            expected.append(
                                cleanroom_eval_notify_decode(kind, nd, ncd, packed, vq_idx, q_cfg, w, raw_bad)
                            )
                            queries.append(
                                f"TRANSPORT_NOTIFY_DECODE|{kind}|{int(nd)}|{int(ncd)}|{int(packed)}|{vq_idx}|{q_cfg}|{w}|{hex(raw_bad)}"
                            )

        actual = _run_oracle_batch(queries)
        self.assertEqual(actual, expected)

    def test_cleanroom_config_trace_wrap_and_randomized_torn_snap64(self) -> None:
        """Cross-validate TRANSPORT_CONFIG_TRACE PCI u8 wrap vs MMIO u32 & torn-read SNAP64 retries."""
        queries: List[str] = []
        expected: List[str] = []
        rng = random.Random(0xCF64_2026)

        for idx in range(80):
            kind = "pci" if (idx % 2 == 0) else "mmio"
            init_bs = bytes(rng.randrange(0, 256) for _ in range(16))
            init_hex = init_bs.hex()
            steps: List[str] = [
                f"R:{rng.choice([0, 1, 2, 4, 8, 14])}:{rng.choice([1, 2, 4])}",
                f"W:{rng.choice([0, 2, 4, 8])}:{rng.choice([1, 2, 4])}:{hex(rng.randrange(0, 0xFFFF))}",
                f"UC:{rng.choice([0, 4, 8, 14])}:{bytes([rng.randrange(256), rng.randrange(256)]).hex()}",
                f"BUMP:{rng.choice([0, 1, 254, 255, 256, 511])}",
                "GEN",
            ]
            # Construct randomized torn-read SNAP64 schedule
            snap_off = rng.choice([0, 4, 8])
            fuel = rng.choice([1, 2, 3, 4])
            num_muts = rng.choice([0, 1, 2, 3])
            mut_toks: List[str] = []
            for _ in range(num_muts):
                st_i = rng.choice([1, 2, 3, 5, 6, 9, 10])
                moff = rng.choice([0, 4, 8])
                mhex = bytes(rng.randrange(256) for _ in range(8 if moff <= 8 else 4)).hex()
                mut_toks.append(f"{st_i}={moff}@{mhex}")
            mut_s = ",".join(mut_toks) if mut_toks else "-"
            steps.append(f"SNAP64:{snap_off}:{fuel}:{mut_s}")

            expected.append(cleanroom_eval_config_trace(kind, init_hex, steps))
            queries.append(f"TRANSPORT_CONFIG_TRACE|{kind}|{init_hex}|{';'.join(steps)}")

        actual = _run_oracle_batch(queries)
        self.assertEqual(actual, expected)

    def test_cleanroom_extended_spec_and_bridged_corner_cases(self) -> None:
        """Cross-validate DeviceID=0, SHM*, ADMIN_VQ, sriovCap=0, notifyMult=0, DCHK, and bridged BS/BP."""
        ram_str = ";".join(f"{hex(a)},{hex(l)}" for a, l in self.DEFAULT_RAM)
        queries: List[str] = []
        expected: List[str] = []

        # 1. TRANSPORT_LIFECYCLE with sriovCap=0 vs sriovCap=1
        for sriov in (False, True):
            lc_steps = ["WS:1", "WS:3", "WF:1:0x21", "WS:11", "WS:15", "NR", "ACK", "WS:0"]
            expected.append(cleanroom_eval_lifecycle("pci", FEAT_VERSION_1 | FEAT_SR_IOV, lc_steps, sriov_cap=sriov))
            queries.append(
                f"TRANSPORT_LIFECYCLE|pci|{hex(FEAT_VERSION_1 | FEAT_SR_IOV)}|{';'.join(lc_steps)}|{int(sriov)}"
            )

        # 2. PCI sriovCap=0, ADMIN_VQ (0x3C/0x3E) pre/post FEATURES_OK + RO, notifyOffMultiplier=0 shared doorbell NB
        pci_admin_steps = [
            "RC:0x3C:2",
            "RC:0x3E:2",
            "WC:0x14:1:1",
            "WC:0x14:1:3",
            "WC:0x08:4:1",
            "WC:0x0C:4:0x221",  # VERSION_1 | SR_IOV | ADMIN_VQ -> rejected when sriovCap=0
            "WC:0x14:1:11",
            "WC:0x0C:4:0x201",  # VERSION_1 | ADMIN_VQ -> accepted
            "WC:0x14:1:11",
            "RC:0x3C:2",
            "RC:0x3E:2",
            "WC:0x3C:2:1",
            "WC:0x3E:2:1",
            "NB:0:2:0",
            "NB:0:2:1",
            "NB:4:2:1",
            "NB:0:2:9",
        ]
        sim_admin = CleanRoomPciTransport(
            FEAT_VERSION_1 | FEAT_SR_IOV | FEAT_ADMIN_VQ,
            [16, 16],
            self.DEFAULT_RAM,
            sriov_cap=False,
            admin_q_idx=2,
            admin_q_num=1,
            notify_mult=0,
        )
        expected.append(sim_admin.run(pci_admin_steps))
        queries.append(
            f"TRANSPORT_PCI_TRACE|{hex(FEAT_VERSION_1 | FEAT_SR_IOV | FEAT_ADMIN_VQ)}|16,16|{ram_str}|0|0|{';'.join(pci_admin_steps)}|0:2:1:0"
        )

        # 3. MMIO DeviceID == 0 placeholder abort + PROBE
        mmio_ph_steps = [
            "PROBE:0x74726976:2:0",
            "PROBE:0xdeadbeef:2:1",
            "PROBE:0x74726976:1:1",
            "PROBE:0x74726976:2:3",
            "DCHK:R:0x00:4",
            "DCHK:R:0x08:4",
            "DCHK:R:0x0C:4",
            "DCHK:W:0x70:4",
            "R:0x00:4",
            "R:0x04:4",
            "R:0x08:4",
            "R:0x0C:4",
            "R:0x100:4",
            "W:0x70:4:1",
        ]
        sim_ph = CleanRoomMmioTransport(FEAT_VERSION_1, [16], self.DEFAULT_RAM, device_id=0)
        expected.append(sim_ph.run(mmio_ph_steps))
        queries.append(
            f"TRANSPORT_MMIO_TRACE|{hex(FEAT_VERSION_1)}|16|{ram_str}|{';'.join(mmio_ph_steps)}|0"
        )

        # 4. MMIO SHM* 64-bit discovery + 0xFFFFFFFF sentinel + selector-before-access DCHK
        shm_regs = [(0x2_0000_1000, 0x1_0000_2000), (0x4_0000_0000, 0x4000)]
        shm_str = ";".join(f"{hex(b)},{hex(l)}" for b, l in shm_regs)
        mmio_shm_steps = [
            "DCHK:R:0x10:4",
            "W:0x14:4:0",
            "DCHK:R:0x10:4",
            "DCHK:W:0x20:4",
            "W:0x24:4:0",
            "DCHK:W:0x20:4",
            "W:0xAC:4:0",
            "R:0xB0:4",
            "R:0xB4:4",
            "R:0xB8:4",
            "R:0xBC:4",
            "W:0xAC:4:1",
            "R:0xB0:4",
            "R:0xBC:4",
            "W:0xAC:4:2",
            "R:0xB0:4",
            "R:0xB4:4",
            "R:0xB8:4",
            "R:0xBC:4",
            "R:0xAC:4",
            "W:0xB0:4:0",
        ]
        sim_shm = CleanRoomMmioTransport(FEAT_VERSION_1, [16], self.DEFAULT_RAM, device_id=2, shm_regions=shm_regs)
        expected.append(sim_shm.run(mmio_shm_steps))
        queries.append(
            f"TRANSPORT_MMIO_TRACE|{hex(FEAT_VERSION_1)}|16|{ram_str}|{';'.join(mmio_shm_steps)}|2@{shm_str}"
        )

        # 5. Bridged Phase 1a PCI Split (pop/complete/notify + MSI-X + raw reset ban + fault)
        pci_br_steps = [
            "WC:0x14:1:1",
            "WC:0x14:1:3",
            "WC:0x08:4:1",
            "WC:0x0C:4:1",
            "WC:0x14:1:11",
            "WC:0x10:2:0",
            "WC:0x1A:2:1",
            "WC:0x18:2:8",
            "WC:0x20:4:0x1000",
            "WC:0x28:4:0x2000",
            "WC:0x30:4:0x3000",
            "WC:0x1C:2:1",
            "BS:0:K:1",
            "WC:0x14:1:15",
            "BS:0:R",
            "BS:0:P:1:0:0x5000:64:2",
            "BS:0:C:0:32",
            "BS:0:N:0:0",
            "BS:0:K:99",
            "BS:0:K:0",
        ]
        sim_pbr = CleanRoomPciTransport(FEAT_VERSION_1, [16], self.DEFAULT_RAM, msix_enabled=True, msix_table_size=4)
        expected.append(sim_pbr.run(pci_br_steps))
        queries.append(
            f"TRANSPORT_PCI_TRACE|{hex(FEAT_VERSION_1)}|16|{ram_str}|1|4|{';'.join(pci_br_steps)}"
        )

        # 6. Bridged Phase 1a MMIO Split pause/resume preserving in-flight + fault propagation + reset recovery
        mmio_br_steps = [
            "W:0x70:4:1",
            "W:0x70:4:3",
            "W:0x24:4:1",
            "W:0x20:4:0x101",
            "W:0x70:4:11",
            "W:0x38:4:8",
            "W:0x80:4:0x1000",
            "W:0x90:4:0x2000",
            "W:0xA0:4:0x3000",
            "W:0x44:4:1",
            "W:0x70:4:15",
            "BS:0:R",
            "BS:0:P:1:0:0x5000:64:2",
            "W:0x44:4:0",
            "BS:0:C:0:16",
            "W:0x44:4:1",
            "BS:0:C:0:16",
            "BS:0:N:0:0",
            "R:0x60:4",
            "BS:0:K:50",
            "R:0x60:4",
            "BS:0:K:0",
            "W:0x70:4:0",
        ]
        sim_mbr = CleanRoomMmioTransport(FEAT_VERSION_1 | FEAT_RING_RESET, [16], self.DEFAULT_RAM)
        expected.append(sim_mbr.run(mmio_br_steps))
        queries.append(
            f"TRANSPORT_MMIO_TRACE|{hex(FEAT_VERSION_1 | FEAT_RING_RESET)}|16|{ram_str}|{';'.join(mmio_br_steps)}"
        )

        # 7. OASIS VIRTIO 1.4 CS01 §3.4 Device Suspend/Resume across Lifecycle, PCI, & MMIO
        for kind in ("pci", "mmio"):
            for ok_susp, ok_res in ((True, True), (False, True), (True, False)):
                lc_susp = [
                    "WS:1",
                    "WS:17",
                    "WS:3",
                    "WF:1:0x801",
                    "WS:11",
                    "WS:15",
                    "WS:31",
                    f"CS:{int(ok_susp)}",
                    "DC",
                    "WS:31",
                    f"CR:{int(ok_res)}",
                    "ACK",
                    "WS:0",
                ]
                expected.append(cleanroom_eval_lifecycle(kind, FEAT_VERSION_1 | FEAT_SUSPEND, lc_susp))
                queries.append(
                    f"TRANSPORT_LIFECYCLE|{kind}|{hex(FEAT_VERSION_1 | FEAT_SUSPEND)}|{';'.join(lc_susp)}"
                )

        pci_susp_steps = [
            "WC:0x14:1:1",
            "WC:0x14:1:3",
            "WC:0x08:4:1",
            "WC:0x0C:4:0x901",
            "WC:0x14:1:11",
            "WC:0x18:2:8",
            "WC:0x20:4:0x1000",
            "WC:0x28:4:0x2000",
            "WC:0x30:4:0x3000",
            "WC:0x1C:2:1",
            "WC:0x14:1:15",
            "BS:0:P:1:0:0x5000:64:2",
            "WC:0x14:1:31",
            "CS:1",
            "BS:0:K:1",
            "WDC:0:4:0x11223344",
            "WC:0x16:2:0",
            "WC:0x10:2:0",
            "WC:0x3A:2:1",
            "N:2:0",
            "BS:0:C:0:8",
            "CS:1",
            "BS:0:N:0:0",
            "ISR",
            "UC:0:deadbeef",
            "ISR",
            "CS:1",
            "BS:0:C:0:8",
            "SU:0",
            "WC:0x14:1:31",
            "CR:1",
            "ISR",
            "BS:0:P:2:1:0x5000:64:2",
            "BS:0:C:1:8",
        ]
        sim_psusp = CleanRoomPciTransport(FEAT_VERSION_1 | FEAT_RING_RESET | FEAT_SUSPEND, [16], self.DEFAULT_RAM)
        expected.append(sim_psusp.run(pci_susp_steps))
        queries.append(
            f"TRANSPORT_PCI_TRACE|{hex(FEAT_VERSION_1 | FEAT_RING_RESET | FEAT_SUSPEND)}|16|{ram_str}|0|0|{';'.join(pci_susp_steps)}"
        )

        mmio_susp_steps = [
            "W:0x70:4:1",
            "W:0x70:4:3",
            "W:0x24:4:1",
            "W:0x20:4:0x901",
            "W:0x70:4:11",
            "W:0x38:4:8",
            "W:0x80:4:0x1000",
            "W:0x90:4:0x2000",
            "W:0xA0:4:0x3000",
            "W:0x44:4:1",
            "W:0x70:4:15",
            "BS:0:P:1:0:0x5000:64:2",
            "W:0x70:4:31",
            "DCHK:W:0x70:4",
            "DCHK:W:0x64:4",
            "DCHK:W:0x30:4",
            "DCHK:W:0xC0:4",
            "W:0x44:4:0",
            "W:0x30:4:0",
            "W:0xC0:4:1",
            "W:0x100:4:0x55667788",
            "W:0x50:4:0",
            "CS:1",
            "BS:0:C:0:8",
            "BS:0:N:0:0",
            "W:0x64:4:1",
            "UC:0:cafe",
            "R:0x60:4",
            "CS:1",
            "R:0x60:4",
            "W:0x70:4:31",
            "CR:1",
            "R:0x60:4",
        ]
        sim_msusp = CleanRoomMmioTransport(FEAT_VERSION_1 | FEAT_RING_RESET | FEAT_SUSPEND, [16], self.DEFAULT_RAM)
        expected.append(sim_msusp.run(mmio_susp_steps))
        queries.append(
            f"TRANSPORT_MMIO_TRACE|{hex(FEAT_VERSION_1 | FEAT_RING_RESET | FEAT_SUSPEND)}|16|{ram_str}|{';'.join(mmio_susp_steps)}"
        )

        actual = _run_oracle_batch(queries)
        self.assertEqual(actual, expected)

    def test_cleanroom_128bit_admin_vq_max0_locked_pending_cfg_and_kfault(self) -> None:
        ram = [(0x1_0000_0000, 0x10_0000)]
        ram_str = "0x100000000,0x100000"
        offered_128 = (1 << 64) | FEAT_VERSION_1
        queries: List[str] = []
        expected: List[str] = []

        # 1. 128-bit offered feature masks across Lifecycle, PCI, MMIO
        lc_steps = ["WS:1", "WS:3", "WF:1:1", "WF:2:1", "WS:11", "WS:15"]
        expected.append(cleanroom_eval_lifecycle("pci", offered_128, lc_steps))
        queries.append(f"TRANSPORT_LIFECYCLE|pci|{hex(offered_128)}|{';'.join(lc_steps)}")

        pci_128_steps = ["WC:0x14:1:1", "WC:0x14:1:3", "WC:0x08:4:1", "WC:0x0C:4:1", "WC:0x08:4:2", "WC:0x0C:4:1", "WC:0x14:1:11"]
        expected.append(CleanRoomPciTransport(offered_128, [8], ram).run(pci_128_steps))
        queries.append(f"TRANSPORT_PCI_TRACE|{hex(offered_128)}|8|{ram_str}|0|0|{';'.join(pci_128_steps)}")

        mmio_128_steps = ["W:0x070:4:1", "W:0x070:4:3", "W:0x024:4:1", "W:0x020:4:1", "W:0x024:4:2", "W:0x020:4:1", "W:0x070:4:11"]
        expected.append(CleanRoomMmioTransport(offered_128, [8], ram).run(mmio_128_steps))
        queries.append(f"TRANSPORT_MMIO_TRACE|{hex(offered_128)}|8|{ram_str}|{';'.join(mmio_128_steps)}")

        # 2. PCI Admin VQ (independent maxSize=64 even when regular q0 has maxSize=0) + bridged ops
        avq_steps = [
            "WC:0x14:1:1", "WC:0x14:1:3", "WC:0x08:4:1", "WC:0x0C:4:0x201", "WC:0x14:1:11",
            "WC:0x16:2:2", "RC:0x18:2", "WC:0x18:2:8", "WC:0x20:4:0x1000", "WC:0x24:4:1",
            "WC:0x28:4:0x2000", "WC:0x2C:4:1", "WC:0x30:4:0x3000", "WC:0x34:4:1", "WC:0x1C:2:1",
            "WC:0x14:1:15", "BS:2:P:1:0:0x100005000:64:2", "BS:2:C:0:8", "BS:2:N:0:0", "ISR",
        ]
        expected.append(
            CleanRoomPciTransport(FEAT_VERSION_1 | FEAT_ADMIN_VQ, [0, 16], ram, sriov_cap=False, admin_q_idx=2, admin_q_num=1).run(avq_steps)
        )
        queries.append(f"TRANSPORT_PCI_TRACE|{hex(FEAT_VERSION_1 | FEAT_ADMIN_VQ)}|0,16|{ram_str}|0|0|{';'.join(avq_steps)}|0:2:1:4")

        # 3. maxSize=0 rejections & pre-featuresLocked 0x38/0x3A/0x0C0 + DCHK:R:0x0C0:4
        pci_m0 = [
            "WC:0x14:1:1", "WC:0x14:1:3", "WC:0x08:4:1", "WC:0x0C:4:0x101",
            "RC:0x38:2", "RC:0x3A:2", "WC:0x14:1:11", "WC:0x1A:2:0", "WC:0x20:4:0x1000", "WC:0x3A:2:1",
        ]
        expected.append(CleanRoomPciTransport(FEAT_VERSION_1 | FEAT_RING_RESET, [0], ram).run(pci_m0))
        queries.append(f"TRANSPORT_PCI_TRACE|{hex(FEAT_VERSION_1 | FEAT_RING_RESET)}|0|{ram_str}|0|0|{';'.join(pci_m0)}")

        mmio_m0 = [
            "W:0x070:4:1", "W:0x070:4:3", "W:0x024:4:1", "W:0x020:4:0x101",
            "R:0x0C0:4", "DCHK:R:0x0C0:4", "W:0x070:4:11", "DCHK:R:0x0C0:4", "W:0x044:4:0", "W:0x0C0:4:1",
        ]
        expected.append(CleanRoomMmioTransport(FEAT_VERSION_1 | FEAT_RING_RESET, [0], ram).run(mmio_m0))
        queries.append(f"TRANSPORT_MMIO_TRACE|{hex(FEAT_VERSION_1 | FEAT_RING_RESET)}|0|{ram_str}|{';'.join(mmio_m0)}")

        # 4. Bridged Packed PCI + MMIO kick fault propagation (:KFAULT:C1)
        pci_kf = [
            "WC:0x14:1:1", "WC:0x14:1:3", "WC:0x08:4:1", "WC:0x0C:4:0x45", "WC:0x14:1:11",
            "WC:0x18:2:8", "WC:0x20:4:0x1000", "WC:0x24:4:1", "WC:0x28:4:0x2000", "WC:0x2C:4:1",
            "WC:0x30:4:0x3000", "WC:0x34:4:1", "WC:0x1C:2:1", "WC:0x14:1:15", "N:4:0x80000", "BP:0:R",
        ]
        f_pk_nd = FEAT_VERSION_1 | FEAT_RING_PACKED | FEAT_NOTIFICATION_DATA
        expected.append(CleanRoomPciTransport(f_pk_nd, [8], ram).run(pci_kf))
        queries.append(f"TRANSPORT_PCI_TRACE|{hex(f_pk_nd)}|8|{ram_str}|0|0|{';'.join(pci_kf)}")

        # 5. §3.4.2 deferred pendingConfigSpace visibility + MMIO QueueReady=0 paused suspend drain
        pci_pcfg = [
            "WC:0x14:1:1", "WC:0x14:1:3", "WC:0x08:4:1", "WC:0x0C:4:0x801", "WC:0x14:1:11", "WC:0x14:1:15",
            "WC:0x14:1:31", "CS:1", "UC:0:deadbeef", "RDC:0:4", "RC:0x15:1", "ISR",
            "WC:0x14:1:31", "CR:1", "RDC:0:4", "RC:0x15:1", "ISR",
        ]
        expected.append(CleanRoomPciTransport(FEAT_VERSION_1 | FEAT_SUSPEND, [8], ram).run(pci_pcfg))
        queries.append(f"TRANSPORT_PCI_TRACE|{hex(FEAT_VERSION_1 | FEAT_SUSPEND)}|8|{ram_str}|0|0|{';'.join(pci_pcfg)}")

        mmio_paused_susp = [
            "W:0x070:4:1", "W:0x070:4:3", "W:0x024:4:1", "W:0x020:4:0x801", "W:0x070:4:11",
            "W:0x038:4:8", "W:0x080:4:0x1000", "W:0x084:4:1", "W:0x090:4:0x2000", "W:0x094:4:1",
            "W:0x0A0:4:0x3000", "W:0x0A4:4:1", "W:0x044:4:1", "W:0x070:4:15",
            "BS:0:P:1:0:0x100005000:64:2", "W:0x044:4:0", "W:0x070:4:31", "CS:1",
        ]
        expected.append(CleanRoomMmioTransport(FEAT_VERSION_1 | FEAT_SUSPEND, [8], ram).run(mmio_paused_susp))
        queries.append(f"TRANSPORT_MMIO_TRACE|{hex(FEAT_VERSION_1 | FEAT_SUSPEND)}|8|{ram_str}|{';'.join(mmio_paused_susp)}")

        actual = _run_oracle_batch(queries)
        self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
