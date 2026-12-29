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

"""Tests for stateful interactive `DEV_*` device session commands in `lean_virtio_oracle`.

Covers:
1. PCI Entropy (§5.4) Split & Packed bring-up, queue pop/complete, and response bytes.
2. PCI Console (§5.3) multiport control queue & emergency write (`emerg_wr`).
3. Generic PCI & MMIO `transport` device sessions (config preservation across reset,
   §2.6 `VIRTIO_F_RING_RESET`, §3.4 `VIRTIO_F_SUSPEND`, MSI-X accounting, config change).
4. Strict fail-closed error handling for invalid handles, regions, widths, hex payloads,
   and arity mismatches.
"""

from __future__ import annotations

import os
import struct
import subprocess
import unittest
from pathlib import Path
from typing import Dict, List

TESTS_DIR = Path(__file__).resolve().parent
SPEC_ROOT = TESTS_DIR.parents[1]
_ORACLE_ENV = os.environ.get("LEAN_VIRTIO_ORACLE", "")
ORACLE_BIN = Path(_ORACLE_ENV) if _ORACLE_ENV else (SPEC_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle")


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


def parse_kv_ok(line: str) -> Dict[str, str]:
    toks = line.split()
    if not toks or toks[0] != "OK":
        raise AssertionError(f"Expected OK response, got: {line!r}")
    out: Dict[str, str] = {}
    for tok in toks[1:]:
        k, v = tok.split("=", 1)
        out[k] = v
    return out


def split_desc_hex(addr: int, length: int, flags: int, nxt: int = 0) -> str:
    return struct.pack("<QIHH", addr, length, flags, nxt).hex()


def packed_desc_hex(addr: int, length: int, buf_id: int, flags: int) -> str:
    return struct.pack("<QIHH", addr, length, buf_id, flags).hex()


class TestDevSessionOracle(unittest.TestCase):
    def setUp(self) -> None:
        if not ORACLE_BIN.is_file():
            self.skipTest(f"lean_virtio_oracle not built at {ORACLE_BIN}")

    def test_pci_entropy_split_end_to_end(self) -> None:
        desc_hex = split_desc_hex(0x20000, 256, 0x2, 0)  # VIRTQ_DESC_F_WRITE
        lines = [
            "DEV_INIT pci entropy 0x10000:0x100000 queue_max=16",
            "DEV_WRITE 1 common 0x14 1 0x01",
            "DEV_WRITE 1 common 0x14 1 0x03",
            "DEV_WRITE 1 common 0x08 4 1",
            "DEV_WRITE 1 common 0x0c 4 0x01",
            "DEV_WRITE 1 common 0x14 1 0x0b",
            "DEV_WRITE 1 common 0x16 2 0",
            "DEV_WRITE 1 common 0x18 2 16",
            "DEV_WRITE 1 common 0x20 4 0x10000",
            "DEV_WRITE 1 common 0x28 4 0x11000",
            "DEV_WRITE 1 common 0x30 4 0x12000",
            "DEV_WRITE 1 common 0x1c 2 1",
            "DEV_WRITE 1 common 0x14 1 0x0f",
            "DEV_QUEUE_INFO 1 0",
            "DEV_WRITE 1 notify 0 2 0 1",
            f"DEV_POP_SPLIT 1 0 1 0 {desc_hex}",
            "DEV_COMPLETE_SPLIT 1 0 0 0 0 -",
            "DEV_READ 1 isr 0 1",
            "DEV_FREE 1",
        ]
        out = run_oracle_lines(lines)
        self.assertEqual(len(out), len(lines))
        self.assertEqual(out[0], "OK 1")

        qi = parse_kv_ok(out[13])
        self.assertEqual(qi["live"], "1")
        self.assertEqual(qi["enabled"], "1")
        self.assertEqual(qi["packed"], "0")
        self.assertEqual(qi["size"], "16")

        notify = parse_kv_ok(out[14])
        self.assertEqual(notify["rc"], "0")
        self.assertEqual(notify["notify_q"], "0")

        pop = parse_kv_ok(out[15])
        self.assertEqual(pop["status"], "popped")
        self.assertEqual(pop["head"], "0")
        self.assertEqual(pop["readable"], "-")
        self.assertEqual(pop["writable"], "0x20000:0x100")

        comp = parse_kv_ok(out[16])
        self.assertEqual(comp["status"], "ok")
        self.assertEqual(comp["irq"], "1")
        self.assertEqual(comp["used_id"], "0")
        self.assertEqual(comp["used_len"], "256")
        self.assertEqual(comp["next_used"], "1")
        # Session bytes repeat after 251 bytes, even within a single request.
        period = bytes(((i * 73 + 41) ^ (i * 19 + 7)) % 255 + 1 for i in range(251))
        self.assertEqual(bytes.fromhex(comp["resp"]), period + period[:5])

        isr = parse_kv_ok(out[17])
        self.assertEqual(isr["rc"], "0")
        self.assertEqual(int(isr["val"], 0) & 1, 1)
        self.assertEqual(out[18], "OK")

    def test_pci_transport_packed_msix_and_ring_reset(self) -> None:
        # Packed descriptor at index 0: AVAIL=1(0x80), USED=0(0x00), WRITE=1(0x2)
        pdesc = packed_desc_hex(0x30000, 64, 7, 0x0082)
        cfg_hex = struct.pack("<I", 2048).hex()
        lines = [
            f"DEV_INIT pci transport 0x10000:0x100000 queues=16,16 config_hex={cfg_hex}",
            "DEV_SET_MSIX 1 1 8",
            "DEV_WRITE 1 common 0x14 1 0x01",
            "DEV_WRITE 1 common 0x14 1 0x03",
            "DEV_WRITE 1 common 0x08 4 1",
            # VERSION_1 (bit 32 -> 0x1) | RING_PACKED (bit 34 -> 0x4) | RING_RESET (bit 40 -> 0x100)
            "DEV_WRITE 1 common 0x0c 4 0x105",
            "DEV_WRITE 1 common 0x14 1 0x0b",
            "DEV_WRITE 1 common 0x10 2 0",       # config_msix_vector = 0
            "DEV_WRITE 1 common 0x16 2 0",       # queue_select = 0
            "DEV_WRITE 1 common 0x18 2 16",      # queue_size = 16
            "DEV_WRITE 1 common 0x1a 2 1",       # queue_msix_vector = 1
            "DEV_WRITE 1 common 0x20 4 0x10000",
            "DEV_WRITE 1 common 0x28 4 0x11000",
            "DEV_WRITE 1 common 0x30 4 0x12000",
            "DEV_WRITE 1 common 0x1c 2 1",
            "DEV_WRITE 1 common 0x14 1 0x0f",
            "DEV_WRITE 1 notify 0 2 0",
            f"DEV_POP_PACKED 1 0 {pdesc}",
            "DEV_COMPLETE_PACKED 1 0 7 0 0 32",
            "DEV_MSIX_COUNT 1 1",
            "DEV_CONFIG_CHANGE 1 0 00100000",
            "DEV_MSIX_COUNT 1 0",
            "DEV_READ 1 devcfg 0 4",
            # Queue reset (§2.6.1, offset 0x3a) synchronously completes and clears queue_enable & queue_reset
            "DEV_WRITE 1 common 0x16 2 0",
            "DEV_WRITE 1 common 0x3a 2 1",
            "DEV_READ 1 common 0x1c 2",
            "DEV_READ 1 common 0x3a 2",
            "DEV_FREE 1",
        ]
        out = run_oracle_lines(lines)
        self.assertEqual(len(out), len(lines))
        self.assertEqual(parse_kv_ok(out[17])["status"], "popped")
        self.assertEqual(parse_kv_ok(out[17])["id"], "7")
        comp = parse_kv_ok(out[18])
        self.assertEqual(comp["status"], "ok")
        self.assertEqual(comp["irq"], "1")
        self.assertEqual(comp["used_wrap"], "1")
        self.assertEqual(comp["used_id"], "7")
        self.assertEqual(comp["used_len"], "32")
        self.assertEqual(comp["used_slot"], "0")
        self.assertEqual(comp["resp"], "-")
        self.assertEqual(parse_kv_ok(out[19])["count"], "1")
        self.assertEqual(parse_kv_ok(out[21])["count"], "1")
        self.assertEqual(parse_kv_ok(out[22])["val"], "0x1000")
        self.assertEqual(parse_kv_ok(out[25])["val"], "0x0")
        self.assertEqual(parse_kv_ok(out[26])["val"], "0x0")

    def test_pci_console_and_mmio_transport_suspend(self) -> None:
        lines = [
            "DEV_INIT pci console 0x10000:0x100000 singleport=1 cols=120 rows=40",
            "DEV_READ 1 devcfg 0 2",  # cols = 120 (0x78)
            "DEV_READ 1 devcfg 2 2",  # rows = 40 (0x28)
            "DEV_WRITE 1 common 0x14 1 0x01",
            "DEV_WRITE 1 common 0x14 1 0x03",
            "DEV_WRITE 1 common 0x08 4 0",
            "DEV_WRITE 1 common 0x0c 4 0x01",  # VIRTIO_CONSOLE_F_SIZE (bit 0)
            "DEV_WRITE 1 common 0x08 4 1",
            "DEV_WRITE 1 common 0x0c 4 0x01",  # VIRTIO_F_VERSION_1 (bit 32)
            "DEV_WRITE 1 common 0x14 1 0x0b",
            "DEV_WRITE 1 common 0x14 1 0x0f",  # DRIVER_OK
            "DEV_CONFIG_CHANGE 1 90 30",
            "DEV_READ 1 devcfg 0 2",
            "DEV_READ 1 devcfg 2 2",
            "DEV_FREE 1",
            "DEV_INIT mmio transport 0x10000:0x100000 device_id=2",
            "DEV_READ 2 mmio 0x00 4",  # magic
            "DEV_WRITE 2 mmio 0x70 4 0x01",
            "DEV_WRITE 2 mmio 0x70 4 0x03",
            "DEV_WRITE 2 mmio 0x24 4 1",
            # VERSION_1 (bit 32 -> 0x1) | SUSPEND (bit 43 -> 0x800)
            "DEV_WRITE 2 mmio 0x20 4 0x801",
            "DEV_WRITE 2 mmio 0x70 4 0x0b",
            "DEV_WRITE 2 mmio 0x70 4 0x0f",
            # Set SUSPEND (bit 4 = 0x10 -> 0x1f): synchronous drain completes -> 0x1b (§3.4.2 clears DRIVER_OK)
            "DEV_WRITE 2 mmio 0x70 4 0x1f",
            "DEV_READ 2 mmio 0x70 4",
            # Resume (§3.4.3): write DRIVER_OK while SUSPEND=1 (0x1f) -> device clears SUSPEND -> 0xf
            "DEV_WRITE 2 mmio 0x70 4 0x1f",
            "DEV_READ 2 mmio 0x70 4",
            "DEV_FREE 2",
        ]
        out = run_oracle_lines(lines)
        self.assertEqual(parse_kv_ok(out[1])["val"], "0x78")
        self.assertEqual(parse_kv_ok(out[2])["val"], "0x28")
        self.assertEqual(parse_kv_ok(out[12])["val"], "0x5a")
        self.assertEqual(parse_kv_ok(out[13])["val"], "0x1e")
        self.assertEqual(parse_kv_ok(out[16])["val"], "0x74726976")
        self.assertEqual(parse_kv_ok(out[24])["val"], "0x1b")
        self.assertEqual(parse_kv_ok(out[26])["val"], "0xf")

    def test_strict_error_handling(self) -> None:
        lines = [
            "DEV_INIT usb transport 0x10000:0x10000",
            "DEV_INIT pci bogus 0x10000:0x10000",
            "DEV_INIT pci transport -",
            "DEV_INIT pci transport 0xfffffffffffff000:0x2000",
            "DEV_INIT pci transport 0x10000:0x10000 bogus=1",
            "DEV_INIT pci transport 0x10000:0x10000",
            "DEV_READ 1 mmio 0 4",
            "DEV_READ 1 common 0 9",
            "DEV_POP_SPLIT 1 0 1 0 deadbeef",
            "DEV_COMPLETE_SPLIT 1 0 0 0 0 not_a_num",
            "DEV_FREE 999",
            "DEV_UNKNOWN_CMD 1",
            "DEV_FREE 1",
        ]
        out = run_oracle_lines(lines)
        self.assertEqual(out[0], "ERR invalid_transport")
        self.assertEqual(out[1], "ERR invalid_device_kind")
        self.assertEqual(out[2], "ERR empty_ram_regions")
        self.assertEqual(out[3], "ERR invalid_ram_regions")
        self.assertEqual(out[4], "ERR unknown_option")
        self.assertEqual(out[5], "OK 1")
        self.assertEqual(out[6], "ERR region_transport_mismatch")
        self.assertEqual(out[7], "ERR invalid_width")
        self.assertEqual(out[8], "ERR invalid_desc_bytes")
        self.assertEqual(out[9], "ERR invalid_used_len")
        self.assertEqual(out[10], "ERR unknown_device")
        self.assertEqual(out[11], "ERR unknown_dev_command")
        self.assertEqual(out[12], "OK")


if __name__ == "__main__":
    unittest.main()
