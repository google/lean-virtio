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

"""Oracle vector and parser/range checks for Modern Transport (`Oracle/Transport/`).

Verifies:
1. All 6 `TRANSPORT_*` opcodes in `LeanVirtio/Oracle/Transport/Schema.lean` and
   `fromWireTag?_wireTag`.
2. All static vectors in `tests/oracle/vectors/transport_fsm.json` match `lean_virtio_oracle`.
3. Strict fail-closed `ERR|PARSE` and `ERR|RANGE` rejection across all 6 opcodes.
4. Direct oracle output assertions for 128-bit feature masks, PCI Admin VQ,
   deferred suspended config updates, and MMIO paused-queue suspend drain.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import unittest
from pathlib import Path
from typing import List

TESTS_DIR = Path(__file__).resolve().parent
SPEC_ROOT = TESTS_DIR.parents[1]
_ORACLE_ENV = os.environ.get("LEAN_VIRTIO_ORACLE", "")
ORACLE_BIN = Path(_ORACLE_ENV) if _ORACLE_ENV else (SPEC_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle")
SCHEMA_LEAN = SPEC_ROOT / "LeanVirtio" / "Oracle" / "Transport" / "Schema.lean"
VECTORS_JSON = TESTS_DIR / "vectors" / "transport_fsm.json"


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

    def test_dirty_generation(self) -> None:
        # Generation reads and invalid data reads do not consume the pending change.
        cmds = [
            "TRANSPORT_PCI_TRACE|0x100000000|8|0,65536|0|0|UC:0:01;UC:0:02;RC:21:1;"
            "RDC:1:2;RC:21:1;RDC:0:1;RC:21:1;RDC:0:1;RC:21:1",
            "TRANSPORT_MMIO_TRACE|0x100000000|8|0,65536|UC:0:01;UC:0:02;R:252:4;"
            "R:257:2;R:252:4;R:256:1;R:252:4;R:256:1;R:252:4",
        ]
        self.assertEqual([result.split("|")[-1] for result in run_oracle_lines(cmds)],
                         ["OK,OK,R:0,E:CFG_OOB,R:0,R:2,R:1,R:2,R:1"] * 2)

    def test_deferred_update_preserves_observed_generation(self) -> None:
        # Read the old dirty value during suspension, then the deferred one on resume.
        cmds = [
            "TRANSPORT_PCI_TRACE|0x80100000000|8|0,65536|0|0|WC:20:1:1;WC:20:1:3;WC:8:4:1;"
            "WC:12:4:2049;WC:20:1:11;WC:20:1:15;UC:0:01;WC:20:1:31;CS:1;UC:0:02;"
            "RDC:0:1;RC:21:1;WC:20:1:31;CR:1;RC:21:1;RDC:0:1;RC:21:1",
            "TRANSPORT_MMIO_TRACE|0x80100000000|8|0,65536|W:112:4:1;W:112:4:3;W:36:4:1;"
            "W:32:4:2049;W:112:4:11;W:112:4:15;UC:0:01;W:112:4:31;CS:1;UC:0:02;"
            "R:256:1;R:252:4;W:112:4:31;CR:1;R:252:4;R:256:1;R:252:4",
        ]
        self.assertEqual([result.split("|")[-1] for result in run_oracle_lines(cmds)],
                         ["OK," * 10 + "R:1,R:1,OK,OK,R:1,R:2,R:2"] * 2)

    def test_pci_snapshot_coalesces_256_updates(self) -> None:
        # Each version has equal halves. Reading low=0 and high=256 must not succeed.
        updates = ",".join("2=0@" + i.to_bytes(4, "little").hex() * 2 for i in range(1, 257))
        cmd = "TRANSPORT_CONFIG_TRACE|pci|0000000000000000|"
        results = run_oracle_lines([
            cmd + f"SNAP64:0:1:{updates}",
            cmd + f"SNAP64:0:2:{updates}",
            # A later update cannot tear two words already read.
            cmd + "SNAP64:0:1:3=0@0100000001000000",
        ])
        self.assertEqual([r.split("|")[-1] for r in results],
                         ["SNAP_FAIL", "SNAP_OK:0x10000000100:4:7", "SNAP_OK:0x0:0:3"])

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

    def test_128bit_offered_admin_vq_and_bridged_kick_outcome(self) -> None:
        offered_128 = (1 << 64) | (1 << 32)
        cmds = [
            f"TRANSPORT_LIFECYCLE|pci|0x{offered_128:x}|WS:1;WS:3;WF:1:1;WF:2:1;WS:11;WS:15",
            f"TRANSPORT_PCI_TRACE|0x{offered_128:x}|8|0x100000000,0x100000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x08:4:2;WC:0x0C:4:1;WC:0x14:1:11",
            f"TRANSPORT_MMIO_TRACE|0x{offered_128:x}|8|0x100000000,0x100000|W:0x070:4:1;W:0x070:4:3;W:0x024:4:1;W:0x020:4:1;W:0x024:4:2;W:0x020:4:1;W:0x070:4:11",
            "TRANSPORT_PCI_TRACE|0x20100000000|8|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x201;WC:0x14:1:11;"
            "WC:0x16:2:1;RC:0x18:2;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;"
            "WC:0x14:1:15;N:2:1|0:1:1:4",
            "TRANSPORT_PCI_TRACE|0x10100000000|0|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x101;RC:0x38:2;RC:0x3A:2;WC:0x14:1:11;"
            "WC:0x1A:2:0;WC:0x20:4:0x1000;WC:0x3A:2:1",
            "TRANSPORT_MMIO_TRACE|0x10100000000|0|0x100000000,0x100000|"
            "W:0x070:4:1;W:0x070:4:3;W:0x024:4:1;W:0x020:4:0x101;R:0x0C0:4;DCHK:R:0x0C0:4;W:0x070:4:11;DCHK:R:0x0C0:4;W:0x0C0:4:1",
            "TRANSPORT_PCI_TRACE|0x4500000000|8|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x45;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;"
            "WC:0x14:1:15;N:4:0x80000;BP:0:R",
            "TRANSPORT_PCI_TRACE|0x20100000000|0,16|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x201;WC:0x14:1:11;"
            "WC:0x16:2:2;RC:0x18:2;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;"
            "WC:0x14:1:15;BS:2:P:1:0:0x100005000:64:2;BS:2:C:0:8;BS:2:N:0:0;ISR|0:2:1:4",
            "TRANSPORT_PCI_TRACE|0x80100000000|8|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;WC:0x14:1:15;"
            "WC:0x14:1:31;CS:1;UC:0:deadbeef;RDC:0:4;RC:0x15:1;ISR;WC:0x14:1:31;CR:1;RDC:0:4;RC:0x15:1;ISR",
            "TRANSPORT_MMIO_TRACE|0x80100000000|8|0x100000000,0x100000|"
            "W:0x070:4:1;W:0x070:4:3;W:0x024:4:1;W:0x020:4:0x801;W:0x070:4:11;"
            "W:0x038:4:8;W:0x080:4:0x1000;W:0x084:4:1;W:0x090:4:0x2000;W:0x094:4:1;W:0x0A0:4:0x3000;W:0x0A4:4:1;W:0x044:4:1;"
            "W:0x070:4:15;BS:0:P:1:0:0x100005000:64:2;W:0x044:4:0;W:0x070:4:31;CS:1",
        ]
        out = run_oracle_lines(cmds)
        self.assertEqual(len(out), len(cmds))
        self.assertTrue(out[0].startswith(f"RES|15|0x{offered_128:x}|1|0|"), out[0])
        self.assertTrue(out[1].startswith(f"RES|11|0x{offered_128:x}|1|0|"), out[1])
        self.assertTrue(out[2].startswith(f"RES|11|0x{offered_128:x}|1|0|"), out[2])
        self.assertIn("R:64,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK", out[3], out[3])
        self.assertIn("E:INVALID_ACCESS,E:INVALID_ACCESS,OK,E:BAD_QSEL,E:QCFG_DISALLOWED,E:BAD_QSEL", out[4], out[4])
        self.assertIn("E:RING_RESET_UNNEGOTIATED,DCHK:0,OK,DCHK:1,E:BAD_QSEL", out[5], out[5])
        self.assertIn("OK:KFAULT:C1", out[6], out[6])
        self.assertIn("R:64,OK,OK,OK,OK,OK,OK,OK,OK,OK,B_SPLIT_POPPED_U0_F0_C0,B_SPLIT_COMPLETED_U0_F0_C0,B_SPLIT_NOTIFY_1_U1_F0_C0,R:1", out[7], out[7])
        self.assertIn("OK,R:0,R:0,R:0,OK,OK,R:4022250974,R:1,R:2", out[8], out[8])
        self.assertTrue(out[9].startswith("RES|27|"), out[9])

    def test_pci_queue_size_packed_offered_but_declined(self) -> None:
        base = (
            "TRANSPORT_PCI_TRACE|0x500000000|3|0,65536|0|0|"
            "RC:24:2;WC:20:1:1;WC:20:1:3;WC:8:4:1;WC:12:4:{feat};WC:20:1:11;RC:20:1;WC:22:2:0;RC:24:2;"
            "WC:32:4:4096;WC:40:4:8192;WC:48:4:12288;WC:28:2:1;RC:24:2"
        )
        cmds = [
            base.format(feat=1),  # PACKED offered and declined -> reads 2, enables at 2.
            base.format(feat=5),  # PACKED offered and locked -> reads 3, enables at 3.
            # Extended checks: pre-lock PACKED write, rejected size 3 in Split mode, unavailable/OOB/1/300/admin queues.
            "TRANSPORT_PCI_TRACE|0x30500000000|3,0,1,300|0x100000000,0x100000|0|0|"
            "RC:0x18:2;WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x205;RC:0x18:2;"
            "WC:0x0C:4:0x201;WC:0x14:1:11;RC:0x18:2;WC:0x18:2:3;"
            "WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;RC:0x18:2;"
            "WC:0x16:2:1;RC:0x18:2;WC:0x16:2:2;RC:0x18:2;WC:0x16:2:3;RC:0x18:2;WC:0x16:2:9;RC:0x18:2;WC:0x16:2:4;RC:0x18:2|0:4:1:4",
            # Valid Split write (1) preserved on readback; per-queue reset restores 2 and re-enables at 2.
            "TRANSPORT_PCI_TRACE|0x10500000000|3|0x100000000,0x100000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x101;WC:0x14:1:11;WC:0x18:2:1;RC:0x18:2;"
            "WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;"
            "WC:0x14:1:15;WC:0x3A:2:1;CQR:0;RC:0x18:2;"
            "WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;RC:0x18:2",
            # PACKED per-queue reset retains 3; full device reset returns 2 (pre-negotiation).
            "TRANSPORT_PCI_TRACE|0x10500000000|3|0x100000000,0x100000|0|0|"
            "RC:0x18:2;WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x105;RC:0x18:2;WC:0x14:1:11;RC:0x18:2;"
            "WC:0x20:4:0x1000;WC:0x24:4:1;WC:0x28:4:0x2000;WC:0x2C:4:1;WC:0x30:4:0x3000;WC:0x34:4:1;WC:0x1C:2:1;"
            "WC:0x14:1:15;RC:0x18:2;WC:0x3A:2:1;CQR:0;RC:0x18:2;WC:0x14:1:0;RC:0x18:2",
        ]
        out = run_oracle_lines(cmds)
        self.assertEqual(len(out), 5)
        for idx, sz in ((0, 2), (1, 3)):
            self.assertIn(f"|{sz}:1:0:0x1000:0x2000:0x3000:65535|", out[idx], out[idx])
            self.assertEqual(
                out[idx].split("|")[-1],
                f"R:2,OK,OK,OK,OK,OK,R:11,OK,R:{sz},OK,OK,OK,OK,R:{sz}",
            )
        self.assertIn("|2:1:0:0x100001000:0x100002000:0x100003000:65535,", out[2], out[2])
        self.assertEqual(
            out[2].split("|")[-1],
            "R:2,OK,OK,OK,OK,R:2,OK,OK,R:2,E:BAD_QSIZE,OK,OK,OK,OK,OK,OK,OK,R:2,OK,R:0,OK,R:1,OK,R:256,OK,R:0,OK,R:64",
        )
        self.assertIn("|2:1:0:0x100001000:0x100002000:0x100003000:65535|", out[3], out[3])
        self.assertEqual(
            out[3].split("|")[-1],
            "OK,OK,OK,OK,OK,OK,R:1,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,R:2,OK,OK,OK,OK,OK,OK,OK,R:2",
        )
        self.assertIn("|3:0:0:", out[4], out[4])
        self.assertEqual(
            out[4].split("|")[-1],
            "R:2,OK,OK,OK,OK,R:2,OK,R:3,OK,OK,OK,OK,OK,OK,OK,OK,R:3,OK,OK,R:3,OK,R:2",
        )


if __name__ == "__main__":
    unittest.main()
