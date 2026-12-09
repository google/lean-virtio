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

"""Oracle vector and parser/range checks for §5.4 Entropy (`Oracle/Device/`).

Verifies:
1. All 3 Entropy opcodes in `LeanVirtio/Oracle/Device/Schema.lean` (`DEVICE_ENTROPY_CONFIG`,
   `DEVICE_ENTROPY_REQUEST`, `DEVICE_ENTROPY_TRACE`) and `fromWireTag?_wireTag`.
2. All static vectors in `tests/oracle/vectors/device_entropy.json` match `lean_virtio_oracle`
   and use `"lean_decls"` (plural).
3. Strict fail-closed `ERR|PARSE` and `ERR|RANGE` rejection across all 3 opcodes.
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
SCHEMA_LEAN = SPEC_ROOT / "LeanVirtio" / "Oracle" / "Device" / "Schema.lean"
VECTORS_JSON = TESTS_DIR / "vectors" / "device_entropy.json"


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


if __name__ == "__main__":
    unittest.main()
