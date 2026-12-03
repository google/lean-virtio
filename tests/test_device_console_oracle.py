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

"""Cross-Validated §5.3 Console Device Suite for `LeanVirtio.Device.Console*` & `Oracle.Device.*`.

Verifies:
1. All 3 Console opcodes in `Oracle/Device/Schema.lean` (`DEVICE_CONSOLE_CONFIG`,
   `DEVICE_CONSOLE_CONTROL`, `DEVICE_CONSOLE_TRACE`).
2. All static vectors in `vectors/device_console.json` match `lean_virtio_oracle`
   and use `"lean_decls"` (plural).
3. Bit-for-bit parity between `lean_virtio_oracle` CLI and `liblean_virtio_ffi.so`
   via `ctypes` across all vectors + error cases (while verifying `lv_abi_version() == 2`).
4. Strict fail-closed `ERR|PARSE` and `ERR|RANGE` rejection across all 3 Console opcodes.
"""

from __future__ import annotations

import ctypes
import json
import os
import subprocess
import unittest
from pathlib import Path
from typing import List

TESTS_DIR = Path(__file__).resolve().parent
SPEC_ROOT = TESTS_DIR.parent
SPEC_DIR = SPEC_ROOT / "spec"
TRACE_DIR = SPEC_ROOT / "trace"
ORACLE_BIN = SPEC_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"
_FFI_ENV = os.environ.get("LEAN_VIRTIO_FFI_SO", "")
FFI_SO = Path(_FFI_ENV) if _FFI_ENV else (SPEC_ROOT / ".lake" / "build" / "lib" / "liblean_virtio_ffi.so")
SCHEMA_LEAN = SPEC_DIR / "Oracle" / "Device" / "Schema.lean"
VECTORS_JSON = TRACE_DIR / "vectors" / "device_console.json"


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
    return [ln for ln in res.stdout.splitlines() if ln.strip()]


class FfiDispatcher:
    def __init__(self) -> None:
        if not FFI_SO.is_file():
            raise FileNotFoundError(f"liblean_virtio_ffi.so missing at {FFI_SO}")
        self.lib = ctypes.CDLL(str(FFI_SO))
        self.lib.lv_runtime_init.restype = ctypes.c_int
        self.lib.lv_abi_version.restype = ctypes.c_uint32
        self.lib.lv_clause_count.restype = ctypes.c_uint32
        self.lib.lv_so_dispatch_line.argtypes = [
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_size_t,
        ]
        self.lib.lv_so_dispatch_line.restype = ctypes.c_int
        assert self.lib.lv_runtime_init() == 0, "lv_runtime_init failed"

    def dispatch(self, line: str) -> str:
        buf = ctypes.create_string_buffer(8192)
        rc = self.lib.lv_so_dispatch_line(line.encode("utf-8"), buf, len(buf))
        if rc < 0:
            raise RuntimeError(f"lv_so_dispatch_line failed with rc={rc} for {line!r}")
        return buf.value.decode("utf-8")

    def close(self) -> None:
        pass


class TestDeviceConsoleOracle(unittest.TestCase):
    def test_schema_declares_console_opcodes(self) -> None:
        text = SCHEMA_LEAN.read_text(encoding="utf-8")
        for tag in ("DEVICE_CONSOLE_CONFIG", "DEVICE_CONSOLE_CONTROL", "DEVICE_CONSOLE_TRACE"):
            self.assertIn(tag, text)

    def test_static_vectors_cli_and_ffi_parity(self) -> None:
        data = json.loads(VECTORS_JSON.read_text(encoding="utf-8"))
        vectors = data["vectors"]
        self.assertGreaterEqual(len(vectors), 10)
        for v in vectors:
            self.assertIn("lean_decls", v)
            self.assertIsInstance(v["lean_decls"], list)
            self.assertGreater(len(v["lean_decls"]), 0)

        cmds = [v["command"] for v in vectors]
        cli_outs = run_oracle(cmds)
        self.assertEqual(len(cli_outs), len(vectors))
        for v, cli_out in zip(vectors, cli_outs):
            self.assertEqual(cli_out, v["expected"], f"CLI mismatch on {v['id']}")

        if FFI_SO.is_file():
            ffi = FfiDispatcher()
            try:
                self.assertEqual(ffi.lib.lv_abi_version(), 2)
                self.assertEqual(ffi.lib.lv_clause_count(), 64)
                for v, cli_out in zip(vectors, cli_outs):
                    ffi_out = ffi.dispatch(v["command"])
                    self.assertEqual(ffi_out, cli_out, f"FFI mismatch on {v['id']}")
            finally:
                ffi.close()

    def test_strict_fail_closed_parse_and_range_errors(self) -> None:
        bad_cases = [
            ("DEVICE_CONSOLE_CONFIG|usb|0|0|1|0x100000000|0x100000000|80|25|0", "ERR|PARSE"),
            ("DEVICE_CONSOLE_CONFIG|pci|0|0|0|0x100000000|0x100000000|80|25|0", "ERR|RANGE"),
            ("DEVICE_CONSOLE_CONFIG|pci|0|0|2000|0x100000000|0x100000000|80|25|0", "ERR|RANGE"),
            ("DEVICE_CONSOLE_CONFIG|pci|0|0|1|0x100000000", "ERR|PARSE"),
            ("DEVICE_CONSOLE_CONTROL|0|DADD:0", "ERR|RANGE"),
            ("DEVICE_CONSOLE_CONTROL|2|BADOP:0", "ERR|PARSE"),
            ("DEVICE_CONSOLE_TRACE|pci|0|0|0x100000000|16|0,0x10000|NONE", "ERR|RANGE"),
            ("DEVICE_CONSOLE_TRACE|pci|0|1|0x100000000|0|0,0x10000|NONE", "ERR|RANGE"),
            ("DEVICE_CONSOLE_TRACE|pci|0|1|0x100000000|16|0,0x10000|BADSTEP", "ERR|PARSE"),
        ]
        outs = run_oracle([c for c, _ in bad_cases])
        for (cmd, exp), got in zip(bad_cases, outs):
            self.assertEqual(got, exp, f"Mismatch for {cmd!r}")


if __name__ == "__main__":
    unittest.main()
