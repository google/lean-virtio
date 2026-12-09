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

"""Unit tests for `check_rc11_litmus.py` and the `rc11_litmus` CLI."""

from __future__ import annotations

import contextlib
import io
from pathlib import Path
import sys
import unittest
from unittest import mock


TESTS_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TESTS_DIR.parents[1]
TOOLS_DIR = LEAN_VIRTIO_DIR / "tools" / "audit"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import check_rc11_litmus  # noqa: E402


class TestRc11LitmusCheck(unittest.TestCase):
    def test_lean_enumeration_and_lb_separation(self) -> None:
        results = check_rc11_litmus.run_lean_litmus(LEAN_VIRTIO_DIR)
        spec_names = {s.name for s in check_rc11_litmus.SPECS}
        self.assertEqual(set(results.keys()), spec_names)
        for name, row in results.items():
            self.assertTrue(row["pass"], f"Lean enumeration failed for {name}: {row}")
        lb = results["LB"]
        self.assertTrue(lb["observedNoNTA"])
        self.assertFalse(lb["observedConsistent"])
        self.assertFalse(lb["observedSC"])

    def test_missing_external_tools_skip_with_warning(self) -> None:
        stdout_buf = io.StringIO()
        stderr_buf = io.StringIO()
        with (
            mock.patch.object(check_rc11_litmus, "_find_tool", return_value=None),
            contextlib.redirect_stdout(stdout_buf),
            contextlib.redirect_stderr(stderr_buf),
        ):
            rc_default = check_rc11_litmus.main([])
        self.assertEqual(rc_default, 0)
        self.assertIn("WARNING: `herd7`", stderr_buf.getvalue())
        self.assertIn("WARNING: `genmc`", stderr_buf.getvalue())
        self.assertIn("22/22 RC11 litmus differential checks passed", stdout_buf.getvalue())

        stdout_req = io.StringIO()
        stderr_req = io.StringIO()
        with (
            mock.patch.object(check_rc11_litmus, "_find_tool", return_value=None),
            contextlib.redirect_stdout(stdout_req),
            contextlib.redirect_stderr(stderr_req),
        ):
            rc_req = check_rc11_litmus.main(["--require-external"])
        self.assertEqual(rc_req, 1)

    def test_external_differential_when_tools_present(self) -> None:
        herd7_bin = check_rc11_litmus._find_tool("herd7")
        genmc_bin = check_rc11_litmus._find_tool("genmc")
        if herd7_bin is None or genmc_bin is None:
            self.skipTest("herd7 or genmc not installed")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = check_rc11_litmus.main(["--require-external"])
        self.assertEqual(rc, 0)
        self.assertIn("22/22 RC11 litmus differential checks passed", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
