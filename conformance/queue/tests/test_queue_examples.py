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

"""Tests for the starter integration examples (`conformance/queue/examples/`).

Builds and runs `minimal_c_sut.c` (strict warnings, then ASan + UBSan) and the
zero-dependency `rust_ffi_skeleton.rs` against a static library of the C99
runner, and checks their summary counters against the vector JSON.

Run: python3 -B -m unittest discover -s conformance/queue/tests \
         -p 'test_queue_examples.py' -v
"""

from __future__ import annotations

import base64
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

TESTS_DIR = Path(__file__).resolve().parent
QUEUE_DIR = TESTS_DIR.parent
VECTORS_DIR = QUEUE_DIR / "vectors"
C_DIR = QUEUE_DIR / "c"
C_SRC = C_DIR / "conformance_runner.c"
EXAMPLES_DIR = QUEUE_DIR / "examples"
MINIMAL_C = EXAMPLES_DIR / "minimal_c_sut.c"
RUST_SKELETON = EXAMPLES_DIR / "rust_ffi_skeleton.rs"

EXPECTED_SUITES = 4
EXPECTED_VECTORS = 68
EXPECTED_STEPS = 85
EXPECTED_NEG_STRUCTURAL = 7
C_FLAGS = ["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-Wshadow",
           "-Wconversion", "-DVQ_CONF_LIBRARY_ONLY", "-I", str(C_DIR)]
SANITIZER_FLAGS = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                   "-fno-omit-frame-pointer"]

# Feature bits (conformance_runner.h) and VTR1 trace tags (SCHEMA.md).
F_INDIRECT_DESC = 1 << 28
F_EVENT_IDX = 1 << 29
F_VERSION_1 = 1 << 32
F_RING_PACKED = 1 << 34
F_IN_ORDER = 1 << 35
MINIMAL_MASK = F_VERSION_1 | F_EVENT_IDX | F_IN_ORDER
HEADER_FLAG_RING_PACKED = 1 << 4
TAG_NEGOTIATE_FEATURES = 0x01
TAG_PUBLISH_INDIRECT_CHAIN = 0x0A
TAG_PUBLISH_PACKED_CHAIN = 0x0B


def _all_vectors() -> list[dict]:
    out: list[dict] = []
    for sf in sorted(VECTORS_DIR.glob("*.json")):
        out.extend(json.loads(sf.read_text(encoding="utf-8"))["vectors"])
    return out


def _required_features(vec: dict) -> int:
    """`features_u64` | trace-negotiated bits | RING_PACKED | INDIRECT_DESC use."""
    req = int(vec["features_u64"], 16)
    raw = base64.b64decode(vec["vtrace_b64"], validate=True)
    if raw[7] & HEADER_FLAG_RING_PACKED:
        req |= F_RING_PACKED
    pos = 16
    while pos + 4 <= len(raw):
        _, tag, plen = struct.unpack_from("<BBH", raw, pos)
        payload = raw[pos + 4 : pos + 4 + plen]
        if tag == TAG_NEGOTIATE_FEATURES and plen == 8:
            req |= struct.unpack_from("<Q", payload, 0)[0]
        elif tag == TAG_PUBLISH_INDIRECT_CHAIN:
            req |= F_INDIRECT_DESC
        elif tag == TAG_PUBLISH_PACKED_CHAIN and plen >= 5 and payload[4] != 0:
            req |= F_INDIRECT_DESC
        pos += 4 + plen
    return req


def _expected_minimal() -> tuple[int, int, int]:
    """(checked vectors, skipped vectors, checked steps) for MINIMAL_MASK."""
    vecs = _all_vectors()
    ok = [v for v in vecs if _required_features(v) & ~MINIMAL_MASK == 0]
    for v in ok:  # The mask alone must select split, direct-only vectors.
        assert v["ring"] == "split", v["id"]
    steps = sum(len(v["allowed_outcomes"]["oasis_strict"]["steps"]) for v in ok)
    return len(ok), len(vecs) - len(ok), steps


def _parse_summary(stdout: str) -> dict[str, int]:
    line = next(ln for ln in stdout.splitlines() if ln.startswith("suites_checked="))
    return {k: int(v) for k, v in (tok.split("=", 1) for tok in line.split())}


def _run(cmd: list[str]) -> subprocess.CompletedProcess:
    # Run from an unrelated working directory to prove cwd independence.
    with tempfile.TemporaryDirectory() as cwd:
        return subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True, timeout=600)


def _rustc() -> str | None:
    found = shutil.which("rustc")
    if found:
        return found
    home = Path(os.path.expanduser("~")) / ".cargo" / "bin" / "rustc"
    return str(home) if home.is_file() and os.access(home, os.X_OK) else None


class ExampleInventoryTest(unittest.TestCase):
    def test_examples_present_and_licensed(self) -> None:
        for path in (MINIMAL_C, RUST_SKELETON):
            with self.subTest(path=path.name):
                self.assertIn("Copyright 2026 Google LLC", path.read_text(encoding="utf-8"))
        rust_src = RUST_SKELETON.read_text(encoding="utf-8")
        self.assertIn("conformance_runner.h", rust_src)
        self.assertIn("cargo:rerun-if-env-changed=VQ_CONF_C_DIR", rust_src)
        self.assertIn('#[cfg(target_pointer_width = "64")]', rust_src)

    def test_expected_counts_are_consistent(self) -> None:
        checked, skipped, steps = _expected_minimal()
        self.assertEqual(checked + skipped, EXPECTED_VECTORS)
        self.assertGreater(checked, 0)
        self.assertGreater(skipped, 0)
        self.assertLess(steps, EXPECTED_STEPS)


class MinimalCSutTest(unittest.TestCase):
    def setUp(self) -> None:
        cc = shutil.which("cc")
        if cc is None:
            raise unittest.SkipTest("no C compiler (`cc`) on PATH")
        self.cc = cc
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def _build_and_run(self, *flags: str) -> None:
        exe = str(Path(self.tmp.name) / "minimal_c_sut")
        res = subprocess.run([self.cc, *C_FLAGS, *flags, str(MINIMAL_C), str(C_SRC), "-o", exe],
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.assertEqual(res.returncode, 0, res.stderr)
        res = _run([exe, str(VECTORS_DIR)])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertNotIn("[FAIL]", res.stderr)
        checked, skipped, steps = _expected_minimal()
        s = _parse_summary(res.stdout)
        self.assertEqual(s["suites_checked"], EXPECTED_SUITES)
        self.assertEqual(s["vectors_checked"], checked)
        self.assertEqual(s["vectors_skipped"], skipped)
        self.assertEqual(s["vectors_failed"], 0)
        self.assertEqual(s["steps_checked"], steps)
        self.assertEqual(s["negative_selftests_passed"], EXPECTED_NEG_STRUCTURAL)

    def test_strict_build_passes(self) -> None:
        self._build_and_run("-O2")

    def test_asan_ubsan_clean(self) -> None:
        probe = subprocess.run([self.cc, *SANITIZER_FLAGS, "-x", "c", "-", "-o", "/dev/null"],
                               input="int main(void) { return 0; }\n",
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if probe.returncode != 0:
            raise unittest.SkipTest(f"sanitizers unavailable: {probe.stderr}")
        self._build_and_run("-O1", "-g", *SANITIZER_FLAGS)

    def test_usage_error_without_argument(self) -> None:
        exe = str(Path(self.tmp.name) / "minimal_c_sut")
        res = subprocess.run([self.cc, *C_FLAGS, "-O2", str(MINIMAL_C), str(C_SRC), "-o", exe],
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.assertEqual(res.returncode, 0, res.stderr)
        res = _run([exe])
        self.assertEqual(res.returncode, 2)
        self.assertIn("usage:", res.stderr)


class RustFfiSkeletonTest(unittest.TestCase):
    def test_skeleton_passes_every_vector(self) -> None:
        cc, ar, rustc = shutil.which("cc"), shutil.which("ar"), _rustc()
        if cc is None or ar is None:
            raise unittest.SkipTest("no `cc` / `ar` on PATH")
        if rustc is None:
            raise unittest.SkipTest("no `rustc` on PATH or under ~/.cargo")
        with tempfile.TemporaryDirectory() as tmp:
            obj, lib = Path(tmp) / "vq_conf.o", Path(tmp) / "libvq_conf.a"
            exe = Path(tmp) / "rust_ffi_skeleton"
            for cmd in (
                [cc, "-std=c99", "-O2", "-fPIC", "-DVQ_CONF_LIBRARY_ONLY", "-c", str(C_SRC),
                 "-o", str(obj)],
                [ar, "crs", str(lib), str(obj)],
                [rustc, "--edition", "2021", "-O", "-D", "warnings", str(RUST_SKELETON),
                 "-L", f"native={tmp}", "-l", "static=vq_conf", "-o", str(exe)],
            ):
                res = _run(cmd)
                self.assertEqual(res.returncode, 0, f"{cmd[0]}: {res.stderr}")
            res = _run([str(exe), str(VECTORS_DIR)])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        s = _parse_summary(res.stdout)
        self.assertEqual(s["suites_checked"], EXPECTED_SUITES)
        self.assertEqual(s["vectors_checked"], EXPECTED_VECTORS)
        self.assertEqual(s["vectors_skipped"], 0)
        self.assertEqual(s["vectors_failed"], 0)
        self.assertEqual(s["steps_checked"], EXPECTED_STEPS)
        self.assertEqual(s["negative_selftests_passed"], EXPECTED_NEG_STRUCTURAL)


if __name__ == "__main__":
    unittest.main()
