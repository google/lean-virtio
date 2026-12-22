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

"""Tests for `conformance/auditor/recorder/` (lv_trace_recorder.h, toy device, convert_log.py).

C parts skip cleanly without a C compiler; oracle parts skip cleanly when
`lean_virtio_oracle` is not built.
Run: `python3 -B -m unittest discover -s conformance/auditor/recorder/tests -v`
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

RECORDER_DIR = Path(__file__).resolve().parents[1]
AUDITOR_DIR = RECORDER_DIR.parent
REPO_ROOT = Path(__file__).resolve().parents[4]
EXAMPLES = RECORDER_DIR / "examples"
TOY_SRC = EXAMPLES / "toy_device.c"
RUST_SKELETON = EXAMPLES / "rust_ffi_skeleton.rs"
SELFTEST_SRC = RECORDER_DIR / "tests" / "recorder_selftest.c"
SCENARIOS_SRC = RECORDER_DIR / "tests" / "recorder_scenarios.c"
CONVERT = RECORDER_DIR / "convert_log.py"
LV_AUDIT = AUDITOR_DIR / "audit" / "lv_audit.py"
EXAMPLE_RULES = EXAMPLES / "example_rules.json"
EXAMPLE_LOG = EXAMPLES / "example_device.log"

sys.path.insert(0, str(RECORDER_DIR))
import convert_log  # noqa: E402


def _oracle() -> Path:
    env = os.environ.get("LEAN_VIRTIO_ORACLE")
    if env:
        return Path(env).expanduser().resolve()
    return REPO_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"


ORACLE = _oracle()
HAVE_ORACLE = ORACLE.is_file() and os.access(ORACLE, os.X_OK)
CC = shutil.which(os.environ.get("CC", "cc")) or shutil.which("cc")
needs_oracle = unittest.skipUnless(HAVE_ORACLE and LV_AUDIT.is_file(),
                                   f"oracle binary or lv_audit.py missing: {ORACLE}")
needs_cc = unittest.skipUnless(CC is not None, "no C compiler (cc) on PATH")

TOY_VARIANTS = {
    "pci-split": [],
    "pci-packed": ["--packed"],
    "mmio-split": ["--mmio"],
    "mmio-packed": ["--mmio", "--packed"],
}
SAN_FLAGS = ("-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-fno-omit-frame-pointer", "-g", "-O1")
STRICT_FLAGS = ("-Wextra", "-pedantic", "-Wshadow", "-Wconversion", "-Wformat=2")


def _have_sanitizers() -> str | None:
    """None if ASan/UBSan link, else the compiler's complaint."""
    probe = subprocess.run([CC, *SAN_FLAGS, "-x", "c", "-", "-o", os.devnull],
                           input="int main(void) { return 0; }\n", capture_output=True,
                           text=True, timeout=120)
    return None if probe.returncode == 0 else probe.stderr


def _int(v):
    return int(v, 0) if isinstance(v, str) else v


def _norm(v):
    """Normalizes lv-trace-v1 integer spellings ("0x10", "16", 16) for comparison."""
    if isinstance(v, str):
        try:
            return int(v, 0)
        except ValueError:
            return v
    if isinstance(v, list):
        return [_norm(x) for x in v]
    if isinstance(v, dict):
        return {k: _norm(x) for k, x in v.items()}
    return v


def read_trace(path: Path) -> list[dict]:
    return [json.loads(s) for s in path.read_text(encoding="utf-8").splitlines() if s.strip()]


def audit(trace: Path, *extra: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, "-B", str(LV_AUDIT), "audit", str(trace), "--oracle", str(ORACLE), *extra],
        capture_output=True, text=True, timeout=300)


def validate(trace: Path) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-B", str(LV_AUDIT), "validate", str(trace)],
                          capture_output=True, text=True, timeout=120)


class _CBuild:
    """Compiles the C programs once per test run into a temporary directory."""

    tmp: tempfile.TemporaryDirectory | None = None
    built: dict[str, Path] = {}

    @classmethod
    def build(cls, name: str, src: Path, extra_flags: tuple[str, ...] = ()) -> Path:
        key = name + "|" + " ".join(extra_flags)
        if key in cls.built:
            return cls.built[key]
        if cls.tmp is None:
            cls.tmp = tempfile.TemporaryDirectory(prefix="lv-recorder-")
        out = Path(cls.tmp.name) / f"{name}{len(cls.built)}"
        cmd = [CC, "-std=c99", "-Wall", "-Werror", *extra_flags, "-I", str(RECORDER_DIR),
               str(src), "-o", str(out)]
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
        if res.returncode != 0:
            raise AssertionError(f"compile failed: {' '.join(cmd)}\n{res.stderr}")
        cls.built[key] = out
        return out


@needs_cc
class ToyDeviceTest(unittest.TestCase):
    """Builds the instrumented toy device and checks the traces it records."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.toy = _CBuild.build("toy_device", TOY_SRC)
        cls.tmp = tempfile.TemporaryDirectory(prefix="lv-recorder-traces-")
        cls.dir = Path(cls.tmp.name)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def run_toy(self, name: str, *args: str) -> Path:
        out = self.dir / f"{name}.jsonl"
        res = subprocess.run([str(self.toy), *args, "-o", str(out)], capture_output=True,
                             text=True, timeout=60)
        self.assertEqual(res.returncode, 0, res.stderr)
        return out

    def test_strict_warning_flags(self) -> None:
        """The header and the toy also build cleanly with strict warning flags."""
        _CBuild.build("toy_device_strict", TOY_SRC, STRICT_FLAGS)

    def test_instrumentation_budget(self) -> None:
        """The toy needs only a handful of tagged lines (both transports together)."""
        lines = TOY_SRC.read_text(encoding="utf-8").splitlines()
        tagged = [ln for ln in lines if ln.rstrip().endswith("/* lv-rec */")]
        optional = [ln for ln in lines if ln.rstrip().endswith("/* lv-rec: optional */")]
        self.assertGreater(len(tagged), 0)
        self.assertLessEqual(len(tagged), 16, "\n".join(tagged))
        # queue_reset_done, suspend_done, resume_done: only for devices with those features
        self.assertLessEqual(len(optional), 3, "\n".join(optional))

    def test_ring_reset_restarts_queue_cursors(self) -> None:
        """After a RING_RESET queue reset the recorder reports the re-initialized
        rings from index 0 / wrap 1, exactly like the first bring-up."""
        for name, args in TOY_VARIANTS.items():
            with self.subTest(name):
                ring = "packed" if "--packed" in args else "split"
                trace = self.run_toy(f"rr-{name}", *args, "--ring-reset")
                res = validate(trace)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                recs = read_trace(trace)
                self.assertEqual(_int(recs[0]["device_features"]) >> 40 & 1, 1)
                self.assertFalse([r for r in recs if r["type"] == "note"])
                devs = [r for r in recs if r["type"] == "dev"]
                self.assertEqual(devs, [{"type": "dev", "event": "queue_reset_done", "queue": 0}])
                steps = [_norm(r) for r in recs if r["type"] == ring]
                self.assertEqual(len(steps), 10)
                for a, b in zip(steps[:5], steps[5:]):
                    self.assertEqual([(u["id"], u["len"]) for u in a["used"]],
                                     [(u["id"], u["len"]) for u in b["used"]])
                    if ring == "split":
                        self.assertEqual(a["avail_ring"], b["avail_ring"])
                        self.assertEqual(a["avail_idx"], b["avail_idx"])
                    else:
                        self.assertEqual([d["slot"] for d in a["descs"]],
                                         [d["slot"] for d in b["descs"]])

    def test_suspend_resume_events(self) -> None:
        for name, args in TOY_VARIANTS.items():
            with self.subTest(name):
                ring = "packed" if "--packed" in args else "split"
                trace = self.run_toy(f"sr-{name}", *args, "--suspend")
                res = validate(trace)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                recs = read_trace(trace)
                devs = [r for r in recs if r["type"] == "dev"]
                self.assertEqual(devs, [{"type": "dev", "event": "suspend_done", "ok": True},
                                        {"type": "dev", "event": "resume_done", "ok": True}])
                self.assertEqual(len([r for r in recs if r["type"] == ring]), 10)

    @needs_oracle
    def test_ring_reset_and_suspend_conformant(self) -> None:
        """Spec-legal queue reset and suspend/resume sessions audit CONFORMANT."""
        for mode in ("--ring-reset", "--suspend"):
            for name, args in TOY_VARIANTS.items():
                with self.subTest(mode=mode, variant=name):
                    res = audit(self.run_toy(f"a{mode}-{name}", *args, mode))
                    self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                    self.assertIn("CONFORMANT", res.stdout)

    def test_traces_validate(self) -> None:
        for name, args in TOY_VARIANTS.items():
            with self.subTest(name):
                trace = self.run_toy(name, *args)
                res = validate(trace)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                recs = read_trace(trace)
                self.assertEqual(recs[0]["type"], "header")
                ring = "packed" if "--packed" in args else "split"
                steps = [r for r in recs if r["type"] == ring]
                self.assertEqual(len(steps), 5)
                self.assertTrue(any(r["type"] == "reg" for r in recs))

    def test_recorded_split_content(self) -> None:
        """Descriptors, used elements and dirty ranges are derived by the recorder."""
        recs = read_trace(self.run_toy("content", *TOY_VARIANTS["pci-split"]))
        steps = [_norm(r) for r in recs if r["type"] == "split"]
        first = steps[0]
        self.assertEqual(first["avail_idx"], 2)
        self.assertEqual([a["head"] for a in first["avail_ring"]], [0, 2])
        self.assertEqual(first["used"], [{"id": 0, "len": 16}, {"id": 2, "len": 14}])
        self.assertEqual(first["dirty"], [[0x10010, 16], [0x10030, 14]])
        self.assertTrue(first["irq"])
        # Round 3 used an indirect table; round 4 suppressed the interrupt.
        self.assertEqual(len(steps[2]["indirect"]), 2)
        # Each split indirect entry names the INDIRECT descriptor whose table holds it.
        ind_descs = {d["idx"] for d in steps[2]["descs"] if d["flags"] & 4}
        self.assertEqual(len(ind_descs), 1)
        self.assertEqual({d["slot"] for d in steps[2]["indirect"]}, ind_descs)
        self.assertEqual(steps[3]["avail_flags"], 1)
        self.assertFalse(steps[3]["irq"])
        # Every dirty range of a clean run lies inside a writable descriptor seen so far.
        writable: list[tuple[int, int]] = []
        for st in steps:
            for d in st["descs"] + st["indirect"]:
                if d["flags"] & 2:
                    writable.append((d["addr"], d["len"]))
            for addr, ln in st["dirty"]:
                self.assertTrue(any(a <= addr and addr + ln <= a + l for a, l in writable),
                                f"dirty {addr:#x}+{ln} outside writable buffers")

    def test_recorded_packed_used_lengths(self) -> None:
        """Packed toy sets VIRTQ_DESC_F_WRITE when used_len > 0 and recorder emits exact lens."""
        for name in ("pci-packed", "mmio-packed"):
            with self.subTest(name):
                recs = read_trace(self.run_toy(f"pklen-{name}", *TOY_VARIANTS[name]))
                steps = [_norm(r) for r in recs if r["type"] == "packed"]
                self.assertEqual(len(steps), 5)
                self.assertEqual([u["len"] for u in steps[0]["used"]], [16, 14])
                self.assertEqual([u["len"] for u in steps[1]["used"]], [14])
                self.assertEqual([u["len"] for u in steps[2]["used"]], [10])
                self.assertEqual([u["len"] for u in steps[3]["used"]], [5])
                self.assertEqual([u["len"] for u in steps[4]["used"]], [0])

    @needs_oracle
    def test_clean_runs_conformant(self) -> None:
        for name, args in TOY_VARIANTS.items():
            with self.subTest(name):
                res = audit(self.run_toy(name, *args))
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("CONFORMANT", res.stdout)

    @needs_oracle
    def test_bug_runs_report_violations(self) -> None:
        cases = [
            ("bug-used-len", ["--bug"], "used_len_exceeds_writable_cap"),
            ("bug-used-len-mmio", ["--mmio", "--bug"], "used_len_exceeds_writable_cap"),
            ("bug-used-len-packed", ["--packed", "--bug=used-len"], "used_len_exceeds_writable_cap"),
            ("bug-ro-write", ["--bug=readonly-write"], "dirty_outside_writable"),
            ("bug-ro-write-packed", ["--packed", "--bug=readonly-write"], "dirty_outside_writable"),
        ]
        for name, args, reason in cases:
            with self.subTest(name):
                trace = self.run_toy(name, *args)
                res = audit(trace, "--format", "json")
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                doc = json.loads(res.stdout)
                self.assertEqual(doc["verdict"], "violations")
                reasons = {f.get("reason") for f in doc["findings"]}
                self.assertIn(reason, reasons)
                self.assertTrue(all(f.get("actor") == "device" for f in doc["findings"]
                                    if f.get("severity") == "error"))

    def test_lazy_device_abort(self) -> None:
        """A device that peeks and pops nothing calls lv_rec_queue_abort: the
        aborted steps emit no record and the chains are reported later."""
        for name, args in TOY_VARIANTS.items():
            with self.subTest(name):
                ring = "packed" if "--packed" in args else "split"
                eager = read_trace(self.run_toy(f"eager-{name}", *args))
                lazy_path = self.run_toy(f"lazy-{name}", *args, "--lazy")
                res = validate(lazy_path)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                lazy = read_trace(lazy_path)
                self.assertFalse([r for r in lazy if r["type"] == "note"])
                e_steps = [_norm(r) for r in eager if r["type"] == ring]
                l_steps = [_norm(r) for r in lazy if r["type"] == ring]
                # 5 kicks; the 1st and 3rd were peeked and aborted.
                self.assertEqual((len(e_steps), len(l_steps)), (5, 3))
                # The same chains, used elements and writes, in fewer steps.
                for key in ("descs", "indirect", "used"):
                    self.assertEqual([x for s in l_steps for x in s[key]],
                                     [x for s in e_steps for x in s[key]], key)
                self.assertEqual(sorted(x for s in l_steps for x in map(tuple, s["dirty"])),
                                 sorted(x for s in e_steps for x in map(tuple, s["dirty"])))
                # The first serviced step reports the chains of the aborted peek.
                self.assertEqual(len(l_steps[0]["used"]), 3)
                if ring == "split":
                    self.assertEqual([a["head"] for a in l_steps[0]["avail_ring"]], [0, 2, 4])
                if HAVE_ORACLE and LV_AUDIT.is_file():
                    res = audit(lazy_path)
                    self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                    self.assertIn("CONFORMANT", res.stdout)


@needs_cc
class RecorderSelftest(unittest.TestCase):
    """Stress program: tiny pools (compaction), caller storage, queue-only mode, notes."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.bin = _CBuild.build("recorder_selftest", SELFTEST_SRC, ("-Wextra", "-pedantic"))
        cls.tmp = tempfile.TemporaryDirectory(prefix="lv-recorder-selftest-")
        cls.dir = Path(cls.tmp.name)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def run_selftest(self, name: str, *args: str) -> Path:
        out = self.dir / f"{name}.jsonl"
        res = subprocess.run([str(self.bin), *args, "-o", str(out)], capture_output=True,
                             text=True, timeout=120)
        self.assertEqual(res.returncode, 0, res.stderr)
        return out

    def check_expected(self, trace: Path, steps: int, dirty_len: int) -> None:
        recs = read_trace(trace)
        hdr = _norm(recs[0])
        self.assertEqual(hdr["driver_features"], 1 << 32)
        self.assertEqual(hdr["queues"][0]["size"], 4)
        self.assertFalse([r for r in recs if r["type"] == "note"])
        st = [_norm(r) for r in recs if r["type"] == "split"]
        self.assertEqual(len(st), steps)
        for i, r in enumerate(st):
            head = i % 4
            self.assertEqual(r["dirty"], [[0x4000 + 16 * head, dirty_len]], f"step {i}")
            want_used = [] if i == 0 else [{"id": (i - 1) % 4, "len": 8}]
            self.assertEqual(r["used"], want_used, f"step {i}")
            self.assertEqual(r["irq"], i > 0)

    def test_diff_mode_compaction(self) -> None:
        """Diffing finds the 7 changed bytes; the same-value 8th byte is invisible."""
        self.check_expected(self.run_selftest("diff", "--steps", "300"), 300, 7)

    def test_notes_mode_exact(self) -> None:
        """lv_rec_note_write reports the exact 8-byte write, same-value byte included."""
        self.check_expected(self.run_selftest("notes", "--notes", "--steps", "300"), 300, 8)

    def test_index_wraparound(self) -> None:
        """avail/used idx wrap past 65535 without losing track."""
        trace = self.run_selftest("wrap", "--steps", "66000")
        self.check_expected(trace, 66000, 7)
        if HAVE_ORACLE and LV_AUDIT.is_file():
            res = audit(trace)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_snapshot_overflow_is_reported(self) -> None:
        recs = read_trace(self.run_selftest("overflow", "--scratch", "12", "--steps", "6"))
        notes = [r for r in recs if r["type"] == "note"]
        self.assertTrue(notes)
        self.assertIn("snapshot capacity exceeded", notes[0]["text"])

    @needs_oracle
    def test_selftest_traces_conformant(self) -> None:
        for name, args in (("a-diff", ()), ("a-notes", ("--notes",)), ("a-abort", ("--abort",))):
            with self.subTest(name):
                res = audit(self.run_selftest(name, "--steps", "200", *args))
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_abort_emits_nothing_and_keeps_chains_pending(self) -> None:
        """Peek + lv_rec_queue_abort before every step leaves the trace byte-identical:
        the aborted step emits no record, and the next begin/end still sees the
        chains the peek saw (including the 16-bit index wraparound)."""
        for name, args, steps in (("diff", (), "300"), ("notes", ("--notes",), "300"),
                                  ("wrap", (), "66000")):
            with self.subTest(name):
                plain = self.run_selftest(f"plain-{name}", "--steps", steps, *args)
                aborted = self.run_selftest(f"abort-{name}", "--abort", "--steps", steps, *args)
                self.assertEqual(aborted.read_bytes(), plain.read_bytes())
        self.check_expected(self.run_selftest("abort-check", "--abort", "--steps", "300"),
                            300, 7)

    def test_strict_and_sanitized_builds(self) -> None:
        """Strict warnings plus ASan/UBSan over the abort paths."""
        why = _have_sanitizers()
        if why is not None:
            self.skipTest(f"sanitizers unavailable: {why}")
        san = SAN_FLAGS
        strict = STRICT_FLAGS
        st = _CBuild.build("recorder_selftest_san", SELFTEST_SRC, (*strict, *san))
        toy = _CBuild.build("toy_device_san", TOY_SRC, (*strict, *san))
        runs = [[str(st), "--abort", "--steps", "300"],
                [str(st), "--abort", "--notes", "--steps", "300"],
                [str(st), "--abort", "--scratch", "12", "--steps", "20"]]
        runs += [[str(toy), *args, "--lazy"] for args in TOY_VARIANTS.values()]
        runs += [[str(toy), *args, mode] for args in TOY_VARIANTS.values()
                 for mode in ("--ring-reset", "--suspend")]
        for i, cmd in enumerate(runs):
            with self.subTest(cmd=cmd[1:]):
                out = self.dir / f"san{i}.jsonl"
                res = subprocess.run([*cmd, "-o", str(out)], capture_output=True, text=True,
                                     timeout=300)
                self.assertEqual(res.returncode, 0, res.stderr[-4000:])
                for bad in ("runtime error", "AddressSanitizer", "LeakSanitizer"):
                    self.assertNotIn(bad, res.stderr)


@needs_cc
class RecorderScenarios(unittest.TestCase):
    """Focused regressions: write-note routing, UTF-8, limits, packed id 0xFFFF,
    queue_reset gating and device event records (tests/recorder_scenarios.c)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.bin = _CBuild.build("recorder_scenarios", SCENARIOS_SRC, STRICT_FLAGS)
        cls.tmp = tempfile.TemporaryDirectory(prefix="lv-recorder-scenarios-")
        cls.dir = Path(cls.tmp.name)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def run_scenario(self, name: str, binary: Path | None = None) -> Path:
        out = self.dir / f"{name}.jsonl"
        res = subprocess.run([str(binary or self.bin), name, "-o", str(out)],
                             capture_output=True, text=True, timeout=120)
        self.assertEqual(res.returncode, 0, res.stderr)
        return out

    def test_note_write_after_abort_or_end_of_other_queue(self) -> None:
        """begin(q0); begin(q1); abort(q1) (or end(q1)); lv_rec_note_write(...):
        the write lands in q0's open step, never in the closed q1 step."""
        for name in ("lastq-abort", "lastq-end"):
            with self.subTest(name):
                trace = self.run_scenario(name)
                recs = [_norm(r) for r in read_trace(trace)]
                self.assertFalse([r for r in recs if r["type"] == "note"])
                q0 = [r for r in recs if r["type"] == "split" and r["queue"] == 0]
                q1 = [r for r in recs if r["type"] == "split" and r["queue"] == 1]
                self.assertEqual(len(q0), 1)
                self.assertEqual(q0[0]["dirty"], [[0x9000, 8]])
                self.assertEqual(q0[0]["used"], [{"id": 0, "len": 8}])
                self.assertEqual(len(q1), 2 if name == "lastq-end" else 1)
                for r in q1:
                    self.assertEqual(r["dirty"], [])
                if HAVE_ORACLE and LV_AUDIT.is_file():
                    res = audit(trace)
                    self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                    self.assertIn("CONFORMANT", res.stdout)

    def test_note_write_outside_step_is_flagged_once(self) -> None:
        recs = [_norm(r) for r in read_trace(self.run_scenario("stray-note"))]
        notes = [r["text"] for r in recs if r["type"] == "note"]
        self.assertEqual(len(notes), 1, notes)
        self.assertTrue(notes[0].startswith("lv-rec: "), notes[0])
        self.assertIn("lv_rec_note_write_q", notes[0])
        steps = [r for r in recs if r["type"] == "split"]
        self.assertEqual([s["dirty"] for s in steps], [[[0x9000, 8]]])

    def test_json_strings_are_valid_utf8(self) -> None:
        """Invalid UTF-8 in producer/note strings is \\u00XX-escaped; valid
        multi-byte sequences pass through; the output always decodes."""
        trace = self.run_scenario("utf8")
        raw = trace.read_bytes()
        text = raw.decode("utf-8")  # strict: raises on invalid UTF-8
        recs = [json.loads(s) for s in text.splitlines()]
        self.assertEqual(recs[0]["producer"], "caf\u00e9 dev \u00e9\u20ac\U0001F600")
        self.assertIn("\u00e9\u20ac\U0001F600".encode("utf-8"), raw)  # passed through raw
        self.assertIn(b"caf\\u00e9", raw)
        notes = [r["text"] for r in recs if r["type"] == "note"]
        self.assertEqual(notes[0], "overlong \u00c0\u00af surrogate \u00ed\u00a0\u0080 big "
                                   "\u00f4\u0090\u0080\u0080 trunc \u00e2\u0082 end \u00ff")
        self.assertEqual(notes[1], "ctl \u0001 quote \" backslash \\ del \x7f ok")
        self.assertEqual(notes[2], "tail \u00e2\u0082")
        res = validate(trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        if HAVE_ORACLE and LV_AUDIT.is_file():
            res = audit(trace)
            self.assertNotIn("Traceback", res.stderr)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_capacity_limits_fail_instead_of_clamping(self) -> None:
        res = subprocess.run([str(self.bin), "limits"], capture_output=True, text=True,
                             timeout=60)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn(
            "init_queues=-2 init_ram=-3 init_args=-1 init_nram0=-1 init_trans=-1 "
            "init_at_limit=0 setq_bad_ignored=1 close_cb=-1 snap_off_ok=1",
            res.stdout,
        )
        self.assertIn("n_queues=9 exceeds LV_REC_MAX_QUEUES=8", res.stderr)
        self.assertIn("n_ram=9 exceeds LV_REC_MAX_RAM=8", res.stderr)
        self.assertIn("-DLV_REC_MAX_QUEUES=9", res.stderr)

    def test_packed_buffer_id_ffff(self) -> None:
        """Buffer id 0xFFFF is an ordinary id: multi-slot chains keep their slot
        count, the used cursor stays in sync, and a reused id works."""
        trace = self.run_scenario("packed-ffff")
        steps = [_norm(r) for r in read_trace(trace) if r["type"] == "packed"]
        self.assertEqual(len(steps), 3)
        self.assertEqual([d["id"] for d in steps[0]["descs"]], [0xFFFF, 0xFFFF])
        self.assertEqual(steps[0]["used"], [])
        self.assertEqual(steps[1]["used"], [{"id": 0xFFFF, "len": 4, "slots": 2},
                                            {"id": 1, "len": 4, "slots": 1}])
        self.assertEqual(steps[1]["dirty"], [[0x9000, 4], [0x9200, 4]])
        self.assertEqual(steps[2]["used"], [{"id": 0xFFFF, "len": 6, "slots": 1}])
        self.assertEqual(steps[2]["dirty"], [[0x9300, 6]])
        if HAVE_ORACLE and LV_AUDIT.is_file():
            res = audit(trace)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("CONFORMANT", res.stdout)

    def test_queue_reset_write_needs_ring_reset(self) -> None:
        """A queue_reset write (PCI common 0x3A) restarts the queue cursors only
        when VIRTIO_F_RING_RESET is negotiated."""
        recs = [_norm(r) for r in read_trace(self.run_scenario("qreset-gate"))]
        steps = [r for r in recs if r["type"] == "split"]
        self.assertEqual(len(steps), 4)
        both = [{"slot": 0, "head": 0}, {"slot": 1, "head": 1}]
        self.assertEqual(steps[0]["avail_ring"], both)
        self.assertEqual(steps[1]["avail_ring"], [])     # not negotiated: ignored
        self.assertEqual(steps[2]["avail_ring"], both)
        self.assertEqual(steps[3]["avail_ring"], both)   # negotiated: cursors restarted
        self.assertEqual(steps[3]["used"], [])
        self.assertEqual(len(steps[3]["descs"]), 2)

    def test_device_event_records(self) -> None:
        trace = self.run_scenario("dev-events")
        devs = [r for r in read_trace(trace) if r["type"] == "dev"]
        self.assertEqual(devs, [
            {"type": "dev", "event": "queue_reset_done", "queue": 0},
            {"type": "dev", "event": "suspend_done", "ok": True},
            {"type": "dev", "event": "resume_done", "ok": False},
        ])
        res = validate(trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_packed_used_write_flag(self) -> None:
        """C-04: packed used descriptor Element Length is 0 when VIRTQ_DESC_F_WRITE is unset."""
        trace = self.run_scenario("packed-write-flag")
        res = validate(trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        steps = [_norm(r) for r in read_trace(trace) if r["type"] == "packed"]
        self.assertEqual(len(steps), 1)
        self.assertEqual(steps[0]["used"], [
            {"id": 0, "len": 12, "slots": 1},
            {"id": 1, "len": 0, "slots": 1},
        ])
        if HAVE_ORACLE and LV_AUDIT.is_file():
            aud = audit(trace)
            self.assertEqual(aud.returncode, 0, aud.stdout + aud.stderr)
            self.assertIn("CONFORMANT", aud.stdout)

    def test_end_read_fail_and_partial_dirty(self) -> None:
        """C-14 & W4: read_guest failure during queue_end emits an lv-rec: note and keeps
        already-observed dirty chunks from earlier parts of a multi-chunk segment."""
        trace = self.run_scenario("end-read-fail")
        res = validate(trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        recs = [_norm(r) for r in read_trace(trace)]
        steps = [r for r in recs if r["type"] == "split"]
        self.assertEqual(len(steps), 2)
        # Step 1: chunk 0 write at 0x900A preserved despite chunk 1 read failure.
        self.assertEqual(steps[0]["dirty"], [[0x900A, 1]])
        # Both steps trigger post-record lv-rec: degradation notes.
        notes = [r["text"] for r in recs if r["type"] == "note"]
        self.assertEqual(len(notes), 2, notes)
        for txt in notes:
            self.assertTrue(txt.startswith("lv-rec: "), txt)
            self.assertIn("read_guest failed", txt)

    def test_packed_desync_resync_and_recovery(self) -> None:
        """C-15: packed end-without-begin emits an lv-rec: note and resynchronizes pk_avail
        so subsequent steps recover instead of permanently wedging."""
        trace = self.run_scenario("packed-desync")
        res = validate(trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        recs = [_norm(r) for r in read_trace(trace)]
        steps = [r for r in recs if r["type"] == "packed"]
        notes = [r["text"] for r in recs if r["type"] == "note"]
        self.assertEqual(len(steps), 2)
        self.assertEqual(steps[0]["descs"], [])
        self.assertEqual(steps[0]["used"], [{"id": 10, "len": 4, "slots": 1}])
        self.assertEqual(len(notes), 1, notes)
        self.assertTrue(notes[0].startswith("lv-rec: "), notes[0])
        self.assertIn("resynchronized", notes[0])
        # Step 2 recovered cleanly: slot 1 scanned, diffed, and completed with no extra note.
        self.assertEqual([d["slot"] for d in steps[1]["descs"]], [1])
        self.assertEqual([d["id"] for d in steps[1]["descs"]], [11])
        self.assertEqual(steps[1]["dirty"], [[0x9100, 6]])
        self.assertEqual(steps[1]["used"], [{"id": 11, "len": 6, "slots": 1}])

    def test_null_and_empty_public_api(self) -> None:
        """C-17: lv_rec_note(NULL) and lv_rec_config_change(NULL / len=0) are ignored."""
        trace = self.run_scenario("null-api")
        res = validate(trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        recs = read_trace(trace)
        devs = [r for r in recs if r["type"] == "dev"]
        notes = [r for r in recs if r["type"] == "note"]
        self.assertEqual(devs, [{"type": "dev", "event": "config_change", "off": 4, "data": "abcd"}])
        self.assertEqual(notes, [{"type": "note", "text": "alive"}])

    def test_producer_copied_on_init(self) -> None:
        """W1: cfg->producer is copied during lv_rec_init so freeing it before lazy header is safe."""
        trace = self.run_scenario("producer-copy")
        res = validate(trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        recs = read_trace(trace)
        self.assertEqual(recs[0]["producer"], "heap-producer-v1")

    def test_transport_shadow_reset_and_rejected_writes(self) -> None:
        """W2: device reset clears shadow features/status/enabled; rejected feature, queue_size,
        and post-enable queue config writes are ignored on both PCI and MMIO."""
        pci_trace = self.run_scenario("shadow-pci")
        res = validate(pci_trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        pci_recs = [_norm(r) for r in read_trace(pci_trace)]
        q_recs = [r for r in pci_recs if r["type"] in ("packed", "split")]
        self.assertEqual([r["type"] for r in q_recs], ["packed", "split"])
        self.assertEqual(q_recs[0]["dirty"], [[0x9000, 4]])
        self.assertEqual(q_recs[0]["used"], [{"id": 0, "len": 4, "slots": 1}])
        self.assertEqual(q_recs[1]["dirty"], [[0x9200, 8]])
        self.assertEqual(q_recs[1]["used"], [{"id": 0, "len": 8}])

        mmio_trace = self.run_scenario("shadow-mmio")
        res = validate(mmio_trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        mmio_steps = [_norm(r) for r in read_trace(mmio_trace) if r["type"] == "split"]
        self.assertEqual(len(mmio_steps), 1)
        self.assertEqual(mmio_steps[0]["dirty"], [[0x9000, 5]])
        self.assertEqual(mmio_steps[0]["used"], [{"id": 0, "len": 5}])

    def test_wraparound_and_indirect_caps(self) -> None:
        """W4: note_write coalescing wrap guard, split avail->idx read-fail handling,
        indirect idx < 32768 cap, indirect GPA wraparound guard, and LV_REC_MAX_INDIRECT overflow."""
        trace = self.run_scenario("wrap-and-indirect")
        recs = [_norm(r) for r in read_trace(trace)]
        steps = [r for r in recs if r["type"] == "split"]
        notes = [r["text"] for r in recs if r["type"] == "note"]
        self.assertEqual(len(steps), 5)
        # Step 1: wrap-around write notes must NOT be coalesced into one wrapped range.
        self.assertEqual(steps[0]["dirty"], [[0xFFFFFFFFFFFFFFF0, 0x20], [0x10, 0x8]])
        # Step 2: avail->idx read failure keeps prior avail_idx (1) instead of clobbering to 0.
        self.assertEqual(steps[1]["avail_idx"], 1)
        # Step 3: indirect entry with idx == 32768 is never emitted.
        self.assertTrue(all(d["idx"] < 32768 for d in steps[2]["indirect"]))
        # Step 4: indirect GPA wraparound never read gpa 0.
        self.assertFalse(any("BUG:" in n for n in notes), notes)
        # Overflow & read_failed notes were emitted across steps 2..5.
        self.assertGreaterEqual(sum("read_guest failed" in n for n in notes), 2, notes)
        self.assertGreaterEqual(sum("step buffer overflow" in n for n in notes), 2, notes)
        # Check schema validity of indirect indices (step 1 has an intentional synthetic u64
        # note_write test range, so check steps 2..5 individually for schema idx < 32768).
        for st in steps:
            for d in st["indirect"]:
                self.assertLess(d["idx"], 32768)

    def test_packed_chain_loop_guard(self) -> None:
        """W4: packed scan stops at scanned + slots >= q->size even if driver sets NEXT in a cycle."""
        trace = self.run_scenario("packed-loop-guard")
        res = validate(trace)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        steps = [_norm(r) for r in read_trace(trace) if r["type"] == "packed"]
        self.assertEqual(len(steps), 1)
        self.assertEqual(len(steps[0]["descs"]), 4)

    def test_oom_and_file_error_paths(self) -> None:
        """W5: lv_rec_open reports OOM on scratch malloc failure; lv_rec_close detects ferror."""
        res = subprocess.run([str(self.bin), "oom-ferror"], capture_output=True, text=True,
                             timeout=60)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("oom_null=1 ro_close=-1", res.stdout)
        self.assertIn("out of memory", res.stderr)

    def test_compile_time_macro_guards_and_no_malloc(self) -> None:
        """W5: LV_REC_MAX_* < 1 fails with #error; LV_REC_NO_MALLOC hides lv_rec_open."""
        for macro in ("LV_REC_MAX_CHAINS", "LV_REC_MAX_SEGS", "LV_REC_MAX_STEP_DESCS",
                      "LV_REC_MAX_STEP_AVAIL", "LV_REC_MAX_NOTES", "LV_REC_MAX_INDIRECT",
                      "LV_REC_DEFAULT_SCRATCH"):
            with self.subTest(macro=macro):
                res = subprocess.run(
                    [CC, "-std=c99", f"-D{macro}=0", "-I", str(RECORDER_DIR),
                     "-x", "c", "-fsyntax-only", "-"],
                    input='#include "lv_trace_recorder.h"\n',
                    capture_output=True, text=True, timeout=60,
                )
                self.assertNotEqual(res.returncode, 0, f"{macro}=0 should fail to compile")
        # With LV_REC_NO_MALLOC, lv_rec_open must not even be declared.
        res = subprocess.run(
            [CC, "-std=c99", "-Wall", "-Werror", "-DLV_REC_NO_MALLOC", "-I", str(RECORDER_DIR),
             "-x", "c", "-fsyntax-only", "-"],
            input='#include "lv_trace_recorder.h"\nvoid *p = (void *)lv_rec_open;\n',
            capture_output=True, text=True, timeout=60,
        )
        self.assertNotEqual(res.returncode, 0, "lv_rec_open should be hidden under LV_REC_NO_MALLOC")

    def test_sanitized_scenarios(self) -> None:
        why = _have_sanitizers()
        if why is not None:
            self.skipTest(f"sanitizers unavailable: {why}")
        san = _CBuild.build("recorder_scenarios_san", SCENARIOS_SRC, (*STRICT_FLAGS, *SAN_FLAGS))
        all_names = (
            "lastq-abort", "lastq-end", "stray-note", "utf8", "packed-ffff",
            "qreset-gate", "dev-events", "limits", "packed-write-flag", "end-read-fail",
            "packed-desync", "null-api", "producer-copy", "shadow-pci", "shadow-mmio",
            "wrap-and-indirect", "packed-loop-guard", "oom-ferror", "reg-width-mask",
        )
        for name in all_names:
            with self.subTest(name):
                no_out = name in ("limits", "oom-ferror")
                cmd = [str(san), name] + ([] if no_out else
                                          ["-o", str(self.dir / f"san-{name}.jsonl")])
                env = dict(os.environ)
                if name == "oom-ferror":
                    prev = env.get("ASAN_OPTIONS", "")
                    env["ASAN_OPTIONS"] = (prev + ":" if prev else "") + "allocator_may_return_null=1"
                res = subprocess.run(cmd, capture_output=True, text=True, timeout=120, env=env)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr[-4000:])
                bad_tokens = (
                    ("runtime error", "ERROR: AddressSanitizer", "LeakSanitizer")
                    if name == "oom-ferror"
                    else ("runtime error", "AddressSanitizer", "LeakSanitizer")
                )
                for bad in bad_tokens:
                    self.assertNotIn(bad, res.stderr)

    def test_reg_width_masking(self) -> None:
        """Register values are masked to access width (e.g. MMIO SHMLenLow returning (uint64_t)-1)."""
        p = self.run_scenario("reg-width-mask")
        res = validate(p)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        recs = [r for r in read_trace(p) if r["type"] == "reg"]
        vals = [(int(r["off"], 0), r["width"], int(r["value"], 0)) for r in recs]
        self.assertIn((0x0B0, 4, 0xFFFFFFFF), vals)
        self.assertIn((0x0B4, 4, 0xFFFFFFFF), vals)
        self.assertIn((0x100, 1, 0xA5), vals)
        self.assertIn((0x102, 2, 0x1234), vals)
        if HAVE_ORACLE and LV_AUDIT.is_file():
            res = audit(p)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_header_compiles_as_cxx(self) -> None:
        cxx = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
        if cxx is None:
            self.skipTest("no C++ compiler")
        src = "#define LV_TRACE_RECORDER_IMPLEMENTATION\n#include \"lv_trace_recorder.h\"\n"
        res = subprocess.run([cxx, "-std=c++17", "-Wall", "-Wextra", "-Werror", "-I",
                              str(RECORDER_DIR), "-x", "c++", "-c", "-", "-o", os.devnull],
                             input=src, capture_output=True, text=True, timeout=120)
        self.assertEqual(res.returncode, 0, res.stderr)


class ConvertLogTest(unittest.TestCase):
    """The zero-code path: regex rules turn a text log into lv-trace-v1."""

    def convert_example(self) -> list[dict]:
        rules = convert_log.load_rules(EXAMPLE_RULES)
        with open(EXAMPLE_LOG, encoding="utf-8") as fp:
            records, conv = convert_log.convert(rules, fp)
        self.assertEqual(conv.problems, [])
        return records

    def test_example_structure(self) -> None:
        recs = self.convert_example()
        self.assertEqual(recs[0]["type"], "header")
        self.assertEqual(recs[0]["format"], "lv-trace-v1")
        self.assertEqual(recs[0]["transport"], "mmio")
        regs = [r for r in recs if r["type"] == "reg"]
        steps = [_norm(r) for r in recs if r["type"] == "split"]
        self.assertGreater(len(regs), 20)
        self.assertEqual(len(steps), 5)
        self.assertEqual(steps[0]["used"], [{"id": 0, "len": 16}, {"id": 2, "len": 14}])
        self.assertEqual(steps[0]["dirty"], [[0x10010, 16], [0x10030, 14]])
        self.assertIs(steps[0]["irq"], True)
        self.assertEqual(len(steps[2]["indirect"]), 2)
        self.assertIs(steps[3]["irq"], False)

    def test_example_unkeyed_indirect_lines_still_convert(self) -> None:
        """Logs without `table=` keep converting, to unkeyed indirect entries."""
        rules = convert_log.load_rules(EXAMPLE_RULES)
        with open(EXAMPLE_LOG, encoding="utf-8") as fp:
            lines = [re.sub(r" table=\d+", "", ln) for ln in fp]
        records, conv = convert_log.convert(rules, lines)
        self.assertEqual(conv.problems, [])
        ind = [_norm(r) for r in records if r["type"] == "split"][2]["indirect"]
        self.assertEqual([(e["idx"], "slot" in e) for e in ind], [(0, False), (1, False)])

    def test_example_cli_validates(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "conv.jsonl"
            res = subprocess.run([sys.executable, "-B", str(CONVERT), str(EXAMPLE_RULES),
                                  str(EXAMPLE_LOG), "-o", str(out), "--strict", "--stats"],
                                 capture_output=True, text=True, timeout=60)
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn("record(s)", res.stderr)
            res = validate(out)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            if HAVE_ORACLE and LV_AUDIT.is_file():
                res = audit(out)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    @needs_cc
    def test_example_matches_recorder(self) -> None:
        """The log path and the header path describe the same toy (mmio) session."""
        toy = _CBuild.build("toy_device", TOY_SRC)
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "toy.jsonl"
            subprocess.run([str(toy), "--mmio", "-o", str(out)], check=True,
                           capture_output=True, timeout=60)
            rec = [_norm(r) for r in read_trace(out)]
        conv = [_norm(r) for r in self.convert_example()]
        self.assertEqual(len(rec), len(conv))
        for a, b in zip(rec, conv):
            a = {k: v for k, v in a.items() if k not in ("producer", "needs_reset") and v != []}
            b = {k: v for k, v in b.items() if k not in ("producer", "needs_reset") and v != []}
            self.assertEqual(a, b)

    def test_rules_semantics(self) -> None:
        rules = {
            "format": "lv-convert-rules-v1",
            "header": {"transport": "mmio", "device_features": "0x100000000",
                       "ram": [[0, 4096]], "queues": [{"index": 0, "max_size": 4}]},
            "values": {"d": {"R": "r", "W": "w"}},
            "rules": [
                {"match": r"(?P<d>[RW]) (?P<off>0x[0-9a-f]+)(?: = (?P<v>0x[0-9a-f]+))?",
                 "emit": {"type": "reg", "dir": "{d}", "off": "{off}", "width": 4,
                          "value": "{v}", "text": "raw {d}/{off}"}},
                {"match": r"q(?P<q>\d) start", "key": "{q}",
                 "begin": {"type": "split", "queue": "{q}", "avail_idx": 0}},
                {"match": r"q(?P<q>\d) done", "key": "{q}", "end": True},
            ],
        }
        recs, conv = convert_log.convert(rules, ["noise", "R 0x70", "W 0x70 = 0x0",
                                                 "q0 start", "q1 start", "q0 done"])
        self.assertEqual(recs[0]["type"], "header")
        self.assertEqual(recs[1], {"type": "reg", "dir": "r", "off": "0x70", "width": 4,
                                   "text": "raw R/0x70"})  # unmatched optional group omitted
        self.assertEqual(recs[2]["value"], "0x0")
        self.assertEqual(recs[3], {"type": "split", "queue": 0, "avail_idx": 0})
        # q1 never ended: flushed at end of log and reported as a problem
        self.assertEqual(recs[4]["queue"], 1)
        self.assertTrue(any("no end rule" in p for p in conv.problems))
        self.assertEqual(conv.stats["matched"], 5)

    def test_strict_and_bad_rules_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            log = tdp / "x.log"
            log.write_text("q0 start\n", encoding="utf-8")
            good = tdp / "good.json"
            good.write_text(json.dumps({
                "format": "lv-convert-rules-v1",
                "header": {"transport": "pci", "device_features": 0, "ram": [], "queues": []},
                "rules": [{"match": r"q(?P<q>\d) start", "key": "{q}",
                           "begin": {"type": "split", "queue": "{q}"}}]}), encoding="utf-8")
            bad = tdp / "bad.json"
            bad.write_text(json.dumps({"format": "lv-convert-rules-v1",
                                       "rules": [{"match": "x", "bogus": 1}]}), encoding="utf-8")
            run = lambda *a: subprocess.run([sys.executable, "-B", str(CONVERT), *a],  # noqa: E731
                                            capture_output=True, text=True, timeout=60)
            self.assertEqual(run(str(good), str(log)).returncode, 0)
            self.assertEqual(run(str(good), str(log), "--strict").returncode, 1)
            res = run(str(bad), str(log))
            self.assertEqual(res.returncode, 2)
            self.assertIn("unknown keys", res.stderr)
            self.assertEqual(run(str(good), str(tdp / "missing.log")).returncode, 2)

    def _run(self, *args: str, stdin: bytes | None = None) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, "-B", str(CONVERT), *args], input=stdin,
                              capture_output=True, timeout=60)

    def test_no_match_or_header_only_fails_strict(self) -> None:
        """A log-format drift (no line matches, or only a header comes out) must
        not pass as an empty CONFORMANT trace under --strict."""
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            log = tdp / "v2.log"
            log.write_text("[v2] REG write off=0x14 val=0x0\n[v2] other\n", encoding="utf-8")
            static = tdp / "static.json"
            static.write_text(json.dumps({
                "format": "lv-convert-rules-v1",
                "header": {"transport": "pci", "device_features": 0, "ram": [], "queues": []},
                "rules": [{"match": r"^W (?P<off>0x[0-9a-f]+)",
                           "emit": {"type": "reg", "dir": "w", "off": "{off}"}}]}),
                encoding="utf-8")
            res = self._run(str(static), str(log), "--strict", "--stats")
            self.assertEqual(res.returncode, 1, res.stderr)
            self.assertIn(b"no log line matched any rule", res.stderr)
            self.assertIn(b"0 matched", res.stderr)
            res = self._run(str(static), str(log))
            self.assertEqual(res.returncode, 0)  # non-strict: warning only
            self.assertIn(b"no log line matched any rule", res.stderr)
            hdr_only = tdp / "hdr.json"
            hdr_only.write_text(json.dumps({
                "format": "lv-convert-rules-v1",
                "rules": [{"match": r"^\[v2\] REG", "header": {"transport": "pci"}}]}),
                encoding="utf-8")
            res = self._run(str(hdr_only), str(log), "--strict")
            self.assertEqual(res.returncode, 1, res.stderr)
            self.assertIn(b"no record besides the header", res.stderr)

    def test_dropped_lines_are_counted(self) -> None:
        rules = {
            "format": "lv-convert-rules-v1",
            "header": {"transport": "mmio", "device_features": 0, "ram": [], "queues": []},
            "rules": [
                {"match": r"^W (?P<off>0x[0-9a-f]+)",
                 "emit": {"type": "reg", "dir": "w", "off": "{offset}"}},  # typo
                {"match": r"^R (?P<off>0x[0-9a-f]+)",
                 "emit": {"type": "reg", "dir": "r", "off": "{off}"}},
                {"match": r"^q(?P<q>\d) done", "key": "{q}", "end": True},
            ],
        }
        recs, conv = convert_log.convert(rules, ["W 0x70", "R 0x70", "q0 done", "W 0x14"])
        self.assertEqual(conv.stats["dropped"], 3)
        self.assertEqual(conv.stats["matched"], 4)
        self.assertEqual([r["type"] for r in recs], ["header", "reg"])
        self.assertEqual(sum("dropped" in p for p in conv.problems), 3)
        with tempfile.TemporaryDirectory() as td:
            rp = Path(td) / "r.json"
            rp.write_text(json.dumps(rules), encoding="utf-8")
            res = self._run(str(rp), "-", "--stats", stdin=b"W 0x70\nR 0x70\n")
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn(b"2 matched, 2 record(s), 1 dropped", res.stderr)

    def test_malformed_inputs_exit_2_without_traceback(self) -> None:
        bad_docs = {
            "bad.toml": b'format = "lv-convert-rules-v1"\nrules = [ [\n',
            "nonutf.json": b'\xff\xfe{"format": 1}',
            "values_list.json": json.dumps({"format": "lv-convert-rules-v1", "values": [1],
                                            "rules": [{"match": "x", "emit": {}}]}).encode(),
            "values_group.json": json.dumps({"format": "lv-convert-rules-v1",
                                             "values": {"g": 3},
                                             "rules": [{"match": "x", "emit": {}}]}).encode(),
            "rule_values.json": json.dumps({"format": "lv-convert-rules-v1",
                                            "rules": [{"match": "x", "values": "no",
                                                       "emit": {}}]}).encode(),
            "match_int.json": json.dumps({"format": "lv-convert-rules-v1",
                                          "rules": [{"match": 5, "emit": {}}]}).encode(),
            "deep.json": b"[" * 200000,
            "bigint.json": b'{"format": "lv-convert-rules-v1", "x": ' + b"9" * 5000 + b"}",
        }
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            log = tdp / "x.log"
            log.write_text("x\n", encoding="utf-8")
            for name, body in bad_docs.items():
                with self.subTest(name):
                    p = tdp / name
                    p.write_bytes(body)
                    res = self._run(str(p), str(log))
                    self.assertEqual(res.returncode, 2, res.stderr)
                    self.assertNotIn(b"Traceback", res.stderr)
                    self.assertIn(b"convert_log: error:", res.stderr)
            for missing in (tdp / "missing.json", tdp):
                with self.subTest(str(missing)):
                    res = self._run(str(missing), str(log))
                    self.assertEqual(res.returncode, 2, res.stderr)
                    self.assertNotIn(b"Traceback", res.stderr)

    def test_non_utf8_log_input_is_replaced(self) -> None:
        """Stray bytes in a log (file or stdin) are decoded as U+FFFD, not a crash."""
        rules = {"format": "lv-convert-rules-v1",
                 "header": {"transport": "pci", "device_features": 0, "ram": [], "queues": []},
                 "rules": [{"match": r"^note (?P<t>.*)$", "emit": {"type": "note", "text": "{t}"}}]}
        with tempfile.TemporaryDirectory() as td:
            rp = Path(td) / "r.json"
            rp.write_text(json.dumps(rules), encoding="utf-8")
            lp = Path(td) / "l.log"
            lp.write_bytes(b"note caf\xe9\n")
            for args, stdin in (((str(rp), "-"), b"note caf\xe9\n"), ((str(rp), str(lp)), None)):
                with self.subTest(args[1]):
                    res = self._run(*args, "--strict", stdin=stdin)
                    self.assertEqual(res.returncode, 0, res.stderr)
                    self.assertNotIn(b"Traceback", res.stderr)
                    recs = [json.loads(s) for s in res.stdout.decode("utf-8").splitlines()]
                    self.assertEqual(recs[1]["text"], "caf\ufffd")

    def test_toml_rules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            for ext in (".toml", ".TOML"):
                with self.subTest(ext=ext):
                    rp = Path(td) / f"r{ext}"
                    rp.write_text('format = "lv-convert-rules-v1"\n'
                                  '[header]\ntransport = "pci"\ndevice_features = 0\nram = []\n'
                                  'queues = []\n'
                                  '[[rules]]\nmatch = "^W (?P<off>0x[0-9a-f]+)"\n'
                                  '[rules.emit]\ntype = "reg"\ndir = "w"\noff = "{off}"\n',
                                  encoding="utf-8")
                    res = self._run(str(rp), "-", "--strict", stdin=b"W 0x14\n")
                    self.assertEqual(res.returncode, 0, res.stderr)
                    recs = [json.loads(s) for s in res.stdout.decode("utf-8").splitlines()]
                    self.assertEqual(recs[1], {"type": "reg", "dir": "w", "off": "0x14"})

    def test_w6_w7_convert_log_hardening(self) -> None:
        """W6 & W7 regressions: append non-list, huge ints, values deepcopy, strict end/key,
        embedded unmatched optional group, allow_nan=False, note/config_change string fields,
        atomic multi-action rendering, unknown top-level keys, and deduped no-header warning."""
        hdr = {"transport": "pci", "device_features": 0, "ram": [[0, 4096]],
               "queues": [{"index": 0, "max_size": 8}]}

        # 1. append to non-list raises RuleError (dropped cleanly, no AttributeError).
        rules_nonlist = {
            "format": "lv-convert-rules-v1",
            "header": hdr,
            "rules": [
                {"match": r"^begin$", "key": "0", "begin": {"type": "split", "queue": 0}},
                {"match": r"^bad$", "key": "0", "append": {"queue": 1}},
                {"match": r"^end$", "key": "0", "end": True},
            ],
        }
        recs, conv = convert_log.convert(rules_nonlist, ["begin", "bad", "end"])
        self.assertEqual(conv.stats["dropped"], 1)
        self.assertTrue(any("non-list field 'queue'" in p for p in conv.problems), conv.problems)
        self.assertEqual(recs[1], {"type": "split", "queue": 0})

        # 2. >4300-digit decimal string stays str (no ValueError crash in _coerce).
        big_digits = "9" * 5000
        rules_big = {
            "format": "lv-convert-rules-v1",
            "header": hdr,
            "rules": [{"match": r"^v=(?P<x>\d+)$", "emit": {"type": "note", "x_val": "{x}"}}],
        }
        recs, conv = convert_log.convert(rules_big, [f"v={big_digits}"])
        self.assertEqual(conv.problems, [])
        self.assertEqual(recs[1]["x_val"], big_digits)

        # 3. Mutable values entry is deep-copied (no cross-record aliasing).
        rules_alias = {
            "format": "lv-convert-rules-v1",
            "header": hdr,
            "values": {"tag": {"a": [1, 2]}},
            "rules": [{"match": r"^t=(?P<tag>a)$", "emit": {"type": "note", "x_tags": "{tag}"}}],
        }
        recs, conv = convert_log.convert(rules_alias, ["t=a", "t=a"])
        recs[1]["x_tags"].append(99)
        self.assertEqual(recs[2]["x_tags"], [1, 2])

        # 4. Strict bool for 'end' and strict str for 'key', plus unknown top-level keys.
        for bad_doc in (
            {"format": "lv-convert-rules-v1", "rules": [{"match": "x", "end": "false"}]},
            {"format": "lv-convert-rules-v1", "rules": [{"match": "x", "key": None, "end": True}]},
            {"format": "lv-convert-rules-v1", "bogus_top": 1,
             "rules": [{"match": "x", "emit": {"type": "note"}}]},
        ):
            with self.assertRaises(convert_log.RuleError):
                convert_log.Converter(bad_doc)

        # 5. Embedded template with unmatched optional group omits field (no invalid "0x").
        rules_opt = {
            "format": "lv-convert-rules-v1",
            "header": hdr,
            "rules": [{"match": r"^R (?P<off>[0-9a-f]+)(?: = (?P<v>[0-9a-f]+))?$",
                       "emit": {"type": "reg", "dir": "r", "space": "common",
                                "off": "0x{off}", "width": 4, "value": "0x{v}"}}],
        }
        recs, conv = convert_log.convert(rules_opt, ["R 14", "R 14 = 0f"])
        self.assertEqual(conv.problems, [])
        self.assertNotIn("value", recs[1])
        self.assertEqual(recs[2]["value"], "0x0f")

        # 6. write_jsonl rejects NaN / Infinity (allow_nan=False).
        with tempfile.TemporaryDirectory() as td:
            rp = Path(td) / "nan.toml"
            rp.write_text('format = "lv-convert-rules-v1"\n'
                          '[header]\ntransport = "pci"\ndevice_features = 0\n'
                          'ram = [[0, 4096]]\nqueues = []\n'
                          '[[rules]]\nmatch = "^x$"\n'
                          '[rules.emit]\ntype = "note"\nx_bad = nan\n',
                          encoding="utf-8")
            res = self._run(str(rp), "-", stdin=b"x\n")
            self.assertEqual(res.returncode, 2, res.stderr)
            self.assertNotIn(b"Traceback", res.stderr)

        # 7. note 'text' and config_change 'data' stay strings even for numeric/boolean text.
        rules_str = {
            "format": "lv-convert-rules-v1",
            "header": hdr,
            "rules": [
                {"match": r"^note (?P<t>.*)$", "emit": {"type": "note", "text": "{t}"}},
                {"match": r"^cfg (?P<d>[0-9a-f]+)$",
                 "emit": {"type": "dev", "event": "config_change", "off": 0, "data": "{d}"}},
            ],
        }
        recs, conv = convert_log.convert(rules_str, ["note 12345", "note true", "cfg 0102"])
        self.assertEqual(conv.problems, [])
        self.assertEqual(recs[1], {"type": "note", "text": "12345"})
        self.assertEqual(recs[2], {"type": "note", "text": "true"})
        self.assertEqual(recs[3], {"type": "dev", "event": "config_change", "off": 0, "data": "0102"})

        # 8. Multi-action rule renders all templates before mutating pending state.
        rules_atomic = {
            "format": "lv-convert-rules-v1",
            "header": hdr,
            "rules": [
                {"match": r"^start$", "key": "0",
                 "begin": {"type": "split", "queue": 0, "avail_idx": 0}},
                {"match": r"^bad_multi (?P<x>\d+)$", "key": "0",
                 "append": {"used": {"id": "{x}", "len": 0}},
                 "set": {"irq": "{missing_group}"}},
                {"match": r"^done$", "key": "0", "end": True},
            ],
        }
        recs, conv = convert_log.convert(rules_atomic, ["start", "bad_multi 1", "done"])
        self.assertEqual(conv.stats["dropped"], 1)
        self.assertNotIn("used", recs[1])  # append must NOT have mutated pending record!

        # 9. 'record before any header' warning is deduplicated and includes line number.
        rules_nohdr = {
            "format": "lv-convert-rules-v1",
            "rules": [{"match": r"^n (?P<t>\w+)$", "emit": {"type": "note", "text": "{t}"}}],
        }
        _, conv = convert_log.convert(rules_nohdr, ["noise", "n a", "n b", "n c"])
        nohdr_warns = [p for p in conv.problems if "record before any header" in p]
        self.assertEqual(len(nohdr_warns), 1, nohdr_warns)
        self.assertIn("line 2:", nohdr_warns[0])

    def test_docs_and_license_hygiene(self) -> None:
        """Item 11/12: clean LeanVirtio Conformance Suite branding and uniform license headers."""
        readme = (RECORDER_DIR / "README.md").read_text(encoding="utf-8")
        self.assertNotIn("passive " + "kit", readme.lower())
        self.assertIn("LeanVirtio Conformance Suite", readme)
        self.assertIn("Offline Trace Auditor", readme)
        rules_doc = json.loads(EXAMPLE_RULES.read_text(encoding="utf-8"))
        self.assertEqual(
            rules_doc["_license"],
            "Copyright 2026 Google LLC. Licensed under the Apache License, Version 2.0.",
        )


def _rustc() -> str | None:
    found = shutil.which("rustc") or str(Path(os.path.expanduser("~")) / ".cargo" / "bin" / "rustc")
    if not (Path(found).is_file() and os.access(found, os.X_OK)):
        return None
    ver = subprocess.run([found, "--version"], capture_output=True, text=True, timeout=30)
    m = re.search(r"\b(\d+)\.(\d+)\.\d+", ver.stdout)
    if not m or (int(m.group(1)), int(m.group(2))) < (1, 82):
        return None
    return found


class RustFfiSkeletonTest(unittest.TestCase):
    def test_licensed(self) -> None:
        self.assertIn("Copyright 2026 Google LLC", RUST_SKELETON.read_text(encoding="utf-8"))

    @needs_cc
    def test_build_and_audit_rust_skeleton(self) -> None:
        ar, rustc = shutil.which("ar"), _rustc()
        if ar is None or rustc is None:
            raise unittest.SkipTest("`ar` or `rustc` >= 1.82 unavailable")
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            shim, obj, lib = tdp / "shim.c", tdp / "lv_rec.o", tdp / "liblv_rec.a"
            exe, test_exe, trace = tdp / "rust_rec_skeleton", tdp / "rust_rec_test", tdp / "trace.jsonl"
            shim.write_text('#define LV_TRACE_RECORDER_IMPLEMENTATION\n'
                            '#include "lv_trace_recorder.h"\n', encoding="utf-8")
            for cmd in (
                [CC, "-std=c99", "-O2", "-fPIC", "-I", str(RECORDER_DIR),
                 "-c", str(shim), "-o", str(obj)],
                [ar, "crs", str(lib), str(obj)],
                [rustc, "--edition", "2021", "-O", "-D", "warnings", str(RUST_SKELETON),
                 "-L", f"native={td}", "-l", "static=lv_rec", "-o", str(exe)],
                [rustc, "--edition", "2021", "--test", "-D", "warnings", str(RUST_SKELETON),
                 "-L", f"native={td}", "-l", "static=lv_rec", "-o", str(test_exe)],
            ):
                res = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
                self.assertEqual(res.returncode, 0, f"{cmd[0]}: {res.stderr}")
            test_res = subprocess.run([str(test_exe)], capture_output=True, text=True, timeout=60)
            self.assertEqual(test_res.returncode, 0, test_res.stdout + test_res.stderr)
            run_res = subprocess.run([str(exe), str(trace)], capture_output=True, text=True,
                                     timeout=60)
            self.assertEqual(run_res.returncode, 0, run_res.stderr)
            val_res = validate(trace)
            self.assertEqual(val_res.returncode, 0, val_res.stdout + val_res.stderr)
            if HAVE_ORACLE and LV_AUDIT.is_file():
                aud_res = audit(trace)
                self.assertEqual(aud_res.returncode, 0, aud_res.stdout + aud_res.stderr)
                self.assertIn("CONFORMANT", aud_res.stdout)


if __name__ == "__main__":
    unittest.main()
