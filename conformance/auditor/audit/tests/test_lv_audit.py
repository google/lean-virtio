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

"""Unit tests for `conformance/auditor/audit/lv_audit.py` (lv-trace-v1 offline auditor).

Oracle-dependent tests skip cleanly when `lean_virtio_oracle` is not built.
Run: `python3 -B -m unittest discover -s conformance/auditor/audit/tests -v`
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

AUDIT_DIR = Path(__file__).resolve().parents[1]
AUDITOR_DIR = AUDIT_DIR.parent
REPO_ROOT = Path(__file__).resolve().parents[4]
EXAMPLES = AUDIT_DIR / "examples"
LV_AUDIT = AUDIT_DIR / "lv_audit.py"

sys.path.insert(0, str(AUDIT_DIR))
import lv_audit  # noqa: E402

ORACLE = lv_audit.resolve_oracle(None)
HAVE_ORACLE = ORACLE.is_file() and os.access(ORACLE, os.X_OK)
needs_oracle = unittest.skipUnless(HAVE_ORACLE, f"oracle binary not built: {ORACLE}")

CONFORMANT = {
    "split_mmio_conformant.jsonl": ("mmio", {"queue", "transport"}),
    "packed_conformant.jsonl": ("pci", {"queue"}),
    "pci_bringup_conformant.jsonl": ("pci", {"queue", "transport"}),
}
NEGATIVE = "split_mmio_used_len_overflow.jsonl"


def run_cli(*args: str, env_extra: dict | None = None) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    if env_extra:
        env.update(env_extra)
    return subprocess.run([sys.executable, "-B", str(LV_AUDIT), *args],
                          capture_output=True, text=True, env=env, timeout=120)


def read_lines(path: Path) -> list[dict]:
    return [json.loads(s) for s in path.read_text(encoding="utf-8").splitlines()
            if s.strip() and not s.lstrip().startswith("#")]


def write_trace(tmp: Path, name: str, records: list) -> Path:
    p = tmp / name
    p.write_text("".join((r if isinstance(r, str) else json.dumps(r)) + "\n" for r in records),
                 encoding="utf-8")
    return p


class ValidateTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def test_examples_validate(self):
        for name in list(CONFORMANT) + [NEGATIVE]:
            with self.subTest(name=name):
                cp = run_cli("validate", str(EXAMPLES / name))
                self.assertEqual(cp.returncode, 0, cp.stderr)
                self.assertIn("valid lv-trace-v1", cp.stdout)

    def test_schema_file_is_valid_json_and_matches_examples(self):
        schema = json.loads((AUDIT_DIR / "lv-trace-v1.schema.json").read_text(encoding="utf-8"))
        self.assertEqual(schema["$schema"], "https://json-schema.org/draft/2020-12/schema")
        for key in ("header", "reg", "dev", "split", "packed", "note"):
            self.assertIn(key, schema["$defs"])
        try:
            import jsonschema  # type: ignore[import-not-found]
        except ImportError:
            self.skipTest("jsonschema not installed; structural check only")
        validator = jsonschema.Draft202012Validator(schema)
        for name in list(CONFORMANT) + [NEGATIVE]:
            for rec in read_lines(EXAMPLES / name):
                validator.validate(rec)

    def _header(self, **kw):
        h = {"type": "header", "format": "lv-trace-v1", "transport": "mmio",
             "device_features": "0x100000000", "ram": [[0, "0x100000"]],
             "queues": [{"index": 0, "max_size": 8}]}
        h.update(kw)
        return h

    def assert_invalid(self, records, needle):
        p = write_trace(self.tmp, "bad.jsonl", records)
        cp = run_cli("validate", str(p))
        self.assertEqual(cp.returncode, 2, cp.stdout + cp.stderr)
        self.assertIn(needle, cp.stderr)
        # `audit` must reject the same input with exit 2 before or while replaying.
        cp2 = run_cli("audit", str(p))
        self.assertEqual(cp2.returncode, 2, cp2.stdout + cp2.stderr)

    def test_malformed_inputs_exit_2(self):
        h = self._header()
        cases = [
            (["{not json"], "invalid JSON"),
            ([], "missing header"),
            ([{"type": "reg", "dir": "r", "off": 0, "width": 4}], "first record"),
            ([self._header(format="lv-trace-v0")], "format"),
            ([self._header(transport="ccw")], "transport"),
            ([self._header(ram=[])], "at least one"),
            ([self._header(queues=[{"index": 1, "max_size": 8}])], "consecutive"),
            ([self._header(bogus=1)], "unknown field"),
            ([h, {"type": "frob"}], "unknown record type"),
            ([h, {"type": "reg", "dir": "w", "off": "0x70", "width": 1, "value": 256}],
             "out of range"),
            ([h, {"type": "reg", "dir": "w", "off": "0x70", "width": 3, "value": 1}], "width"),
            ([h, {"type": "reg", "dir": "w", "off": "0x70", "width": 4}], "missing required"),
            ([h, {"type": "reg", "dir": "r", "space": "common", "off": 0, "width": 4}], "space"),
            ([h, {"type": "split", "queue": 3, "avail_idx": 0}], "not declared"),
            ([h, {"type": "split", "queue": 0}], "avail_idx"),
            ([h, {"type": "split", "queue": 0, "avail_idx": 1, "dirty": [[1]]}], "range"),
            ([h, {"type": "split", "queue": 0, "avail_idx": "-1"}], "non-negative"),
            ([h, {"type": "dev", "event": "config_change", "off": 0, "data": "abc"}], "hex"),
            ([h, h], "duplicate header"),
        ]
        for records, needle in cases:
            with self.subTest(needle=needle):
                self.assert_invalid(records, needle)

    def test_extension_and_note_records_are_accepted(self):
        h = self._header(x_vendor={"anything": True})
        p = write_trace(self.tmp, "ok.jsonl", [
            h, "# comment line", "", {"type": "note", "text": "free form"},
            {"type": "reg", "dir": "r", "off": 0, "width": 4, "seq": 3, "ts": 1.5,
             "x_tid": 7}])
        cp = run_cli("validate", str(p))
        self.assertEqual(cp.returncode, 0, cp.stderr)

    def test_parse_int(self):
        self.assertEqual(lv_audit.parse_int(16), 16)
        self.assertEqual(lv_audit.parse_int("0x10"), 16)
        self.assertEqual(lv_audit.parse_int("16"), 16)
        self.assertIsNone(lv_audit.parse_int(True))
        self.assertIsNone(lv_audit.parse_int(-1))
        self.assertIsNone(lv_audit.parse_int("0x"))
        self.assertIsNone(lv_audit.parse_int(1.5))


@needs_oracle
class AuditTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def audit_json(self, path: Path, *extra: str) -> tuple[int, dict]:
        out = self.tmp / "result.json"
        cp = run_cli("audit", str(path), "--format", "json", "--out", str(out),
                     "--oracle", str(ORACLE), *extra)
        self.assertIn(cp.returncode, (0, 1, 2), cp.stderr)
        return cp.returncode, json.loads(out.read_text(encoding="utf-8"))

    def test_conformant_examples(self):
        for name, (transport, layers) in CONFORMANT.items():
            with self.subTest(name=name):
                rc, res = self.audit_json(EXAMPLES / name)
                self.assertEqual(rc, 0, json.dumps(res["findings"], indent=1))
                self.assertEqual(res["format"], "lv-audit-v1")
                self.assertEqual(res["verdict"], "conformant")
                self.assertEqual(res["transport"], transport)
                self.assertEqual(set(res["layers"]), layers)
                self.assertEqual(res["findings"], [])
                queue_verdicts = [v for v in res["verdicts"] if v["layer"] == "queue"]
                self.assertEqual(len(queue_verdicts), res["summary"]["queue_steps"])
                self.assertTrue(all(v["outcome"] == 0 for v in queue_verdicts))
                self.assertTrue(res["exercised"]["clauses"])

    def test_text_output_and_exit_codes(self):
        cp = run_cli("audit", str(EXAMPLES / "split_mmio_conformant.jsonl"))
        self.assertEqual(cp.returncode, 0, cp.stderr)
        self.assertIn("CONFORMANT", cp.stdout)
        cp = run_cli("audit", str(EXAMPLES / NEGATIVE))
        self.assertEqual(cp.returncode, 1, cp.stderr)
        self.assertIn(f"{NEGATIVE}:36: error: [split.used.len_and_write_bounds", cp.stdout)

    def test_oracle_env_and_flag(self):
        cp = run_cli("audit", str(EXAMPLES / "packed_conformant.jsonl"),
                     env_extra={"LEAN_VIRTIO_ORACLE": str(ORACLE)})
        self.assertEqual(cp.returncode, 0, cp.stderr)
        missing = str(self.tmp / "no_such_oracle")
        cp = run_cli("audit", str(EXAMPLES / "packed_conformant.jsonl"), "--oracle", missing)
        self.assertEqual(cp.returncode, 2)
        self.assertIn("oracle binary not found", cp.stderr)
        cp = run_cli("audit", str(EXAMPLES / "packed_conformant.jsonl"),
                     env_extra={"LEAN_VIRTIO_ORACLE": missing})
        self.assertEqual(cp.returncode, 2)

    def test_negative_used_len_example(self):
        rc, res = self.audit_json(EXAMPLES / NEGATIVE)
        self.assertEqual(rc, 1)
        self.assertEqual(res["verdict"], "violations")
        self.assertEqual(len(res["findings"]), 1, res["findings"])
        f = res["findings"][0]
        self.assertEqual(f["line"], 36)
        self.assertEqual(f["severity"], "error")
        self.assertEqual(f["actor"], "device")
        self.assertEqual(f["layer"], "queue")
        self.assertEqual(f["reason"], "used_len_exceeds_writable_cap")
        self.assertEqual(f["rule_id"], "split.used.len_and_write_bounds")
        self.assertEqual((f["used_len"], f["writable_cap"]), (200, 128))
        self.assertTrue(f["section"].startswith("2.7"))
        self.assertTrue(f["oracle"]["request"].startswith("SESSION_STEP "))
        self.assertTrue(f["oracle"]["response"].startswith("VERDICT outcome=3"))

    def _mutated(self, name: str, line: int, mutate) -> Path:
        recs = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")
        mutate(recs[line - 1])
        return write_trace(self.tmp, name, recs)

    def test_dirty_outside_writable(self):
        def mut(r):
            r["dirty"] = [["0x5000", 16]]  # readable-only buffer of the chain
        p = self._mutated("dirty.jsonl", 36, mut)
        rc, res = self.audit_json(p)
        self.assertEqual(rc, 1)
        f = res["findings"][0]
        self.assertEqual(f["reason"], "dirty_outside_writable")
        self.assertEqual(f["rule_id"], "consumer.contract.dirty_outside_writable")
        self.assertEqual(f["line"], 36)

    def test_missed_interrupt(self):
        def mut(r):
            r["irq"] = False
        p = self._mutated("irq.jsonl", 32, mut)
        rc, res = self.audit_json(p)
        self.assertEqual(rc, 1)
        reasons = {(f["line"], f["reason"]) for f in res["findings"]}
        self.assertIn((32, "missed_must_irq"), reasons)
        # The interrupt status read that follows now disagrees with the model too.
        self.assertIn((33, "read_value_mismatch"), reasons)
        f = next(f for f in res["findings"] if f["reason"] == "missed_must_irq")
        # Split ring without VIRTIO_F_EVENT_IDX: §2.7.7.2, never the used.len clause.
        self.assertIs(f["event_idx"], False)
        self.assertEqual(f["rule_id"], "split.notify.dev_used_no_event_idx")
        self.assertEqual(f["requirement"], "split.notify.dev_used_no_event_idx")
        self.assertEqual((f["primary_clause"], f["section"]), (19, "2.7.7.2"))
        self.assertIn(63, f["clauses"])

    def test_transport_read_mismatch(self):
        def mut(r):
            r["value"] = 16
        p = self._mutated("qmax.jsonl", 19, mut)
        rc, res = self.audit_json(p)
        self.assertEqual(rc, 1)
        self.assertEqual(len(res["findings"]), 1)
        f = res["findings"][0]
        self.assertEqual((f["layer"], f["reason"], f["line"]), ("transport", "read_value_mismatch", 19))
        self.assertEqual((f["expected"], f["observed"]), (8, 16))
        self.assertEqual(f["register"], "QueueNumMax")
        self.assertEqual(f["tag"], "R:8")

    def test_driver_rejected_access_is_warning(self):
        recs = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")
        # Notify before DRIVER_OK: insert right after the FEATURES_OK status write.
        recs.insert(16, {"type": "reg", "dir": "w", "space": "mmio", "off": "0x050",
                         "width": 4, "value": 0})
        p = write_trace(self.tmp, "early_notify.jsonl", recs)
        rc, res = self.audit_json(p)
        self.assertEqual(rc, 1)
        f = res["findings"][0]
        self.assertEqual((f["severity"], f["actor"], f["line"]), ("warning", "driver", 17))
        self.assertEqual(f["tag"], "E:NOTIFY_BEFORE_DRIVER_OK")
        self.assertEqual(f["requirement"], "lifecycle.notify.no_before_driver_ok")

    def test_layout_mismatch_is_malformed(self):
        recs = read_lines(EXAMPLES / "packed_conformant.jsonl")
        recs[2]["type"] = "split"
        recs[2] = {"type": "split", "queue": 0, "avail_idx": 1}
        p = write_trace(self.tmp, "mismatch.jsonl", recs)
        rc, res = self.audit_json(p)
        self.assertEqual(rc, 2)
        self.assertEqual(res["verdict"], "error")

    def test_queue_only_trace_needs_config(self):
        recs = read_lines(EXAMPLES / "packed_conformant.jsonl")
        del recs[0]["driver_features"]
        p = write_trace(self.tmp, "noconf.jsonl", recs)
        rc, res = self.audit_json(p)
        self.assertEqual(rc, 2)
        self.assertIn("derive the queue configuration", res["error"])

    def test_init_rejection_reported(self):
        recs = read_lines(EXAMPLES / "packed_conformant.jsonl")
        recs[0]["queues"][0]["desc"] = "0x1008"  # not 16-byte aligned
        p = write_trace(self.tmp, "unaligned.jsonl", recs)
        rc, res = self.audit_json(p)
        self.assertEqual(rc, 1)
        self.assertEqual(len(res["findings"]), 1)
        f = res["findings"][0]
        self.assertEqual((f["reason"], f["rule_id"]),
                         ("unaligned_ring_layout", "packed.layout.alignment_and_size"))

    def test_device_findings_never_cite_driver_requirements(self):
        """Device-actor findings must cite device/invariant requirements (or none)."""
        mmio = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")
        pci = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        probes = []

        def probe(name, base, line, key, value):
            recs = json.loads(json.dumps(base))
            recs[line - 1][key] = value
            probes.append((name, write_trace(self.tmp, name, recs)))

        probe("num_queues.jsonl", pci, 6, "value", 3)          # PCI num_queues
        probe("pci_status.jsonl", pci, 16, "value", 15)        # PCI device_status
        probe("pci_fok.jsonl", pci, 16, "value", 3)            # FEATURES_OK dropped
        probe("pci_nr.jsonl", pci, 46, "value", 79)            # DEVICE_NEEDS_RESET shown
        probe("pci_feat.jsonl", pci, 8, "value", 0)            # PCI device_feature
        probe("pci_isr.jsonl", pci, 49, "value", 1)            # PCI ISR (MSI-X: 0)
        probe("mmio_status.jsonl", mmio, 17, "value", 15)      # MMIO Status
        probe("mmio_reset.jsonl", mmio, 40, "value", 15)       # MMIO Status after reset
        probe("mmio_feat.jsonl", mmio, 11, "value", 0)         # MMIO DeviceFeatures
        probe("mmio_magic.jsonl", mmio, 2, "value", 0)         # MMIO MagicValue
        probe("used_id.jsonl", mmio, 32, "used", [{"id": 5, "len": 16}])   # id never popped
        probe("used_oob.jsonl", mmio, 32, "used", [{"id": 9, "len": 16}])  # id >= size
        probe("used_len.jsonl", mmio, 32, "used", [{"id": 0, "len": 65}])
        probe("dirty.jsonl", mmio, 32, "dirty", [["0x9000", 4]])
        probe("irq.jsonl", mmio, 32, "irq", False)
        for name, path in probes:
            with self.subTest(probe=name):
                rc, res = self.audit_json(path)
                self.assertEqual(rc, 1, name)
                dev = [f for f in res["findings"] if f["actor"] == "device"]
                self.assertTrue(dev, name)
                for f in dev:
                    actor = lv_audit.ledger_actor(f.get("requirement"))
                    self.assertNotEqual(actor, "driver", (name, f["rule_id"], f["requirement"]))
                    if f["layer"] == "queue" and f.get("primary_clause") is not None:
                        rule_actor = lv_audit.ledger_actor(f["rule_id"])
                        self.assertNotEqual(rule_actor, "driver", (name, f["rule_id"]))
        # The ledger actor lookup itself works (guards against a vacuous pass).
        self.assertEqual(lv_audit.ledger_actor("pci.common.readonly_fields"), "driver")
        self.assertEqual(lv_audit.ledger_actor("split.used.len_and_write_bounds"), "device")

    def test_sarif_structure(self):
        out = self.tmp / "r.sarif"
        cp = run_cli("audit", str(EXAMPLES / NEGATIVE), "--format", "sarif", "--out", str(out))
        self.assertEqual(cp.returncode, 1, cp.stderr)
        sarif = json.loads(out.read_text(encoding="utf-8"))
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertIn("sarif-2.1.0", sarif["$schema"])
        self.assertEqual(len(sarif["runs"]), 1)
        run = sarif["runs"][0]
        drv = run["tool"]["driver"]
        self.assertEqual(drv["name"], "lv-audit")
        rule_ids = [r["id"] for r in drv["rules"]]
        self.assertEqual(len(rule_ids), len(set(rule_ids)))
        self.assertEqual(len(run["results"]), 1)
        res = run["results"][0]
        self.assertEqual(res["ruleId"], "split.used.len_and_write_bounds")
        self.assertEqual(drv["rules"][res["ruleIndex"]]["id"], res["ruleId"])
        self.assertIn(res["level"], ("error", "warning", "note", "none"))
        self.assertTrue(res["message"]["text"])
        loc = res["locations"][0]["physicalLocation"]
        self.assertTrue(loc["artifactLocation"]["uri"].endswith(NEGATIVE))
        self.assertEqual(loc["region"]["startLine"], 36)
        self.assertTrue(run["invocations"][0]["executionSuccessful"])
        # A conformant trace yields a valid SARIF log with zero results.
        cp = run_cli("audit", str(EXAMPLES / "packed_conformant.jsonl"), "--format", "sarif")
        self.assertEqual(cp.returncode, 0)
        self.assertEqual(json.loads(cp.stdout)["runs"][0]["results"], [])

    def test_sarif_on_malformed_input(self):
        p = write_trace(self.tmp, "bad.jsonl", ["{oops"])
        cp = run_cli("audit", str(p), "--format", "sarif")
        self.assertEqual(cp.returncode, 2)
        run = json.loads(cp.stdout)["runs"][0]
        self.assertFalse(run["invocations"][0]["executionSuccessful"])

    def test_explain_degrades_gracefully(self):
        rc, res = self.audit_json(EXAMPLES / NEGATIVE, "--explain")
        self.assertEqual(rc, 1)
        f = res["findings"][0]
        if lv_audit.load_explainer() is None:
            self.assertNotIn("explanation", f)
        else:
            self.assertIsInstance(f.get("explanation"), dict)

    def test_single_oracle_process_and_deterministic(self):
        _, a = self.audit_json(EXAMPLES / "pci_bringup_conformant.jsonl")
        _, b = self.audit_json(EXAMPLES / "pci_bringup_conformant.jsonl")
        self.assertEqual(a, b)
        # One request per queue step plus session/catalog/transport bookkeeping, far
        # fewer than one process per record.
        self.assertLess(a["summary"]["oracle_requests"], a["summary"]["records"])


# ---------------------------------------------------------------------------
# Used-buffer notification citations (§2.7.7.2 / §2.8.10, never §2.7.8.2)
# ---------------------------------------------------------------------------

def _load_explain_modules():
    """Import `lv_explain` and `scorecard` from conformance/auditor/explain (None if absent)."""
    explain_dir = AUDITOR_DIR / "explain"
    if not (explain_dir / "scorecard.py").is_file():
        return None, None
    if str(explain_dir) not in sys.path:
        sys.path.insert(0, str(explain_dir))
    import lv_explain  # type: ignore[import-not-found]  # noqa: E402
    import scorecard  # type: ignore[import-not-found]  # noqa: E402
    return lv_explain, scorecard


# (case, example, 1-based line, field mutations, ring, event_idx, reason, clause, requirement)
IRQ_CASES = [
    ("split_no_event_idx_missed", "split_mmio_conformant.jsonl", 32, {"irq": False},
     "split", False, "missed_must_irq", 19, "split.notify.dev_used_no_event_idx"),
    ("split_event_idx_missed", "pci_bringup_conformant.jsonl", 48, {"irq": False},
     "split", True, "missed_must_irq", 20, "split.notify.dev_used_event_idx"),
    ("split_event_idx_spurious", "pci_bringup_conformant.jsonl", 51,
     {"irq": True, "used": [], "dirty": [], "descs": [], "avail_ring": [], "avail_idx": 1},
     "split", True, "spurious_must_not_irq", 20, "split.notify.dev_used_event_idx"),
    ("packed_missed", "packed_conformant.jsonl", 3, {"irq": False},
     "packed", False, "missed_must_irq", 35, "packed.notify.event_suppression_protocol"),
    ("packed_spurious", "packed_conformant.jsonl", 6, {"irq": True},
     "packed", False, "spurious_must_not_irq", 35, "packed.notify.event_suppression_protocol"),
]


@needs_oracle
class NotificationCitationTests(unittest.TestCase):
    """IRQ verdicts cite the ring's notification requirement, not clause 63's §2.7.8.2."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def _audit(self, case, example, line, mut, *extra):
        recs = read_lines(EXAMPLES / example)
        recs[line - 1].update(mut)
        p = write_trace(self.tmp, f"{case}.jsonl", recs)
        out = self.tmp / f"{case}.json"
        cp = run_cli("audit", str(p), "--format", "json", "--out", str(out),
                     "--oracle", str(ORACLE), *extra)
        self.assertEqual(cp.returncode, 1, cp.stderr)
        return p, json.loads(out.read_text(encoding="utf-8"))

    def test_irq_findings_cite_notification_requirement(self):
        lv_explain, scorecard = _load_explain_modules()
        for case, example, line, mut, ring, ev, reason, clause, rid in IRQ_CASES:
            with self.subTest(case=case):
                p, res = self._audit(case, example, line, mut, "--explain")
                irq = [f for f in res["findings"] if f["reason"] in lv_audit.NOTIFY_IRQ_REASONS]
                self.assertEqual(len(irq), 1, res["findings"])
                f = irq[0]
                self.assertEqual((f["line"], f["reason"], f["ring"]), (line, reason, ring))
                self.assertEqual((f["severity"], f["actor"]), ("error", "device"))
                self.assertIs(f["event_idx"], ev)
                # The oracle verdict still carries the consumer-contract clause 63 (slot 3).
                self.assertEqual(f["clauses"][-1], 63)
                cp = run_cli("audit", str(p), "--explain", "--oracle", str(ORACLE))
                self.assertEqual(cp.returncode, 1, cp.stderr)
                block = cp.stdout.split(f"{p}:{line}: error:", 1)[1].split(f"{p}:", 1)[0]
                if reason == "spurious_must_not_irq":
                    contract = lv_audit.SPURIOUS_NO_COMPLETION_RULE
                    self.assertIsNone(f["primary_clause"])
                    self.assertEqual(f["rule_id"], contract)
                    self.assertIsNone(f["requirement"])
                    self.assertIsNone(f["section"])
                    self.assertIn("no new descriptor completions", f["message"])
                    self.assertIn("oracle no-progress contract", f["message"])
                    self.assertNotIn("suppression state forbade", f["message"])
                    self.assertNotIn("sentence_focus", f)
                    self.assertIn(f"[{contract}]", block)
                    for sec in ("2.7.7.2", "2.7.8.2", "2.8.10"):
                        self.assertNotIn(sec, block)
                    self.assertEqual([ln for ln in block.splitlines()
                                      if ln.strip().startswith("OASIS")], [], block)
                    if lv_explain is None:
                        continue
                    exp = f["explanation"]
                    prim = exp["primary"]
                    self.assertEqual((prim["kind"], prim["id"], prim["requirement"], prim["mapping"]),
                                     ("contract", contract, None, "unmapped"))
                    self.assertEqual(prim["sentences"], [])
                    self.assertEqual(prim["oasis_section"], "")
                    self.assertEqual(exp["violated_clauses"], [63])
                    rel = {c["id"]: c for c in exp["related"]}
                    self.assertEqual(rel[63]["role"], "violated")
                    sc = scorecard.build_scorecard([(case, res)])
                    self.assertEqual(sc["summary"]["verdict"]["result"], "fail")
                    self.assertEqual(sc["summary"]["requirements"]["violated"], 0)
                    self.assertEqual([s for s in sc["sentences"] if s["status"] == "violated"], [])
                    self.assertEqual(sc["violations"][0]["rule"], contract)
                    self.assertEqual(sc["violations"][0]["quote"], "")
                    clauses = {c["id"]: c for c in sc["queue_clauses"]}
                    self.assertEqual(clauses[63]["status"], "violated")
                    self.assertNotEqual(clauses[clause]["status"], "violated")
                    continue
                self.assertEqual(f["primary_clause"], clause)
                self.assertEqual(f["rule_id"], rid)
                self.assertEqual(f["requirement"], rid)
                want_sec = "2.8.10" if ring == "packed" else "2.7.7.2"
                self.assertEqual(f["section"], want_sec)
                if lv_explain is None:
                    continue
                exp = f["explanation"]
                prim = exp["primary"]
                self.assertEqual((prim["id"], prim["requirement"], prim["mapping"]),
                                 (clause, rid, "exact"))
                if lv_explain.load_catalog().sentences:
                    self.assertEqual(prim["oasis_section"], "\u00a7" + want_sec)
                self.assertEqual(prim["viewer_anchor"], lv_explain.req_anchor(rid))
                self.assertIn(clause, exp["violated_clauses"])
                self.assertIn(63, exp["violated_clauses"])
                rel = {c["id"]: c for c in exp["related"]}
                self.assertEqual(rel[63]["role"], "violated")
                for s in prim["sentences"]:
                    self.assertNotEqual(s["section"], "\u00a72.7.8.2", s)
                if lv_explain.load_catalog().sentences:
                    self.assertTrue(prim["sentences"])
                    if ring == "split":
                        self.assertTrue(any("send a notification" in s["text"]
                                            for s in prim["sentences"]))
                # Text report: notification section, never §2.7.8.2.
                self.assertIn(f"[{rid} \u00a7{want_sec}]", block)
                self.assertNotIn("2.7.8.2", block)
                self.assertIn(lv_explain.req_anchor(rid), block)
                # Scorecard: the notification requirement is violated, not conformant.
                sc = scorecard.build_scorecard([(case, res)])
                req = {r["id"]: r for r in sc["requirements"]}
                self.assertEqual(req[rid]["status"], "violated", req[rid])
                self.assertGreaterEqual(sc["summary"]["requirements"]["violated"], 1)
                clauses = {c["id"]: c for c in sc["queue_clauses"]}
                self.assertEqual(clauses[clause]["status"], "violated")
                self.assertEqual(clauses[63]["status"], "violated")


# ---------------------------------------------------------------------------
# Device feature offers that OASIS VIRTIO 1.4 does not define (§2.2.2, §6)
# ---------------------------------------------------------------------------

BIT42 = 1 << 42
BIT31 = 1 << 31


@needs_oracle
class DeviceOfferTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def _audit(self, name, recs, *extra):
        p = write_trace(self.tmp, name, recs)
        out = self.tmp / (name + ".json")
        cp = run_cli("audit", str(p), "--format", "json", "--out", str(out),
                     "--oracle", str(ORACLE), *extra)
        self.assertIn(cp.returncode, (0, 1), cp.stderr)
        return cp.returncode, json.loads(out.read_text(encoding="utf-8"))

    def _pci_offer(self, extra_bits, accept=0):
        """pci_bringup with `extra_bits` offered (and shown in device_feature reads) and
        `accept` additionally accepted by the driver."""
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs[0]["device_features"] = hex(0x120000000 | extra_bits)
        recs[7]["value"] = hex(0x20000000 | (extra_bits & 0xFFFFFFFF))  # device_feature w0
        recs[9]["value"] = hex(1 | (extra_bits >> 32))                  # device_feature w1
        recs[11]["value"] = hex(0x20000000 | (accept & 0xFFFFFFFF))     # driver_feature w0
        recs[13]["value"] = hex(1 | (accept >> 32))                     # driver_feature w1
        return recs

    def _pci_bit42(self, driver_word1=1):
        return self._pci_offer(BIT42, accept=(driver_word1 & ~1) << 32)

    def assert_no_cascade(self, res):
        reasons = [f["reason"] for f in res["findings"]]
        for bogus in ("transport_rejected_qcfg_disallowed", "overlapping_ring_areas",
                      "features_ok_rejected", "read_value_mismatch"):
            self.assertNotIn(bogus, reasons, res["findings"])
        self.assertFalse([f for f in res["findings"] if f["actor"] == "driver"], res["findings"])

    def assert_offer_error(self, res, bits, transport):
        dev = [f for f in res["findings"] if f["reason"] == "device_offered_invalid_features"]
        self.assertEqual(len(dev), 1, res["findings"])
        f = dev[0]
        self.assertEqual((f["line"], f["layer"], f["severity"], f["actor"]),
                         (1, "transport", "error", "device"))
        self.assertEqual(f["rule_id"], "lifecycle.features.device_offered_and_features_ok")
        self.assertEqual(f["requirement"], "lifecycle.features.device_offered_and_features_ok")
        self.assertEqual(f["invalid_bits"], bits)
        self.assertEqual(lv_audit.ledger_actor(f["requirement"]), "device")
        self.assertIn(transport.upper(), f["message"])
        return f

    def test_allowed_mask_mirrors_spec(self):
        pci = lv_audit.allowed_features_mask("pci")
        mmio = lv_audit.allowed_features_mask("mmio")
        for b in (0, 23, 28, 29, 32, 33, 34, 35, 36, 38, 40, 43, 50, 127):
            self.assertTrue(pci >> b & 1 and mmio >> b & 1, b)
        for b in (24, 27, 30, 31, 42, 44, 49, 128):
            self.assertFalse(pci >> b & 1 or mmio >> b & 1, b)
        for b in (37, 39, 41):
            self.assertTrue(pci >> b & 1, b)
            self.assertFalse(mmio >> b & 1, b)

    def test_pci_invalid_offer_is_device_error_without_cascade(self):
        recs = self._pci_offer(BIT31)
        recs[47]["used"] = [{"id": 0, "len": 64}]               # conformant step (line 48)
        recs[50]["used"] = [{"id": 1, "len": 300}]              # buggy step (line 51): cap 256
        rc, res = self._audit("pci_bit31.jsonl", recs)
        self.assertEqual(rc, 1)
        f = self.assert_offer_error(res, [31], "pci")
        self.assertEqual(f["model_device_features"], "0x120000000")
        self.assertNotIn("ambiguity_ids", f)
        self.assert_no_cascade(res)
        queue = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertEqual([v["line"] for v in queue], [48, 51])
        self.assertEqual(queue[0]["outcome"], 0)
        self.assertEqual((queue[1]["reason"], queue[1]["severity"]),
                         ("used_len_exceeds_writable_cap", "error"))
        self.assertEqual(len(res["findings"]), 2, res["findings"])
        # Transport registers after FEATURES_OK are still replayed cleanly.
        self.assertIn("pci.common.queue_size_and_enable", res["exercised"]["requirements"])
        self.assertIn("pci.common.feature_selectors", res["exercised"]["requirements"])

    def test_mmio_pci_only_bit_offer_and_missed_irq(self):
        recs = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")
        recs[0]["device_features"] = hex(0x100000000 | 1 << 39)   # NOTIF_CONFIG_DATA: PCI-only
        recs[10]["value"] = hex(1 | 1 << 7)                        # DeviceFeatures word 1
        recs[35]["irq"] = False                                    # line 36: missed IRQ
        recs[36]["value"] = 0                                      # InterruptStatus read
        recs[37]["value"] = 0                                      # no ACK of a missing IRQ
        rc, res = self._audit("mmio_bit39.jsonl", recs)
        self.assertEqual(rc, 1)
        self.assert_offer_error(res, [39], "mmio")
        reasons = [f["reason"] for f in res["findings"]]
        self.assertNotIn("transport_rejected_qcfg_disallowed", reasons)
        self.assertNotIn("overlapping_ring_areas", reasons)
        self.assertNotIn("features_ok_rejected", reasons)
        irq = [f for f in res["findings"] if f["reason"] == "missed_must_irq"]
        self.assertEqual([(f["line"], f["rule_id"]) for f in irq],
                         [(36, "split.notify.dev_used_no_event_idx")])
        self.assertEqual(sum(1 for v in res["verdicts"] if v["layer"] == "queue"), 2)

    def test_driver_accepting_invalid_bit_is_still_a_driver_warning(self):
        rc, res = self._audit("pci_bit31_drv.jsonl", self._pci_offer(BIT31, accept=BIT31))
        self.assertEqual(rc, 1)
        self.assert_offer_error(res, [31], "pci")
        fok = [f for f in res["findings"] if f["reason"] == "features_ok_rejected"]
        self.assertEqual(len(fok), 1, res["findings"])
        self.assertEqual((fok[0]["actor"], fok[0]["line"]), ("driver", 15))
        # The device did offer bit 31 (as an invalid bit): never "did not offer".
        self.assertEqual(fok[0]["invalid_offered_bits"], [31])
        self.assertIn("offered although", fok[0]["message"])
        self.assertNotIn("did not offer", fok[0]["message"])

    def test_driver_accepting_unoffered_and_invalid_bits_names_both(self):
        rc, res = self._audit("pci_bit31_0.jsonl", self._pci_offer(BIT31, accept=BIT31 | 1))
        self.assertEqual(rc, 1)
        fok = [f for f in res["findings"] if f["reason"] == "features_ok_rejected"]
        self.assertEqual(len(fok), 1, res["findings"])
        self.assertIn("bit(s) 0 that the device did not offer", fok[0]["message"])
        self.assertIn("bit(s) 31 that the device offered although", fok[0]["message"])

    # -- AMB-21: bits 41 / 42 (§2.2 vs §6) ---------------------------------
    def assert_amb21_note(self, res, bits, severity="note"):
        amb = [f for f in res["findings"] if f["reason"] == "device_offered_ambiguous_features"]
        self.assertEqual(len(amb), 1, res["findings"])
        f = amb[0]
        self.assertEqual((f["line"], f["severity"], f["actor"]), (1, severity, "device"))
        self.assertEqual(f["ambiguity_ids"], ["AMB-21"])
        self.assertEqual(f["invalid_bits"], bits)
        self.assertIn("§2.2", f["message"])
        self.assertNotIn("does not define", f["message"])
        return f

    def test_amb21_bit42_offer_is_a_note_by_default(self):
        recs = self._pci_offer(BIT42)
        recs[50]["used"] = [{"id": 1, "len": 32}]
        rc, res = self._audit("pci_amb42.jsonl", recs)
        self.assertEqual(rc, 0, res["findings"])
        self.assertEqual(res["verdict"], "conformant")
        f = self.assert_amb21_note(res, [42])
        self.assertEqual(f["model_device_features"], "0x120000000")
        self.assert_no_cascade(res)
        self.assertEqual(len(res["findings"]), 1, res["findings"])

    def test_amb21_strict_flag_makes_it_an_error(self):
        rc, res = self._audit("pci_amb42_strict.jsonl", self._pci_offer(BIT42), "--strict-amb21")
        self.assertEqual(rc, 1)
        self.assert_amb21_note(res, [42], severity="error")

    def test_amb21_bit41_on_mmio_is_a_note(self):
        recs = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")
        recs[0]["device_features"] = hex(0x100000000 | 1 << 41)
        recs[10]["value"] = hex(1 | 1 << 9)
        rc, res = self._audit("mmio_amb41.jsonl", recs)
        self.assertEqual(rc, 0, res["findings"])
        self.assert_amb21_note(res, [41])
        self.assertEqual(sum(1 for v in res["verdicts"] if v["layer"] == "queue"), 2)

    def test_amb21_driver_accepting_offered_bit42_is_a_note(self):
        rc, res = self._audit("pci_amb42_drv.jsonl", self._pci_offer(BIT42, accept=BIT42))
        self.assertEqual(rc, 0, res["findings"])
        self.assert_amb21_note(res, [42])
        fok = [f for f in res["findings"] if f["reason"] == "features_ok_rejected_ambiguous"]
        self.assertEqual(len(fok), 1, res["findings"])
        self.assertEqual((fok[0]["severity"], fok[0]["actor"], fok[0]["ambiguity_ids"]),
                         ("note", "driver", ["AMB-21"]))
        self.assertFalse([f for f in res["findings"] if f["severity"] != "note"], res["findings"])

    def test_amb21_and_undefined_bit_together(self):
        rc, res = self._audit("pci_31_42.jsonl", self._pci_offer(BIT31 | BIT42))
        self.assertEqual(rc, 1)
        self.assert_offer_error(res, [31], "pci")
        self.assert_amb21_note(res, [42])

    def test_amb21_mask(self):
        self.assertEqual(lv_audit.amb21_mask("pci"), BIT42)
        self.assertEqual(lv_audit.amb21_mask("mmio"), BIT42 | 1 << 41)

    def test_offer_without_version_1(self):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs[0]["device_features"] = "0x20000000"
        recs[9]["value"] = 0
        rc, res = self._audit("pci_no_v1.jsonl", recs)
        self.assertEqual(rc, 1)
        dev = [f for f in res["findings"] if f["reason"] == "device_offer_missing_version_1"]
        self.assertEqual(len(dev), 1, res["findings"])
        self.assertEqual((dev[0]["actor"], dev[0]["requirement"]),
                         ("device", "lifecycle.features.version_1_required"))
        fok = [f for f in res["findings"] if f["reason"].startswith("features_ok_rejected")]
        self.assertEqual([(f["reason"], f["actor"], f["severity"]) for f in fok],
                         [("features_ok_rejected_invalid_offer", "device", "note")])

    def test_valid_offer_has_no_offer_finding(self):
        for name in ("pci_bringup_conformant.jsonl", "split_mmio_conformant.jsonl"):
            with self.subTest(name=name):
                rc, res = self._audit(name, read_lines(EXAMPLES / name))
                self.assertEqual(rc, 0, res["findings"])


def _gen(value):
    return lv_audit.TStep("", 0, "reg", "config_generation", observed=value)


def _read(off, value):
    return lv_audit.TStep("", 0, "reg", "device_config", observed=value, width=4, cfg_off=off)


def _update(off, data):
    return lv_audit.TStep("UC", 0, "dev", cfg_off=off, cfg_data=bytes.fromhex(data))


class GenerationTrackerTests(unittest.TestCase):
    def check(self, steps, *, transport="pci", stale=None, exercised=False):
        tracker = lv_audit.GenerationTracker(transport)
        findings = []
        for line, step in enumerate(steps, 1):
            step.line = line
            tag = "OK" if step.origin == "dev" or step.written is not None else "R:0"
            result = tracker.step(step, tag, status=0, is_reset=False)
            if result is not None:
                findings.append(result)
        self.assertEqual(findings, [] if stale is None else [stale])
        self.assertEqual(tracker.exercised, exercised)

    def test_changed_data(self):
        start = [_gen(5), _read(0, 0), _update(0, "01")]
        for kind in ("pci", "mmio"):
            with self.subTest(transport=kind):
                for mid in (5, 7):  # increment on read or on update
                    self.check(start + [_gen(mid), _read(0, 1), _gen(7)], transport=kind, exercised=True)
                self.check(start + [_read(0, None), _gen(5)], transport=kind, stale=(5, 4))
                self.check(start + [_gen(6), _update(0, "01"), _read(0, 1), _gen(6)],
                           transport=kind, exercised=True)
                self.check(start + [_gen(6), _read(0, 1), _update(0, "02"), _read(0, 2), _gen(6)],
                           transport=kind, stale=(6, 7))

    def test_changes_before_first_read(self):
        # Updates before the driver's first config read need not advance the
        # generation (PCI §4.1.4.3.1).
        for kind in ("pci", "mmio"):
            with self.subTest(transport=kind):
                self.check([_gen(5), _update(0, "01"), _update(0, "02"), _read(0, 2), _gen(5)],
                           transport=kind)
                # A change after that first read is still owed a new generation.
                self.check([_gen(5), _read(0, 0), _update(0, "01"), _read(0, 1), _gen(5)],
                           transport=kind, stale=(5, 4))

    def test_generation_read_without_value(self):
        # A generation read with no observed value ends the snapshot and drops
        # the pending obligation; it must not fire on a later generation read.
        for kind in ("pci", "mmio"):
            with self.subTest(transport=kind):
                self.check([_gen(5), _read(0, 0), _update(0, "01"), _read(0, 1),
                            _gen(None), _update(0, "02"), _read(0, 2), _gen(5)],
                           transport=kind)

    def test_byte_evidence(self):
        start = [_gen(5), _read(0, 0)]
        self.check(start + [_update(2, "01"), _read(0, 1 << 16), _gen(5)], stale=(5, 4))
        self.check(start + [_update(0, "01"), _update(0, "00"), _read(0, 0), _gen(5)])
        self.check([_gen(5), _update(0, "01"), _read(0, 1), _gen(5)])  # unknown old value
        write = lv_audit.TStep("", 0, "reg", "device_config", written=2, width=4, cfg_off=0)
        self.check(start + [_update(0, "01"), write, _read(0, 2), _gen(5)])

    def test_snapshots(self):
        # A disjoint read ends the PCI window. MMIO can still mix old and new words.
        start = [_gen(5), _read(0, 0)]
        pair = start + [_read(4, 0), _update(4, "01"), _read(0, 0), _read(4, 1), _gen(5)]
        self.check(pair)
        self.check(pair, transport="mmio", stale=(5, 6))
        for mid in (5, 6):  # a new snapshot can reuse the previous generation
            torn = start + [_read(4, 1), _update(4, "00"), _gen(mid), _read(0, 0),
                            _update(0, "0100000001000000"), _read(4, 1), _gen(mid)]
            self.check(torn, transport="mmio", stale=(mid, 8))

    def test_only_final_staged_byte_is_published(self):
        tracker = lv_audit.GenerationTracker("pci")
        tracker.step(_gen(5), "R:0", 0, False)
        tracker.step(_read(0, 0), "R:0", 0, False)
        for value in ("01", "00"):
            tracker.step(_update(0, value), "OK", lv_audit.STATUS_SUSPENDED, False)
        tracker.step(lv_audit.TStep("CR:1", 0, "dev"), "OK", lv_audit.STATUS_SUSPENDED, False)
        tracker.step(_update(0, "01"), "E:CFG_OOB", 0, False)
        tracker.step(_read(0, None), "R:0", 0, False)
        self.assertIsNone(tracker.step(_gen(5), "R:0", 0, False))
        self.assertFalse(tracker.exercised)


# ---------------------------------------------------------------------------
# Register readback citations
# ---------------------------------------------------------------------------

class ReadValueRequirementTests(unittest.TestCase):
    def test_ring_address_and_selector_reads_cite_no_unrelated_requirement(self):
        for reg in ("queue_desc_lo", "queue_desc_hi", "queue_driver_lo", "queue_driver_hi",
                    "queue_device_lo", "queue_device_hi", "queue_select",
                    "device_feature_select", "driver_feature_select"):
            self.assertIsNone(lv_audit.read_value_requirement("pci", reg, 0x1000, 0), reg)
        for reg in ("DeviceID", "DeviceFeatures", "QueueNumMax", "QueueReady"):
            self.assertIsNone(lv_audit.read_value_requirement("mmio", reg, 1, 0), reg)
        self.assertEqual(lv_audit.read_value_requirement("pci", "queue_enable", 0, 1),
                         "pci.common.device_reset_and_sync")
        self.assertIsNone(lv_audit.read_value_requirement("pci", "queue_enable", 1, 0))
        self.assertEqual(lv_audit.read_value_requirement("pci", "device_feature", 1, 0),
                         "pci.common.feature_selectors")

    def test_every_cited_read_requirement_exists_and_binds_the_device_side(self):
        for transport, table in lv_audit.READ_VALUE_REQ.items():
            for reg, rid in table.items():
                if rid is None:
                    continue
                with self.subTest(transport=transport, reg=reg):
                    self.assertIn(lv_audit.ledger_actor(rid), ("device", "invariant"))

    @needs_oracle
    def test_queue_desc_lo_readback_mismatch_does_not_cite_queue_size(self):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        # Read back queue_desc_lo right after it was written (line 24: 0x1000).
        recs.insert(24, {"type": "reg", "dir": "r", "space": "common", "off": "0x20",
                         "width": 4, "value": 0})
        with tempfile.TemporaryDirectory() as td:
            p = write_trace(Path(td), "desc_lo.jsonl", recs)
            out = Path(td) / "r.json"
            cp = run_cli("audit", str(p), "--format", "json", "--out", str(out),
                         "--oracle", str(ORACLE), "--explain")
            self.assertEqual(cp.returncode, 1, cp.stderr)
            res = json.loads(out.read_text(encoding="utf-8"))
        self.assertEqual(len(res["findings"]), 1, res["findings"])
        f = res["findings"][0]
        self.assertEqual((f["line"], f["register"], f["expected"], f["observed"]),
                         (25, "queue_desc_lo", 0x1000, 0))
        self.assertEqual(f["rule_id"], "pci.common.read_value.queue_desc_lo")
        self.assertIsNone(f["requirement"])
        exp = f.get("explanation") or {}
        if exp:
            self.assertEqual(exp["primary"]["id"], "pci.common.read_value.queue_desc_lo")
            self.assertEqual(exp["primary"]["mapping"], "unmapped")
        for cit in [exp.get("primary") or {}, *exp.get("related", [])]:
            self.assertNotEqual(cit.get("requirement"), "pci.common.queue_size_and_enable")
            for s in cit.get("sentences") or []:
                self.assertNotIn("queue_size", s.get("text") or "")

    @needs_oracle
    def test_driver_feature_readback_prints_driver_feature_sentence_first(self):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        # Read back driver_feature word 1 after the driver wrote 1 (line 14).
        recs.insert(14, {"type": "reg", "dir": "r", "space": "common", "off": "0x0c",
                         "width": 4, "value": 0})
        with tempfile.TemporaryDirectory() as td:
            p = write_trace(Path(td), "drv_feat.jsonl", recs)
            cp = run_cli("audit", str(p), "--explain", "--oracle", str(ORACLE))
        self.assertEqual(cp.returncode, 1, cp.stderr)
        lines = cp.stdout.splitlines()
        self.assertIn("[pci.common.feature_selectors] (device)", lines[0])
        oasis = [ln for ln in lines if ln.strip().startswith("OASIS")]
        if oasis:  # absent without the OASIS sentence inventory
            self.assertIn("in driver_feature", oasis[0])


def _mmio(off: int, value=None, d: str = "r") -> dict:
    rec = {"type": "reg", "dir": d, "space": "mmio", "off": hex(off), "width": 4}
    if value is not None:
        rec["value"] = hex(value)
    return rec


class _AuditCase(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def _audit(self, name, recs, *extra, rc=None):
        p = write_trace(self.tmp, name, recs)
        out = self.tmp / (name + ".json")
        cp = run_cli("audit", str(p), "--format", "json", "--out", str(out),
                     "--oracle", str(ORACLE), *extra)
        self.assertIn(cp.returncode, (0, 1), cp.stderr)
        if rc is not None:
            self.assertEqual(cp.returncode, rc, out.read_text(encoding="utf-8"))
        return cp.returncode, json.loads(out.read_text(encoding="utf-8")), p


# ---------------------------------------------------------------------------
# MMIO shared memory discovery registers (§4.2.2, 0x0ac..0x0bc)
# ---------------------------------------------------------------------------

@needs_oracle
class MmioShmTests(_AuditCase):
    SENT = 0xFFFFFFFF

    def _with_shm(self, reads, header_regions=None):
        recs = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")
        if header_regions is not None:
            recs[0]["mmio"]["shm_regions"] = header_regions
        # After DRIVER_OK (line 30): the SHM probe becomes lines 31.. .
        recs[30:30] = reads
        return recs

    def test_tables_cover_shm_registers(self):
        for off, name in ((0x0AC, "SHMSel"), (0x0B0, "SHMLenLow"), (0x0B4, "SHMLenHigh"),
                          (0x0B8, "SHMBaseLow"), (0x0BC, "SHMBaseHigh")):
            self.assertEqual(lv_audit.MMIO_REGS[off][0], name)
            self.assertEqual(lv_audit.MMIO_REGS[off][2], off != 0x0AC)
            if off != 0x0AC:
                self.assertIsNone(lv_audit.read_value_requirement("mmio", name, self.SENT, 0))

    def test_non_existent_region_must_read_minus_one(self):
        s = self.SENT
        ok = [_mmio(0xAC, 0, "w"), _mmio(0xB0, s), _mmio(0xB4, s), _mmio(0xB8, s), _mmio(0xBC, s),
              _mmio(0xAC, 3, "w"), _mmio(0xB0, s), _mmio(0xB4, s)]
        self._audit("shm_ok.jsonl", self._with_shm(ok), rc=0)
        # A device that leaves the length at 0 for an unused SHMSel id.
        bad = [_mmio(0xAC, 0, "w"), _mmio(0xB0, 0), _mmio(0xB4, s), _mmio(0xB8, s), _mmio(0xBC, s),
               _mmio(0xAC, 3, "w"), _mmio(0xB0, s), _mmio(0xB4, 0)]
        _rc, res, _p = self._audit("shm_bad.jsonl", self._with_shm(bad), rc=1)
        self.assertEqual(len(res["findings"]), 2, res["findings"])
        for f, line, reg in zip(res["findings"], (32, 38), ("SHMLenLow", "SHMLenHigh")):
            self.assertEqual((f["line"], f["register"], f["severity"], f["actor"]),
                             (line, reg, "error", "device"))
            self.assertEqual((f["expected"], f["observed"]), (s, 0))
            self.assertEqual(f["rule_id"], f"mmio.regs.read_value.{reg}")
            self.assertIsNone(f["requirement"])
        # The queue steps after the probe are still audited.
        self.assertEqual(sum(1 for v in res["verdicts"] if v["layer"] == "queue"), 2)

    def test_header_regions_are_modelled(self):
        regions = [["0x200000000", "0x1000"]]
        ok = [_mmio(0xAC, 0, "w"), _mmio(0xB0, 0x1000), _mmio(0xB4, 0), _mmio(0xB8, 0),
              _mmio(0xBC, 2), _mmio(0xAC, 1, "w"), _mmio(0xB0, self.SENT)]
        self._audit("shm_region.jsonl", self._with_shm(ok, regions), rc=0)
        bad = [_mmio(0xAC, 0, "w"), _mmio(0xB0, self.SENT)]
        _rc, res, _p = self._audit("shm_region_bad.jsonl", self._with_shm(bad, regions), rc=1)
        self.assertEqual([(f["line"], f["expected"], f["observed"]) for f in res["findings"]],
                         [(32, 0x1000, self.SENT)])


# ---------------------------------------------------------------------------
# Driver accepts an unoffered feature bit; the device masks it and keeps FEATURES_OK
# ---------------------------------------------------------------------------

@needs_oracle
class UnofferedFeatureRecoveryTests(_AuditCase):
    CASCADE = ("transport_rejected_qcfg_disallowed", "transport_rejected_bad_trans",
               "transport_rejected_notify_before_driver_ok", "invalid_queue_size",
               "overlapping_ring_areas")

    def assert_primary_findings(self, res, fok_line, bits):
        fok = [f for f in res["findings"] if f["reason"] == "features_ok_rejected"]
        self.assertEqual(len(fok), 1, res["findings"])
        self.assertEqual((fok[0]["line"], fok[0]["actor"], fok[0]["severity"]),
                         (fok_line, "driver", "warning"))
        self.assertEqual(fok[0]["unoffered_bits"], bits)
        self.assertEqual(fok[0]["requirement"], "lifecycle.features.driver_subset_and_deps")
        self.assertIn("model_driver_features", fok[0])
        st = [f for f in res["findings"] if f["reason"] == "read_value_mismatch"]
        self.assertEqual(len(st), 1, res["findings"])
        self.assertEqual((st[0]["line"], st[0]["actor"], st[0]["severity"]),
                         (fok_line + 1, "device", "error"))
        self.assertEqual(st[0]["requirement"], "lifecycle.features.device_offered_and_features_ok")
        self.assertEqual(st[0]["observed"] & lv_audit.STATUS_FEATURES_OK, lv_audit.STATUS_FEATURES_OK)
        self.assertIn("never offered", st[0]["message"])
        for f in res["findings"]:
            self.assertNotIn(f["reason"], self.CASCADE, f)

    def test_mmio_masked_bit_keeps_auditing_queue_steps(self):
        # Offer VERSION_1 only; the driver also accepts EVENT_IDX (bit 29), the device masks
        # it and keeps FEATURES_OK; the second service step over-reports used.len.
        recs = read_lines(EXAMPLES / NEGATIVE)
        recs[12]["value"] = "0x20000000"                    # DriverFeatures word 0 (line 13)
        rc, res, _p = self._audit("mmio_unoffered.jsonl", recs, rc=1)
        self.assert_primary_findings(res, 16, [29])
        queue = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertEqual([v["line"] for v in queue], [32, 36])
        self.assertEqual(queue[0]["outcome"], 0)
        self.assertIs(queue[0]["event_idx"], False)          # masked to the offer
        self.assertEqual((queue[1]["reason"], queue[1]["severity"], queue[1]["actor"]),
                         ("used_len_exceeds_writable_cap", "error", "device"))
        self.assertEqual(len(res["findings"]), 3, res["findings"])
        self.assertIn("mmio.queue.size_ready_and_post_enable_immutability",
                      res["exercised"]["requirements"])

    def test_pci_masked_bit_keeps_auditing_queue_steps(self):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs[11]["value"] = "0x20000001"                    # driver_feature word 0 (line 12)
        recs[50]["used"] = [{"id": 1, "len": 300}]           # line 51: writable cap is 256
        rc, res, _p = self._audit("pci_unoffered.jsonl", recs, rc=1)
        self.assert_primary_findings(res, 15, [0])
        queue = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertEqual([v["line"] for v in queue], [48, 51])
        self.assertEqual(queue[0]["outcome"], 0)
        self.assertIs(queue[0]["event_idx"], True)
        self.assertEqual(queue[1]["reason"], "used_len_exceeds_writable_cap")
        self.assertEqual(len(res["findings"]), 3, res["findings"])

    def test_header_driver_features_are_masked_too(self):
        recs = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")
        recs[12]["value"] = "0x20000000"
        recs[0]["driver_features"] = "0x120000000"
        recs[0]["queues"][0].update({"size": 8, "desc": "0x1000", "driver": "0x2000",
                                     "device": "0x3000"})
        rc, res, _p = self._audit("mmio_unoffered_hdr.jsonl", recs, rc=1)
        self.assert_primary_findings(res, 16, [29])
        queue = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertTrue(queue and all(v["outcome"] == 0 and v["event_idx"] is False for v in queue))
        self.assertEqual(len(res["findings"]), 2, res["findings"])

    def test_device_that_fails_features_ok_is_not_recovered(self):
        recs = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")
        recs[12]["value"] = "0x20000000"
        recs[16]["value"] = 3                                # device failed FEATURES_OK
        _rc, res, _p = self._audit("mmio_unoffered_rejected.jsonl", recs, rc=1)
        fok = [f for f in res["findings"] if f["reason"] == "features_ok_rejected"]
        self.assertEqual(len(fok), 1, res["findings"])
        self.assertEqual(fok[0]["unoffered_bits"], [29])
        self.assertNotIn("model_driver_features", fok[0])
        self.assertFalse([f for f in res["findings"]
                          if f["line"] == 17 and f["reason"] == "read_value_mismatch"])
        # The driver went on configuring a queue the device refused: genuine driver warnings.
        self.assertTrue([f for f in res["findings"]
                         if f["reason"] == "transport_rejected_qcfg_disallowed"])


# ---------------------------------------------------------------------------
# Zero-length descriptor policy fault (fault 20) and --note-should-not
# ---------------------------------------------------------------------------

@needs_oracle
class ZeroLenPolicyTests(_AuditCase):
    def _cases(self):
        split = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")[:32]
        split[31].update({"descs": [{"idx": 0, "addr": "0x4000", "len": 0, "flags": 2, "next": 0}],
                          "used": [], "dirty": [], "irq": False})
        packed = read_lines(EXAMPLES / "packed_conformant.jsonl")[:3]
        packed[2].update({"descs": [{"slot": 0, "addr": "0x4000", "len": 0, "id": 0, "flags": "0x82"}],
                          "used": [], "dirty": [], "irq": False})
        return (("split", split, 32, 5), ("packed", packed, 3, 44))

    def _strict(self, recs):
        recs[0]["policy"] = {"allow_zero_len_desc": False}
        return recs

    def test_policy_rule_never_cites_write_order(self):
        for ring, recs, line, standin in self._cases():
            with self.subTest(ring=ring):
                self.assertEqual(lv_audit.zero_len_standin_clause(ring), standin)
                recs = self._strict(recs)
                _rc, res, p = self._audit(f"zero_{ring}.jsonl", recs, "--explain", rc=1)
                self.assertEqual(len(res["findings"]), 1, res["findings"])
                f = res["findings"][0]
                self.assertEqual((f["line"], f["fault"], f["severity"], f["actor"]),
                                 (line, 20, "warning", "driver"))
                self.assertEqual(f["rule_id"], "queue.policy.zero_len_descriptor")
                self.assertEqual(f["policy"], "allow_zero_len_desc")
                self.assertIsNone(f["requirement"])
                self.assertIsNone(f["primary_clause"])
                self.assertIsNone(f["section"])
                self.assertNotIn(standin, f["clauses"])
                self.assertIn("zero-length descriptor", f["message"])
                self.assertNotIn("writable", f["message"])
                exp = f.get("explanation")
                if exp:
                    self.assertEqual(exp["primary"]["kind"], "policy")
                    self.assertNotIn(standin, exp["violated_clauses"])
                    self.assertNotIn(standin, [c["id"] for c in exp["related"]])
                cp = run_cli("audit", str(p), "--explain", "--oracle", str(ORACLE))
                self.assertEqual(cp.returncode, 1, cp.stderr)
                self.assertIn("[queue.policy.zero_len_descriptor]", cp.stdout)
                self.assertNotIn("writable_after_readable", cp.stdout)
                self.assertNotIn("device-writable descriptor elements after", cp.stdout)

    def test_allow_zero_len_desc_accepts_them(self):
        for ring, recs, _line, _standin in self._cases():
            with self.subTest(ring=ring):
                recs[0]["policy"] = {"allow_zero_len_desc": True}
                self._audit(f"zero_ok_{ring}.jsonl", recs, rc=0)

    def test_default_policy_is_oasis_literal(self):
        """rev-independence M1: zero-length descriptors are accepted by default."""
        for ring, recs, _line, _standin in self._cases():
            with self.subTest(ring=ring):
                recs[0].pop("policy", None)
                _rc, res, _p = self._audit(f"zero_default_{ring}.jsonl", recs, rc=0)
                self.assertEqual(res["findings"], [])
                q = [v for v in res["verdicts"] if v["layer"] == "queue"]
                self.assertTrue(q[-1]["oracle"]["request"])
        # The SESSION_INIT policy word carries bit 2 by default (and with `policy: {}`).
        recs = read_lines(EXAMPLES / "packed_conformant.jsonl")
        _rc, res, _p = self._audit("policy_default.jsonl", recs, rc=0)
        self.assertEqual(lv_audit.DEFAULT_POLICY_FLAGS, 7)
        hdr = lv_audit.parse_header(dict(recs[0], policy={}), 1)
        self.assertEqual(hdr.policy_flags & lv_audit.POLICY_ALLOW_ZERO_LEN_DESC,
                         lv_audit.POLICY_ALLOW_ZERO_LEN_DESC)
        hdr = lv_audit.parse_header(dict(recs[0], policy={"allow_zero_len_desc": False}), 1)
        self.assertEqual(hdr.policy_flags & lv_audit.POLICY_ALLOW_ZERO_LEN_DESC, 0)
        # Session.lean decodes bit 2 as allowZeroLenDesc.
        src = REPO_ROOT / "LeanVirtio" / "Oracle" / "Virtqueue" / "Session.lean"
        if src.is_file():
            self.assertIn("let allowZeroLen   := (bits &&& 4) != 0",
                          src.read_text(encoding="utf-8"))


@needs_oracle
class SplitIndirectTableTests(_AuditCase):
    """Split chains whose indirect tables are in flight at the same time, keyed by `slot` (the
    descriptor-table index of the VIRTQ_DESC_F_INDIRECT descriptor) or unkeyed (one shared
    shadow table per queue)."""

    HDR = {"type": "header", "format": "lv-trace-v1", "transport": "pci",
           "device_features": "0x110000000", "driver_features": "0x110000000",
           "ram": [["0x0", "0x100000"]],
           "queues": [{"index": 0, "max_size": 8, "size": 8, "desc": "0x1000",
                       "driver": "0x1080", "device": "0x2000"}]}

    @staticmethod
    def _pointer(idx, addr):
        return {"idx": idx, "addr": addr, "len": 32, "flags": "0x4", "next": 0}

    @staticmethod
    def _table(slot, readable, writable, capacity):
        entries = [{"idx": 0, "addr": readable, "len": 16, "flags": "0x1", "next": 1},
                   {"idx": 1, "addr": writable, "len": capacity, "flags": "0x2", "next": 0}]
        if slot is not None:
            for entry in entries:
                entry["slot"] = slot
        return entries

    @staticmethod
    def _step(avail_idx, *, descs=(), indirect=(), ring=(), completion=None):
        step = {"type": "split", "queue": 0, "avail_flags": 0, "avail_idx": avail_idx,
                "used_event": 0, "descs": list(descs), "indirect": list(indirect),
                "avail_ring": [{"slot": s, "head": h} for s, h in ring],
                "used": [], "dirty": [], "irq": completion is not None}
        if completion is not None:
            head, addr, length = completion
            step["used"] = [{"id": head, "len": length}]
            step["dirty"] = [[addr, length]]
        return step

    def _clean(self, name, *steps):
        _, res, _ = self._audit(name, [self.HDR, *steps], rc=0)
        self.assertEqual(res["findings"], [])
        return [v for v in res["verdicts"] if v["layer"] == "queue"]

    def _two_tables(self, keyed):
        # Head 0 links to indirect descriptor 1. Head 2 is itself indirect.
        a = self._table(1 if keyed else None, "0x20000", "0x21000", 64)
        b = self._table(2 if keyed else None, "0x30000", "0x31000", 512)
        descs = [{"idx": 0, "addr": "0x8000", "len": 8, "flags": "0x1", "next": 1},
                 self._pointer(1, "0x10000"), self._pointer(2, "0x11000")]
        return [self._step(2, descs=descs, indirect=a + b, ring=[(0, 0), (1, 2)]),
                self._step(2, completion=(0, "0x21000", 64)),
                self._step(2, completion=(2, "0x31000", 512))]

    def test_keyed_tables_are_independent(self):
        pop, a, b = self._clean("ind_keyed.jsonl", *self._two_tables(True))
        self.assertEqual((a["writable_cap"], b["writable_cap"]), (64, 512))
        self.assertIn("1@1:", pop["oracle"]["request"])
        self.assertIn("2@1:", pop["oracle"]["request"])

    def test_unkeyed_tables_share_one_shadow(self):
        # Known limitation of the unkeyed form, kept for compatibility: the tables collide,
        # so the first completion is checked against the second table.
        _, res, _ = self._audit("ind_shared.jsonl", [self.HDR, *self._two_tables(False)], rc=1)
        self.assertEqual([(f["line"], f["reason"]) for f in res["findings"]],
                         [(3, "dirty_outside_writable")])

    def test_slot_reuse(self):
        desc = self._pointer(7, "0x10000")
        a = self._table(7, "0x20000", "0x21000", 64)
        first = self._step(1, descs=[desc], indirect=a, ring=[(0, 7)],
                           completion=(7, "0x21000", 64))
        # The same pointer retains entries. A new pointer must allow an unkeyed table.
        updated = dict(a[1], len=128)
        b = self._table(None, "0x50000", "0x51000", 512)
        for pointer, entries, addr, cap in [
            (desc, [], "0x21000", 64),
            (desc, [updated], "0x21000", 128),
            (self._pointer(7, "0x40000"), b, "0x51000", 512),
        ]:
            with self.subTest(cap=cap):
                second = self._step(2, descs=[pointer], indirect=entries, ring=[(1, 7)],
                                    completion=(7, addr, cap))
                old, new = self._clean(f"ind_reuse_{cap}.jsonl", first, second)
                self.assertEqual((old["writable_cap"], new["writable_cap"]), (64, cap))

    def test_indirect_clause_follows_the_completed_chain(self):
        for keyed in (True, False):
            with self.subTest(keyed=keyed):
                table = self._table(0 if keyed else None, "0x20000", "0x21000", 64)
                descs = [self._pointer(0, "0x10000"),
                         {"idx": 2, "addr": "0x30000", "len": 64, "flags": "0x2", "next": 0}]
                _, direct, indirect = self._clean(
                    f"ind_clause_{keyed}.jsonl",
                    self._step(2, descs=descs, indirect=table, ring=[(0, 0), (1, 2)]),
                    self._step(2, completion=(2, "0x30000", 64)),
                    self._step(2, completion=(0, "0x21000", 64)))
                self.assertEqual((direct["clauses"][0], indirect["clauses"][0]), (8, 14))


@needs_oracle
class NoteShouldNotTests(_AuditCase):
    CASES = (
        # (name, example, 1-based line, mutation, ring, requirement)
        ("split_no_interrupt", "split_mmio_conformant.jsonl", 36, {"avail_flags": 1},
         "split.notify.dev_used_no_event_idx.should_not", "VIRTQ_AVAIL_F_NO_INTERRUPT"),
        ("split_event_idx", "pci_bringup_conformant.jsonl", 51, {"irq": True},
         "split.notify.dev_used_event_idx.should_not", "used_event=5"),
        ("packed_disable", "packed_conformant.jsonl", 5, {"irq": True},
         "packed.notify.event_suppression_protocol", "RING_EVENT_FLAGS_DISABLE"),
    )

    def test_default_is_silent_and_flag_adds_one_note(self):
        for name, example, line, mut, rid, state in self.CASES:
            with self.subTest(case=name):
                recs = read_lines(EXAMPLES / example)
                recs[line - 1].update(mut)
                _rc, res, p = self._audit(f"{name}.jsonl", recs, rc=0)
                self.assertEqual(res["findings"], [])
                self.assertEqual(res["summary"]["findings"]["note"], 0)
                q = next(v for v in res["verdicts"] if v["line"] == line and v["layer"] == "queue")
                self.assertEqual((q["obligation"], q["outcome"]), ("may", 0))
                _rc, res, _p = self._audit(f"{name}_n.jsonl", recs, "--note-should-not",
                                           "--explain", rc=0)
                self.assertEqual(res["verdict"], "conformant")
                self.assertEqual(len(res["findings"]), 1, res["findings"])
                f = res["findings"][0]
                self.assertEqual((f["line"], f["severity"], f["actor"], f["reason"]),
                                 (line, "note", "device", "notification_under_suppression"))
                self.assertEqual((f["rule_id"], f["requirement"], f["obligation"]), (rid, rid, "may"))
                self.assertIn(state, f["suppression"])
                self.assertEqual(lv_audit.ledger_actor(rid), "device")
                exp = f.get("explanation")
                if name.startswith("split_"):
                    self.assertIn("SHOULD NOT", f["message"])
                    self.assertNotIn("MUST", f["message"])
                    if isinstance(exp, dict) and exp.get("primary"):
                        self.assertEqual((exp["primary"]["role"], exp["primary"]["rfc2119"]),
                                         ("note", "SHOULD NOT"))
                else:
                    self.assertIn("without an explicit SHOULD NOT", f["message"])
                    self.assertNotIn("MUST", f["message"])
                    if isinstance(exp, dict) and exp.get("primary"):
                        self.assertEqual((exp["primary"]["role"], exp["primary"]["rfc2119"]),
                                         ("note", ""))
                        self.assertNotIn("MUST)", exp["message"])
                out = self.tmp / f"{name}.sarif"
                cp = run_cli("audit", str(p), "--note-should-not", "--format", "sarif",
                             "--out", str(out), "--oracle", str(ORACLE))
                self.assertEqual(cp.returncode, 0, cp.stderr)
                results = json.loads(out.read_text(encoding="utf-8"))["runs"][0]["results"]
                self.assertEqual([r["level"] for r in results], ["note"])
                lv_explain, scorecard = _load_explain_modules()
                if scorecard is not None:
                    sc = scorecard.build_scorecard([(name, res)])
                    req = {r["id"]: r for r in sc["requirements"]}
                    self.assertEqual(sc["unattributed_findings"], [])
                    if name.startswith("split_"):
                        self.assertEqual(req[rid]["status"], "unexercised")
                        self.assertEqual(req[rid]["evidence"]["exercised"], 0)
                    else:
                        sc_plain = scorecard.build_scorecard(
                            [(name, {**res, "verdicts": [v for v in res["verdicts"]
                                                         if v.get("reason") != "notification_under_suppression"]})])
                        req_plain = {r["id"]: r for r in sc_plain["requirements"]}
                        self.assertEqual(req[rid]["evidence"]["exercised"],
                                         req_plain[rid]["evidence"]["exercised"])

    def test_conformant_examples_have_no_notes(self):
        for name in CONFORMANT:
            with self.subTest(name=name):
                _rc, res, _p = self._audit(name, read_lines(EXAMPLES / name), "--note-should-not",
                                           rc=0)
                self.assertEqual(res["findings"], [])

    def test_note_quotes_the_should_not_sentence(self):
        """Split notes quote SHOULD NOT (not MUST); packed notes quote lowercase guidance."""
        for name, example, line, mut, rid, want_sub in (
            ("split_no_ev", "split_mmio_conformant.jsonl", 36, {"avail_flags": 1},
             "split.notify.dev_used_no_event_idx.should_not", "SHOULD NOT"),
            ("split_ev", "pci_bringup_conformant.jsonl", 51, {"irq": True},
             "split.notify.dev_used_event_idx.should_not", "SHOULD NOT"),
            ("packed_dis", "packed_conformant.jsonl", 5, {"irq": True},
             "packed.notify.event_suppression_protocol", "should be sent"),
        ):
            with self.subTest(case=name):
                recs = read_lines(EXAMPLES / example)
                recs[line - 1].update(mut)
                p = write_trace(self.tmp, f"{name}.jsonl", recs)
                cp = run_cli("audit", str(p), "--note-should-not", "--explain",
                             "--oracle", str(ORACLE))
                self.assertEqual(cp.returncode, 0, cp.stderr)
                block = cp.stdout.split(f"{p}:{line}: note:", 1)[1].split("lv-audit:", 1)[0]
                self.assertIn(f"[{rid} ", block)
                quotes = [ln for ln in block.splitlines() if ln.strip().startswith("OASIS")]
                if not quotes:
                    self.skipTest("explain library cites no sentence for queue notes (or no "
                                  "OASIS sentence inventory)")
                self.assertIn(want_sub, quotes[0])
                self.assertNotIn("MUST", quotes[0])
                if name == "packed_dis":
                    self.assertNotIn("SHOULD NOT", quotes[0])
                    self.assertNotIn("SHOULD ", quotes[0])


# ---------------------------------------------------------------------------
# Robustness: malformed input exits 2, protocol parsing, oracle path, ledger ids
# ---------------------------------------------------------------------------

def _gate_requirements() -> set[str]:
    """Requirement ids cited by name inside lv_audit.py outside the register tables."""
    import re as _re
    src = LV_AUDIT.read_text(encoding="utf-8")
    ids = set(_re.findall(r'"((?:lifecycle|pci|mmio|config|split|packed)\.[a-z0-9_.]+)"', src))
    # Synthesized rule-id prefixes and clause names are not ledger requirements.
    return {i for i in ids if not i.endswith(".") and ".read_value" not in i
            and not i.startswith(("split.", "packed."))}


@needs_oracle
class UsedLenResyncTests(_AuditCase):
    """A used element whose len exceeds the buffer's writable capacity is a device error, but
    the completion still happened: later steps must be judged against the advanced ring
    state, not reported as driver faults (e.g. avail_jump_beyond_queue_size)."""

    def test_completion_still_applied(self):
        recs = [self._split_hdr()]
        for n in range(8):
            d = n % 2
            recs.append({"type": "split", "queue": 0, "avail_flags": 0, "avail_idx": n + 1,
                         "used_event": 0,
                         "descs": [{"idx": d, "addr": f"0x{0x10000 + 0x1000 * d:x}", "len": 100,
                                    "flags": "0x0", "next": 0}],
                         "avail_ring": [{"slot": n % 2, "head": d}], "dirty": [],
                         # TX-style chain: device-readable only. The first four completions
                         # report len=100 (a device error), the rest correctly report 0.
                         "used": [{"id": d, "len": 100 if n < 4 else 0}], "irq": True})
        _rc, res, _p = self._audit("used_len_resync.jsonl", recs, rc=1)
        found = [(f["line"], f["actor"], f["reason"]) for f in res["findings"]]
        self.assertEqual(found, [(n + 2, "device", "used_len_exceeds_writable_cap")
                                 for n in range(4)])

    def test_packed_completion_still_applied(self):
        hdr = {"type": "header", "format": "lv-trace-v1", "transport": "pci",
               "device_features": "0x500000000", "driver_features": "0x500000000",
               "ram": [["0x0", "0x100000"]],
               "queues": [{"index": 0, "max_size": 2, "size": 2, "desc": "0x1000",
                           "driver": "0x2000", "device": "0x3000", "layout": "packed"}]}
        recs = [hdr]
        for n in range(8):
            d = n % 2
            # Driver wrap counter starts at 1 and flips on every lap of the 2-slot ring:
            # AVAIL (bit 7) equals it and USED (bit 15) is its inverse.
            flags = "0x80" if (n // 2) % 2 == 0 else "0x8000"
            recs.append({"type": "packed", "queue": 0, "event_off_wrap": 0, "event_flags": 0,
                         "descs": [{"slot": d, "addr": f"0x{0x10000 + 0x1000 * d:x}",
                                    "len": 100, "id": d, "flags": flags}],
                         "dirty": [],
                         "used": [{"id": d, "len": 100 if n < 4 else 0}], "irq": True})
        _rc, res, _p = self._audit("packed_used_len_resync.jsonl", recs, rc=1)
        found = [(f["line"], f["actor"], f["reason"]) for f in res["findings"]]
        self.assertEqual(found, [(n + 2, "device", "used_len_exceeds_writable_cap")
                                 for n in range(4)])

    @staticmethod
    def _split_hdr():
        return {"type": "header", "format": "lv-trace-v1", "transport": "pci",
                "device_features": "0x100000000", "driver_features": "0x100000000",
                "ram": [["0x0", "0x100000"]],
                "queues": [{"index": 0, "max_size": 2, "size": 2, "desc": "0x1000",
                            "driver": "0x1080", "device": "0x2000"}]}

    @staticmethod
    def _wstep(avail_idx, ring, used, dirty):
        # Two 64-byte device-writable buffers, descriptors 0 and 1.
        return {"type": "split", "queue": 0, "avail_flags": 0, "avail_idx": avail_idx,
                "used_event": 0,
                "descs": [{"idx": 0, "addr": "0x10000", "len": 64, "flags": "0x2", "next": 0},
                          {"idx": 1, "addr": "0x11000", "len": 64, "flags": "0x2", "next": 0}],
                "avail_ring": [{"slot": s, "head": h} for s, h in ring],
                "dirty": [list(d) for d in dirty],
                "used": [{"id": i, "len": n} for i, n in used], "irq": True}

    def test_batch_reports_first_violation_and_continues(self):
        # One step completes an oversized buffer and then a second one, valid or also
        # oversized; the step reports the first violation, and the next step, reusing both
        # slots, must be clean.
        for second_len in (64, 200):
            with self.subTest(second_len=second_len):
                recs = [self._split_hdr(),
                        self._wstep(2, [(0, 0), (1, 1)], [(0, 100), (1, second_len)],
                                    [("0x10000", 64), ("0x11000", 64)]),
                        self._wstep(4, [(0, 0), (1, 1)], [(0, 64), (1, 64)],
                                    [("0x10000", 64), ("0x11000", 64)])]
                _rc, res, _p = self._audit(f"used_len_batch_{second_len}.jsonl", recs, rc=1)
                found = [(f["line"], f["actor"], f["reason"]) for f in res["findings"]]
                self.assertEqual(found, [(2, "device", "used_len_exceeds_writable_cap")])
                f = res["findings"][0]
                self.assertEqual((f["used_id"], f["used_len"], f["writable_cap"]),
                                 (0, 100, 64))

    def test_impossible_batch_is_still_rejected(self):
        # Two buffers published, three completions: head 0 cannot complete twice. The
        # oversized first completion must not let the step through.
        recs = [self._split_hdr(),
                self._wstep(2, [(0, 0), (1, 1)], [(0, 65), (1, 0), (0, 0)], [])]
        _rc, res, _p = self._audit("used_len_impossible.jsonl", recs, rc=1)
        self.assertEqual([(f["line"], f["reason"]) for f in res["findings"]],
                         [(2, "unpopped_or_dup_used_id")])

    def test_stray_write_with_oversized_len_keeps_notification_state(self):
        # The oversized completion also writes past its buffer. The step reports the stray
        # write ahead of the length error, and its completion must still count as notified
        # (the step sent an IRQ), so the following idle step needs none.
        first = self._wstep(1, [(0, 0)], [(0, 65)], [("0x10000", 65)])
        idle = {"type": "split", "queue": 0, "avail_idx": 1, "used": [], "dirty": [],
                "irq": False}
        _rc, res, _p = self._audit("used_len_stray.jsonl",
                                   [self._split_hdr(), first, idle], rc=1)
        self.assertEqual([(f["line"], f["reason"]) for f in res["findings"]],
                         [(2, "dirty_outside_writable")])

    def test_stray_write_keeps_notification_state(self):
        # A stray write with a valid used len: the step is still committed, so the
        # following idle step reports no missed notification.
        first = self._wstep(1, [(0, 0)], [(0, 64)], [("0x10000", 65)])
        idle = {"type": "split", "queue": 0, "avail_idx": 1, "used": [], "dirty": [],
                "irq": False}
        _rc, res, _p = self._audit("stray.jsonl", [self._split_hdr(), first, idle], rc=1)
        self.assertEqual([(f["line"], f["reason"]) for f in res["findings"]],
                         [(2, "dirty_outside_writable")])

    def test_oversized_len_does_not_hide_stray_write_in_batch(self):
        # One step has both errors: completion 0 reports an oversized len, and the step's
        # writes include a range outside both writable buffers (inside guest RAM). Writes are
        # recorded per step, not per completion; the stray write is reported.
        first = self._wstep(2, [(0, 0), (1, 1)], [(0, 65), (1, 16)],
                            [("0x11000", 16), ("0x40000", 4)])
        _rc, res, _p = self._audit("stray_batch.jsonl", [self._split_hdr(), first], rc=1)
        self.assertEqual([(f["line"], f["reason"]) for f in res["findings"]],
                         [(2, "dirty_outside_writable")])

    def test_packed_stray_write_keeps_notification_state(self):
        # A 65-byte write into a 64-byte buffer, reported with a valid (64) or an oversized
        # (65) used len: the stray write is reported and the following idle step needs no
        # notification.
        hdr = {"type": "header", "format": "lv-trace-v1", "transport": "pci",
               "device_features": "0x500000000", "driver_features": "0x500000000",
               "ram": [["0x0", "0x100000"]],
               "queues": [{"index": 0, "max_size": 2, "size": 2, "desc": "0x1000",
                           "driver": "0x2000", "device": "0x3000", "layout": "packed"}]}
        idle = {"type": "packed", "queue": 0, "event_off_wrap": 0, "event_flags": 0,
                "descs": [], "dirty": [], "used": [], "irq": False}
        for used_len in (64, 65):
            with self.subTest(used_len=used_len):
                first = {"type": "packed", "queue": 0, "event_off_wrap": 0, "event_flags": 0,
                         "descs": [{"slot": 0, "addr": "0x10000", "len": 64, "id": 0,
                                    "flags": "0x82"}],
                         "dirty": [["0x10000", 65]], "used": [{"id": 0, "len": used_len}],
                         "irq": True}
                _rc, res, _p = self._audit(f"packed_stray_{used_len}.jsonl",
                                           [hdr, first, idle], rc=1)
                self.assertEqual([(f["line"], f["reason"]) for f in res["findings"]],
                                 [(2, "dirty_outside_writable")])


class RobustnessTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def _hdr(self):
        return {"type": "header", "format": "lv-trace-v1", "transport": "mmio",
                "device_features": "0x100000000", "ram": [[0, "0x100000"]],
                "queues": [{"index": 0, "max_size": 8}]}

    def test_parse_int_leading_zeros_and_limits(self):
        self.assertEqual(lv_audit.parse_int("0123"), 123)      # never octal, never a crash
        self.assertEqual(lv_audit.parse_int("0x0010"), 16)
        self.assertEqual(lv_audit.parse_int("0X10"), 16)
        self.assertIsNone(lv_audit.parse_int("9" * 5000))       # no int-digit-limit crash
        self.assertIsNone(lv_audit.parse_int("0x" + "f" * 100))
        self.assertEqual(lv_audit.parse_int("0x" + "f" * 32), (1 << 128) - 1)

    def test_parse_verdict_by_key(self):
        base = ("VERDICT outcome=3 needs_reset=0 fault=15 obligation=0 err=32 "
                "clauses=22,6,63,51 used_id=1 used_len=300 writable_cap=256 reason=x_y")
        v = lv_audit.parse_verdict(base)
        self.assertEqual((v["outcome"], v["fault"], v["clauses"], v["reason"], v["needs_reset"]),
                         (3, 15, [22, 6, 63, 51], "x_y", False))
        # PROTOCOL.md section 2.2: keys may be appended before `reason=`; unknown keys and
        # any key order are accepted.
        extended = base.replace(" reason=", " future_key=7 another=a,b reason=")
        self.assertEqual(lv_audit.parse_verdict(extended), v)
        shuffled = ("VERDICT reason=x_y clauses=22,6,63,51 writable_cap=256 used_len=300 "
                    "used_id=1 err=32 obligation=0 fault=15 needs_reset=0 outcome=3")
        self.assertEqual(lv_audit.parse_verdict(shuffled), v)
        for bad in ("ERR parse", "VERDICT outcome=3", base.replace("needs_reset=0", "needs_reset=2"),
                    base.replace("clauses=22,6,63,51", "clauses=22,6"), base + " junk",
                    base.replace("outcome=3", "outcome=" + "9" * 5000)):
            with self.subTest(bad=bad[:40]):
                with self.assertRaises(lv_audit.OracleError):
                    lv_audit.parse_verdict(bad)

    def test_resolve_oracle_is_absolute(self):
        p = lv_audit.resolve_oracle("./some/oracle")
        self.assertTrue(p.is_absolute())
        self.assertEqual(p, (Path.cwd() / "some" / "oracle").resolve())
        self.assertTrue(lv_audit.resolve_oracle(None).is_absolute())

    def test_relative_oracle_never_searches_path(self):
        """rev-bugs M2: `--oracle ./x` runs ./x, never an `x` found on $PATH."""
        local, pathdir = self.tmp / "work", self.tmp / "bin"
        local.mkdir()
        pathdir.mkdir()
        for d, tag in ((local, "local"), (pathdir, "path")):
            script = d / "fake_oracle"
            script.write_text(f"#!/bin/sh\ntouch '{self.tmp}/ran_{tag}'\nexit 0\n",
                              encoding="utf-8")
            script.chmod(0o755)
        trace = write_trace(local, "t.jsonl", [self._hdr()])
        env = dict(os.environ, PATH=f"{pathdir}{os.pathsep}{os.environ.get('PATH', '')}")
        cp = subprocess.run([sys.executable, "-B", str(LV_AUDIT), "audit", "t.jsonl",
                             "--oracle", "./fake_oracle"], cwd=local, env=env,
                            capture_output=True, text=True, timeout=60)
        self.assertEqual(cp.returncode, 2, cp.stderr)        # the fake speaks no protocol
        self.assertTrue((self.tmp / "ran_local").exists(), cp.stderr)
        self.assertFalse((self.tmp / "ran_path").exists())
        self.assertTrue(trace.exists())

    def _write_bytes(self, name: str, data: bytes) -> Path:
        p = self.tmp / name
        p.write_bytes(data)
        return p

    def test_adversarial_inputs_exit_2_without_traceback(self):
        hdr = json.dumps(self._hdr()).encode()
        cases = {
            "non_utf8_header": b'{"type": "header", "producer": "caf\xe9"}\n',
            "non_utf8_later": hdr + b'\n{"type": "note", "text": "\xff\xfe"}\n',
            "huge_int": hdr + b'\n{"type": "reg", "dir": "r", "off": ' + b"9" * 5000 + b', "width": 4}\n',
            "huge_int_str": hdr + b'\n{"type": "reg", "dir": "r", "off": "' + b"9" * 5000 + b'", "width": 4}\n',
            "deep_nesting": hdr + b"\n" + b"[" * 200000 + b"]" * 200000 + b"\n",
            "top_level_list": b"[1, 2]\n",
            "header_not_object": b'"header"\n',
        }
        for name, data in cases.items():
            p = self._write_bytes(f"{name}.jsonl", data)
            for sub in ("validate", "audit"):
                with self.subTest(case=name, sub=sub):
                    cp = run_cli(sub, str(p))
                    self.assertEqual(cp.returncode, 2, cp.stdout + cp.stderr)
                    self.assertNotIn("Traceback", cp.stderr)
            cp = run_cli("audit", str(p), "--format", "json")
            self.assertEqual(json.loads(cp.stdout)["verdict"], "error")

    def test_leading_zero_decimal_string_is_valid(self):
        p = write_trace(self.tmp, "oct.jsonl", [
            self._hdr(), {"type": "reg", "dir": "r", "off": "0000", "width": 4, "value": "0123"}])
        cp = run_cli("validate", str(p))
        self.assertEqual(cp.returncode, 0, cp.stderr)

    def test_unwritable_out_exits_2(self):
        p = write_trace(self.tmp, "ok.jsonl", [self._hdr()])
        cp = run_cli("audit", str(p), "--format", "json", "--out", str(self.tmp / "no" / "x.json"))
        self.assertEqual(cp.returncode, 2, cp.stderr)
        self.assertNotIn("Traceback", cp.stderr)

    def test_new_dev_events_validate(self):
        h = self._hdr()
        ok = [h, {"type": "dev", "event": "queue_reset_done", "queue": 0},
              {"type": "dev", "event": "suspend_done"},
              {"type": "dev", "event": "suspend_done", "ok": False},
              {"type": "dev", "event": "resume_done", "ok": True}]
        cp = run_cli("validate", str(write_trace(self.tmp, "dev_ok.jsonl", ok)))
        self.assertEqual(cp.returncode, 0, cp.stderr)
        bad = [
            ({"type": "dev", "event": "queue_reset_done"}, "missing required field 'queue'"),
            ({"type": "dev", "event": "queue_reset_done", "queue": 5}, "not declared"),
            ({"type": "dev", "event": "suspend_done", "ok": "yes"}, "boolean"),
            ({"type": "dev", "event": "used_irq", "queue": 0, "ok": True}, "only allowed"),
            ({"type": "dev", "event": "queue_reset"}, "queue_reset_done"),
        ]
        for rec, needle in bad:
            with self.subTest(rec=rec):
                cp = run_cli("validate", str(write_trace(self.tmp, "dev_bad.jsonl", [h, rec])))
                self.assertEqual(cp.returncode, 2, cp.stdout)
                self.assertIn(needle, cp.stderr)

    def test_schema_lists_new_dev_events_and_note_text(self):
        schema = json.loads((AUDIT_DIR / "lv-trace-v1.schema.json").read_text(encoding="utf-8"))
        dev = schema["$defs"]["dev"]
        for e in ("queue_reset_done", "suspend_done", "resume_done"):
            self.assertIn(e, dev["properties"]["event"]["enum"])
        self.assertIn("ok", dev["properties"])
        self.assertIn("text", schema["$defs"]["note"]["properties"])
        pol = schema["$defs"]["header"]["properties"]["policy"]["properties"]
        self.assertIs(pol["allow_zero_len_desc"].get("default"), True)

    def test_register_tables_cover_ring_reset_and_admin_queue(self):
        self.assertEqual(lv_audit.PCI_COMMON_REGS[0x38][0], "queue_notify_data")
        self.assertEqual(lv_audit.PCI_COMMON_REGS[0x3A][:2], ("queue_reset", "pci.common.queue_reset"))
        self.assertEqual(lv_audit.PCI_COMMON_REGS[0x3C][0], "admin_queue_index")
        self.assertEqual(lv_audit.PCI_COMMON_REGS[0x3E][0], "admin_queue_num")
        self.assertEqual(lv_audit.MMIO_REGS[0x0C0][:2], ("QueueReset", "mmio.queue.reset_and_reenable"))
        # Offsets match the Lean transport model.
        pci = REPO_ROOT / "spec" / "LeanVirtio" / "Transport" / "Pci.lean"
        mmio = REPO_ROOT / "spec" / "LeanVirtio" / "Transport" / "Mmio.lean"
        if pci.is_file() and mmio.is_file():
            src = pci.read_text(encoding="utf-8")
            self.assertIn("def PCI_COMMON_Q_RESET : Nat := 0x3A", src)
            self.assertIn("def PCI_COMMON_ADMIN_Q_IDX : Nat := 0x3C", src)
            self.assertIn("def PCI_COMMON_ADMIN_Q_NUM : Nat := 0x3E", src)
            self.assertIn("def MMIO_REG_QUEUE_RESET : Nat := 0x0C0", mmio.read_text(encoding="utf-8"))

    def test_hardcoded_requirement_ids_resolve_in_ledger(self):
        """rev-simplicity M6: every requirement id lv_audit cites exists in the ledgers."""
        ledger = lv_audit.ledger_requirements()
        if not ledger:
            self.skipTest("traceability/ledgers/*.toml not available")
        ids: dict[str, str] = {}
        for off, (_n, rid, _c) in lv_audit.PCI_COMMON_REGS.items():
            ids[rid] = f"PCI_COMMON_REGS[{off:#x}]"
        for off, (_n, rid, _c) in lv_audit.MMIO_REGS.items():
            ids[rid] = f"MMIO_REGS[{off:#x}]"
        for name, table in (("PCI_ERR_REQ", lv_audit.PCI_ERR_REQ),
                            ("MMIO_ERR_REQ", lv_audit.MMIO_ERR_REQ)):
            for tag, rid in table.items():
                ids[rid] = f"{name}[{tag}]"
        for ring, table in lv_audit.INIT_ERR_REQ.items():
            for reason, rid in table.items():
                ids[rid] = f"INIT_ERR_REQ[{ring}][{reason}]"
        for transport, table in lv_audit.READ_VALUE_REQ.items():
            for reg, rid in table.items():
                if rid is not None:
                    ids[rid] = f"READ_VALUE_REQ[{transport}][{reg}]"
        for rid in _gate_requirements():
            ids.setdefault(rid, "lv_audit.py literal")
        self.assertGreater(len(ids), 30)
        for rid, where in sorted(ids.items()):
            with self.subTest(rid=rid):
                self.assertIn(rid, ledger, f"{where} cites unknown requirement {rid}")
        # Every literal also has a usable actor (tomllib-parsed ledger).
        self.assertEqual(lv_audit.ledger_actor("lifecycle.status.device_operational_and_needs_reset"),
                         "device")

    def test_import_is_side_effect_free_and_exports_shared_helpers(self):
        code = ("import sys; sys.path.insert(0, %r); import lv_audit as a; "
                "assert 'lv_explain' not in sys.modules; "
                "names = ['resolve_oracle', 'parse_verdict', 'notify_clause', "
                "'zero_len_standin_clause', 'NOTIFY_IRQ_REASONS', 'FAULT_POLICY_ZERO_LEN', "
                "'POLICY_ZERO_LEN_RULE', 'CLAUSE_EMPTY', 'OUTCOME_NAMES', 'OBLIGATION_NAMES', "
                "'VIRTIO_F_EVENT_IDX', 'CLAUSE_SPLIT_NOTIFY_NO_EVENT_IDX', "
                "'CLAUSE_SPLIT_NOTIFY_EVENT_IDX', 'CLAUSE_PACKED_NOTIFY', "
                "'RECORDER_INCOMPLETE_RULE', 'viewer_anchor', 'ledger_requirements']; "
                "missing = [n for n in names if not hasattr(a, n)]; "
                "assert not missing, missing; print('ok')") % str(AUDIT_DIR)
        cp = subprocess.run([sys.executable, "-B", "-c", code], capture_output=True, text=True,
                            timeout=60)
        self.assertEqual(cp.returncode, 0, cp.stderr)
        self.assertEqual(cp.stdout.strip(), "ok")
        self.assertEqual(lv_audit.notify_clause("split", True), 20)
        self.assertEqual(lv_audit.notify_clause("split", False), 19)
        self.assertEqual(lv_audit.notify_clause("packed", False), 35)
        self.assertEqual(lv_audit.notify_should_not_requirement("split", False),
                         "split.notify.dev_used_no_event_idx.should_not")
        self.assertEqual(lv_audit.notify_should_not_requirement("split", True),
                         "split.notify.dev_used_event_idx.should_not")
        self.assertEqual(lv_audit.notify_should_not_requirement("packed", False),
                         "packed.notify.event_suppression_protocol")
        self.assertEqual(lv_audit.SPURIOUS_NO_COMPLETION_RULE,
                         "queue.contract.spurious_irq_without_completion")

    def test_viewer_base_resolution(self):
        self.assertEqual(lv_audit.resolve_viewer_base("https://x.test/v/"), "https://x.test/v/")
        self.assertEqual(lv_audit.resolve_viewer_base("https://x.test/v/#old"), "https://x.test/v/")
        old = os.environ.get("LV_VIEWER_BASE")
        try:
            os.environ["LV_VIEWER_BASE"] = "https://env.test/"
            self.assertEqual(lv_audit.resolve_viewer_base(None), "https://env.test/")
            self.assertEqual(lv_audit.resolve_viewer_base(""), "")
        finally:
            if old is None:
                os.environ.pop("LV_VIEWER_BASE", None)
            else:
                os.environ["LV_VIEWER_BASE"] = old
        self.assertEqual(lv_audit.viewer_anchor({"requirement": "split.used.len_and_write_bounds"}),
                         "#req-split-used-len_and_write_bounds")
        self.assertIsNone(lv_audit.viewer_anchor({"requirement": None}))


# ---------------------------------------------------------------------------
# Queue-service gate: DRIVER_OK and queue enable / QueueReady (§3.1.1, §4.2.2.2)
# ---------------------------------------------------------------------------

def _mmio_base() -> list[dict]:
    return read_lines(EXAMPLES / "split_mmio_conformant.jsonl")


def _quiet(r: dict) -> dict:
    r = json.loads(json.dumps(r))
    if r["type"] == "split":
        r["avail_flags"], r["irq"] = 1, False
    return r


@needs_oracle
class QueueGateTests(_AuditCase):
    NOTIFY_OR_IRQ = ("0x050", "0x060", "0x064")

    def _quiet_trace(self, drop_ready=False):
        recs = [_quiet(r) for r in _mmio_base()
                if not (r["type"] == "reg" and r.get("off") in self.NOTIFY_OR_IRQ)]
        if drop_ready:
            recs = [r for r in recs if not (r["type"] == "reg" and r.get("off") == "0x044")]
        return recs

    def assert_gate(self, res, reason, requirement, lines):
        dev = [f for f in res["findings"] if f["actor"] == "device"]
        self.assertEqual([(f["line"], f["reason"]) for f in dev], [(ln, reason) for ln in lines],
                         res["findings"])
        for f in dev:
            self.assertEqual((f["severity"], f["layer"], f["requirement"], f["rule_id"]),
                             ("error", "queue", requirement, requirement))
            self.assertIn(lv_audit.ledger_actor(requirement), ("device", "invariant"))
        for f in res["findings"]:
            self.assertNotEqual(f["rule_id"], "split.layout.max_queue_size", f)

    def test_quiet_baseline_is_conformant(self):
        self._audit("quiet.jsonl", self._quiet_trace(), rc=0)

    def test_service_before_driver_ok(self):
        recs = self._quiet_trace()
        splits = [r for r in recs if r["type"] == "split"]
        rest = [r for r in recs if r["type"] != "split"]
        k = next(i for i, r in enumerate(rest)
                 if r["type"] == "reg" and r["dir"] == "w" and r["off"] == "0x070" and r["value"] == 15)
        _rc, res, _p = self._audit("early.jsonl", rest[:k] + splits + rest[k:], rc=1)
        self.assert_gate(res, "queue_service_before_driver_ok",
                         "lifecycle.status.device_operational_and_needs_reset", [k + 1, k + 2])
        self.assertIn("before DRIVER_OK", res["findings"][0]["message"])
        self.assertEqual(res["findings"][0]["device_status"], 11)

    def test_service_on_queue_never_made_ready(self):
        recs = self._quiet_trace(drop_ready=True)
        lines = [i + 1 for i, r in enumerate(recs) if r["type"] == "split"]
        _rc, res, _p = self._audit("never_ready.jsonl", recs, rc=1)
        self.assert_gate(res, "queue_service_while_disabled",
                         "mmio.queue.size_ready_and_post_enable_immutability", lines)
        self.assertIn("QueueReady is 0", res["findings"][0]["message"])

    def test_service_after_device_reset(self):
        recs = _mmio_base()
        late = dict(recs[31], irq=False)
        _rc, res, _p = self._audit("after_reset.jsonl", recs + [late], rc=1)
        self.assert_gate(res, "queue_service_before_driver_ok",
                         "lifecycle.status.device_operational_and_needs_reset", [len(recs) + 1])

    def test_service_on_unconfigured_queue(self):
        recs = _mmio_base()
        recs[0]["queues"].append({"index": 1, "max_size": 8})
        q1 = dict(recs[31], queue=1, irq=False)
        recs.insert(32, q1)
        _rc, res, _p = self._audit("q1.jsonl", recs, rc=1)
        self.assert_gate(res, "queue_service_while_disabled",
                         "mmio.queue.size_ready_and_post_enable_immutability", [33])

    def test_idle_record_before_driver_ok_is_not_a_finding(self):
        recs = self._quiet_trace()
        k = next(i for i, r in enumerate(recs)
                 if r["type"] == "reg" and r["dir"] == "w" and r["off"] == "0x070" and r["value"] == 15)
        recs.insert(k, {"type": "split", "queue": 0, "avail_idx": 0})
        self._audit("idle_early.jsonl", recs, rc=0)


# ---------------------------------------------------------------------------
# Evidence: recorder notes, missing descriptors / dirty / irq (TRACE_FORMAT.md section 7)
# ---------------------------------------------------------------------------

@needs_oracle
class EvidenceTests(_AuditCase):
    def test_recorder_notes_are_warnings(self):
        recs = _mmio_base()
        recs.insert(32, {"type": "note", "text": "lv-rec: snapshot capacity exceeded; some "
                                                  "buffers were not diffed"})
        recs.insert(33, {"type": "note", "text": "lv-rec: read_guest failed for a ring or descriptor"})
        _rc, res, p = self._audit("rec_notes.jsonl", recs, rc=1)
        self.assertEqual(res["verdict"], "violations")
        self.assertEqual([(f["line"], f["severity"], f["actor"], f["rule_id"], f["reason"])
                          for f in res["findings"]],
                         [(33, "warning", "recorder", "recorder.incomplete_trace", "recorder_note"),
                          (34, "warning", "recorder", "recorder.incomplete_trace", "recorder_note")])
        self.assertTrue(res["incomplete_evidence"])
        self.assertEqual(len(res["incomplete_notes"]), 2)
        self.assertIn("snapshot capacity exceeded", res["findings"][0]["message"])
        self.assertTrue(all(f in res["verdicts"] for f in res["findings"]))
        cp = run_cli("audit", str(p), "--oracle", str(ORACLE))
        self.assertEqual(cp.returncode, 1)
        self.assertIn("INCOMPLETE EVIDENCE", cp.stdout)
        self.assertNotIn("CONFORMANT", cp.stdout)
        out = self.tmp / "rec.sarif"
        run_cli("audit", str(p), "--format", "sarif", "--out", str(out), "--oracle", str(ORACLE))
        run = json.loads(out.read_text(encoding="utf-8"))["runs"][0]
        self.assertEqual([(r["ruleId"], r["level"]) for r in run["results"]],
                         [("recorder.incomplete_trace", "warning")] * 2)
        self.assertTrue(run["properties"]["incomplete_evidence"])

    def test_user_notes_are_context_only(self):
        recs = _mmio_base()
        recs.insert(1, {"type": "note", "text": "boot of guest #3"})
        _rc, res, _p = self._audit("user_note.jsonl", recs, rc=0)
        self.assertEqual(res["findings"], [])
        self.assertEqual(res["trace_notes"], [{"line": 2, "text": "boot of guest #3"}])
        self.assertFalse(res["incomplete_evidence"])

    def test_missing_descriptors_are_insufficient_evidence_not_device_errors(self):
        recs = _mmio_base()
        for r in recs:
            if r["type"] == "split":
                r.pop("descs")
                r.pop("avail_ring")
        _rc, res, _p = self._audit("no_descs.jsonl", recs, rc=1)
        self.assertFalse([f for f in res["findings"] if f["actor"] == "device"], res["findings"])
        ev = [f for f in res["findings"] if f["reason"] == "missing_descriptor_evidence"]
        self.assertEqual(len(ev), 1, res["findings"])          # once per queue, no cascade
        self.assertEqual((ev[0]["line"], ev[0]["actor"], ev[0]["severity"], ev[0]["rule_id"]),
                         (32, "recorder", "warning", "recorder.incomplete_trace"))
        self.assertEqual(ev[0]["missing"], ["descs", "avail_ring"])
        self.assertTrue(res["incomplete_evidence"])

    def test_descriptors_from_an_earlier_record_are_enough(self):
        """Async completion: buffers logged in one record, completed in a later one."""
        recs = _mmio_base()
        first = recs[31]
        early = dict(first, used=[], dirty=[], irq=False)
        late = {"type": "split", "queue": 0, "avail_idx": 1, "used": first["used"],
                "dirty": first["dirty"], "irq": True}
        recs[31:32] = [early, late]
        self._audit("async.jsonl", recs, rc=0)

    def test_missing_dirty_marks_confinement_unobserved(self):
        recs = _mmio_base()
        for r in recs:
            if r["type"] == "split":
                r.pop("dirty")
        _rc, res, _p = self._audit("no_dirty.jsonl", recs, rc=0)
        self.assertTrue(res["confinement_unobserved"])
        self.assertTrue(res["incomplete_evidence"])
        names = set(res["exercised"]["clause_names"])
        for c in lv_audit.CONFINEMENT_CLAUSE_NAMES:
            self.assertNotIn(c, names)
        q = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertTrue(all(v.get("confinement_unobserved") for v in q))
        # With `dirty`, the confinement clause is exercised (guards against a vacuous pass).
        _rc, full, _p = self._audit("with_dirty.jsonl", _mmio_base(), rc=0)
        self.assertFalse(full["confinement_unobserved"])
        self.assertIn("split.desc.no_write_readable", full["exercised"]["clause_names"])

    def test_transport_only_without_irq_events(self):
        recs = [r for r in _mmio_base() if r["type"] != "split"]
        _rc, res, _p = self._audit("no_irq.jsonl", recs, rc=1)
        self.assertFalse([f for f in res["findings"] if f["actor"] == "device"], res["findings"])
        ev = [f for f in res["findings"] if f["reason"] == "missing_irq_evidence"]
        self.assertTrue(ev, res["findings"])
        self.assertEqual(ev[0]["register"], "InterruptStatus")
        # With `dev used_irq` events the same transport-only trace conforms.
        recs2 = []
        for r in _mmio_base():
            if r["type"] == "split":
                recs2.append({"type": "dev", "event": "used_irq", "queue": 0})
            else:
                recs2.append(r)
        self._audit("used_irq.jsonl", recs2, rc=0)


# ---------------------------------------------------------------------------
# VIRTIO_F_RING_RESET / SUSPEND, MSI-X NO_VECTOR
# ---------------------------------------------------------------------------

def _pci_common(d: str, off: int, width: int, value=None) -> dict:
    rec = {"type": "reg", "dir": d, "space": "common", "off": hex(off), "width": width}
    if value is not None:
        rec["value"] = value
    return rec


@needs_oracle
class RingResetTests(_AuditCase):
    RING_RESET = 1 << 40

    def _trace(self, done=True, in_progress_read=1):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")[:49]
        recs[0]["device_features"] = hex(0x120000000 | self.RING_RESET)
        recs[9]["value"] = "0x101"                   # device_feature word 1: VERSION_1 | RING_RESET
        recs[13]["value"] = "0x101"                  # driver accepts RING_RESET
        tail = [_pci_common("w", 0x16, 2, 0), _pci_common("w", 0x3A, 2, 1),
                _pci_common("r", 0x3A, 2, in_progress_read)]
        if done:
            tail.append({"type": "dev", "event": "queue_reset_done", "queue": 0})
            tail += [_pci_common("r", 0x3A, 2, 0), _pci_common("r", 0x1C, 2, 0)]
        tail += [_pci_common("w", 0x18, 2, 8), _pci_common("w", 0x20, 4, "0x1000"),
                 _pci_common("w", 0x24, 4, 0), _pci_common("w", 0x28, 4, "0x2000"),
                 _pci_common("w", 0x2C, 4, 0), _pci_common("w", 0x30, 4, "0x3000"),
                 _pci_common("w", 0x34, 4, 0), _pci_common("w", 0x1C, 2, 1),
                 {"type": "reg", "dir": "w", "space": "notify", "off": 0, "width": 2, "value": 0},
                 {"type": "split", "queue": 0, "avail_idx": 1, "used_event": 0,
                  "descs": [{"idx": 0, "addr": "0x10000", "len": 256, "flags": 2}],
                  "avail_ring": [{"slot": 0, "head": 0}], "used": [{"id": 0, "len": 64}],
                  "dirty": [["0x10000", 64]], "irq": True}]
        return recs + tail

    def test_queue_reset_reopens_the_session(self):
        recs = self._trace()
        _rc, res, _p = self._audit("qreset.jsonl", recs, rc=0)
        queue = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertEqual([v["outcome"] for v in queue], [0, 0])
        # A fresh session (new SESSION_INIT) serviced the re-enabled queue from avail idx 1.
        self.assertNotEqual(queue[0]["oracle"]["request"].split()[1],
                            queue[1]["oracle"]["request"].split()[1])
        self.assertIn("pci.common.queue_reset", res["exercised"]["requirements"])

    def test_reset_without_completion_event(self):
        recs = self._trace(done=False)
        _rc, res, _p = self._audit("qreset_nodone.jsonl", recs, rc=1)
        gate = [f for f in res["findings"] if f["reason"] == "queue_service_while_disabled"]
        self.assertEqual(len(gate), 1, res["findings"])
        self.assertIn("queue reset is in progress", gate[0]["message"])

    def test_queue_reset_read_value_is_checked(self):
        recs = self._trace(in_progress_read=0)       # reads 0 before the reset completed
        _rc, res, _p = self._audit("qreset_read.jsonl", recs, rc=1)
        f = [f for f in res["findings"] if f["reason"] == "read_value_mismatch"]
        self.assertEqual([(x["register"], x["expected"], x["observed"], x["requirement"]) for x in f],
                         [("queue_reset", 1, 0, "pci.common.queue_reset")])

    def test_completion_without_request_is_a_device_error(self):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs.insert(48, {"type": "dev", "event": "queue_reset_done", "queue": 0})
        _rc, res, _p = self._audit("cqr_spurious.jsonl", recs, rc=1)
        self.assertEqual(len(res["findings"]), 1, res["findings"])
        f = res["findings"][0]
        self.assertEqual((f.get("step"), f["actor"], f["severity"]), ("CQR:0", "device", "error"))

    def test_suspend_done_without_request_is_a_device_error(self):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs.insert(46, {"type": "dev", "event": "suspend_done"})
        _rc, res, _p = self._audit("cs_spurious.jsonl", recs, rc=1)
        f = [f for f in res["findings"] if f.get("step") == "CS:1"]
        self.assertEqual(len(f), 1, res["findings"])
        self.assertEqual((f[0]["actor"], f[0]["requirement"]),
                         ("device", "lifecycle.suspend.device_completion_or_needs_reset"))


@needs_oracle
class MsixNoVectorTests(_AuditCase):
    def test_no_vector_readback_is_a_note(self):
        for line in (18, 23):                       # config_msix_vector, queue_msix_vector
            with self.subTest(line=line):
                recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
                recs[line - 1]["value"] = "0xffff"
                _rc, res, _p = self._audit(f"novec{line}.jsonl", recs, rc=0)
                self.assertEqual(len(res["findings"]), 1, res["findings"])
                f = res["findings"][0]
                self.assertEqual((f["line"], f["severity"], f["reason"], f["requirement"]),
                                 (line, "note", "msix_vector_mapping_failed",
                                  "pci.msix.vector_mapping_and_delivery"))
                self.assertIn("NO_VECTOR", f["message"])

    def test_other_wrong_vector_is_still_an_error(self):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs[17]["value"] = 2
        _rc, res, _p = self._audit("wrongvec.jsonl", recs, rc=1)
        self.assertEqual([f["reason"] for f in res["findings"]], ["read_value_mismatch"])


# ---------------------------------------------------------------------------
# Output: --viewer-base, SARIF helpUri, folded citations, oracle obligation tags
# ---------------------------------------------------------------------------

@needs_oracle
class OutputPolishTests(_AuditCase):
    BASE = "https://viewer.example.test/book/"

    def test_viewer_base_links_and_sarif_help_uri(self):
        anchor = "#req-split-used-len_and_write_bounds"
        cp = run_cli("audit", str(EXAMPLES / NEGATIVE), "--oracle", str(ORACLE),
                     "--viewer-base", self.BASE)
        self.assertEqual(cp.returncode, 1, cp.stderr)
        self.assertIn(f"    viewer: {self.BASE}{anchor}", cp.stdout)
        cp = run_cli("audit", str(EXAMPLES / NEGATIVE), "--oracle", str(ORACLE),
                     env_extra={"LV_VIEWER_BASE": self.BASE})
        self.assertIn(f"{self.BASE}{anchor}", cp.stdout)
        out = self.tmp / "r.sarif"
        cp = run_cli("audit", str(EXAMPLES / NEGATIVE), "--format", "sarif", "--out", str(out),
                     "--oracle", str(ORACLE), "--viewer-base", self.BASE)
        rules = json.loads(out.read_text(encoding="utf-8"))["runs"][0]["tool"]["driver"]["rules"]
        self.assertEqual(rules[0]["helpUri"], self.BASE + anchor)
        # Without a base there is no helpUri and no bare link in the plain text report.
        cp = run_cli("audit", str(EXAMPLES / NEGATIVE), "--format", "sarif", "--oracle", str(ORACLE),
                     env_extra={"LV_VIEWER_BASE": ""})
        rules = json.loads(cp.stdout)["runs"][0]["tool"]["driver"]["rules"]
        self.assertNotIn("helpUri", rules[0])

    def test_repeated_citations_are_folded(self):
        recs = _mmio_base()
        recs[31]["dirty"] = [["0x9000", 4]]
        recs[35]["dirty"] = [["0x9000", 4]]
        p = write_trace(self.tmp, "dirty2.jsonl", recs)
        cp = run_cli("audit", str(p), "--explain", "--oracle", str(ORACLE),
                     env_extra={"LV_VIEWER_BASE": ""})
        self.assertEqual(cp.returncode, 1, cp.stderr)
        if "OASIS" not in cp.stdout and "viewer:" not in cp.stdout:
            self.skipTest("explain citations unavailable")
        self.assertEqual(cp.stdout.count("viewer:"), 1, cp.stdout)
        self.assertIn("(same OASIS citation as line 32 above)", cp.stdout)

    def test_must_not_obligation_is_shown_next_to_should_not_wording(self):
        # Zero-progress spurious_must_not_irq is an oracle contract, not an OASIS sentence.
        recs = read_lines(EXAMPLES / "packed_conformant.jsonl")
        recs[5]["irq"] = True
        p = write_trace(self.tmp, "spur.jsonl", recs)
        cp = run_cli("audit", str(p), "--explain", "--oracle", str(ORACLE))
        self.assertEqual(cp.returncode, 1, cp.stderr)
        self.assertIn(f"[{lv_audit.SPURIOUS_NO_COMPLETION_RULE}]", cp.stdout)
        quotes = [ln for ln in cp.stdout.splitlines() if ln.strip().startswith("OASIS")]
        self.assertEqual(quotes, [], cp.stdout)
        self.assertNotIn("(oracle: MUST_NOT)", cp.stdout)
        # Direct helper behavior stays intact for genuinely stronger oracle obligations.
        self.assertEqual(lv_audit._obligation_tag({"obligation": "must_not"}, "SHOULD NOT x"),
                         " (oracle: MUST_NOT)")
        self.assertEqual(lv_audit._obligation_tag({"obligation": "must_not"}, "MUST NOT x"), "")
        self.assertEqual(lv_audit._obligation_tag({"obligation": "may"}, "x"), "")


# ---------------------------------------------------------------------------
# Regression tests for C-08..C-13 and W1..W6
# ---------------------------------------------------------------------------

SUSPEND_FEAT = 1 << 43
IN_ORDER_FEAT = 1 << 35
PACKED_FEAT = 1 << 34
VERSION_1_FEAT = 1 << 32


class RegressionValidationAndHardeningTests(unittest.TestCase):
    """Oracle-free regressions: C-13a/c/d, W5, W6/S1, symbol exports."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def _hdr(self, **kw):
        h = {"type": "header", "format": "lv-trace-v1", "transport": "mmio",
             "device_features": "0x100000000", "ram": [[0, "0x100000"]],
             "queues": [{"index": 0, "max_size": 8}]}
        h.update(kw)
        return h

    def assert_invalid(self, records, needle=None):
        p = write_trace(self.tmp, "bad.jsonl", records)
        cp = run_cli("validate", str(p))
        self.assertEqual(cp.returncode, 2, cp.stdout + cp.stderr)
        if needle:
            self.assertIn(needle, cp.stderr)

    def test_c13_trailing_newline_and_whitespace_rejected(self):
        for bad in ("16\n", " 16", "16 ", "0x10\n", "\t16", "16\r"):
            self.assertIsNone(lv_audit.parse_int(bad), repr(bad))
        self.assert_invalid(
            [self._hdr(), {"type": "dev", "event": "config_change", "off": 0, "data": "0100\n"}],
            "hex")
        # Oracle.ask rejects \r before touching subprocess pipes.
        fake = object.__new__(lv_audit.Oracle)
        with self.assertRaises(lv_audit.OracleError):
            fake.ask("CLAUSE_CATALOG\r")

    def test_c13_u64_range_boundaries_rejected(self):
        u64_hex = hex(1 << 64)
        self.assert_invalid([self._hdr(ram=[[u64_hex, 0]])], "range base")
        self.assert_invalid([self._hdr(ram=[[0, u64_hex]])], "range len")
        self.assert_invalid(
            [self._hdr(mmio={"device_id": 1, "shm_regions": [[0, u64_hex]]})], "range len")

    def test_c13_contradictory_header_split_layout_and_packed_feature_rejected(self):
        h = self._hdr(
            device_features=hex(VERSION_1_FEAT | PACKED_FEAT),
            driver_features=hex(VERSION_1_FEAT | PACKED_FEAT),
            queues=[{"index": 0, "max_size": 8, "size": 8, "desc": "0x1000",
                     "driver": "0x2000", "device": "0x3000", "layout": "split"}],
        )
        self.assert_invalid([h], "contradicts")

    def test_w5_nested_keys_dev_keys_bools_notes_and_json_constants(self):
        h = self._hdr()
        # Nested objects disallow ts, seq, and x_* extension keys.
        self.assert_invalid([self._hdr(queues=[{"index": 0, "max_size": 8, "ts": 1}])],
                            "unknown field 'ts'")
        self.assert_invalid([self._hdr(queues=[{"index": 0, "max_size": 8, "x_foo": 1}])],
                            "unknown field 'x_foo'")
        self.assert_invalid([self._hdr(policy={"strict_oasis": True, "seq": 1})],
                            "unknown field 'seq'")
        self.assert_invalid(
            [h, {"type": "split", "queue": 0, "avail_idx": 1,
                 "used": [{"id": 0, "len": 0, "x_tag": 1}]}], "unknown field 'x_tag'")
        # Strict per-event keys for `dev`.
        self.assert_invalid([h, {"type": "dev", "event": "needs_reset", "queue": 0}],
                            "unknown field 'queue'")
        self.assert_invalid([h, {"type": "dev", "event": "used_irq", "queue": 0, "off": 0}],
                            "unknown field 'off'")
        self.assert_invalid([h, {"type": "dev", "event": "suspend_done", "queue": 0}],
                            "unknown field 'queue'")
        self.assert_invalid([h, {"type": "dev", "event": "config_change", "off": 0,
                                 "data": "01", "queue": 0}], "unknown field 'queue'")
        # dev.ok requires strict boolean (not 0/1, not floats); flags reject floats.
        for bad_ok in (1, 0, 1.0, 0.0, "true"):
            self.assert_invalid([h, {"type": "dev", "event": "suspend_done", "ok": bad_ok}],
                                "boolean")
        self.assert_invalid([h, {"type": "split", "queue": 0, "avail_idx": 0, "irq": 1.0}],
                            "boolean")
        self.assert_invalid([h, {"type": "split", "queue": 0, "avail_idx": 0, "irq": 0.0}],
                            "boolean")
        # note.text must be a string.
        self.assert_invalid([h, {"type": "note", "text": 123}], "must be a string")
        self.assert_invalid([h, {"type": "note", "text": {"k": "v"}}], "must be a string")
        # Non-standard JSON constants (NaN / Infinity) rejected.
        for const in ("NaN", "Infinity", "-Infinity"):
            p = write_trace(self.tmp, f"{const}.jsonl",
                            [json.dumps(h), f'{{"type": "note", "text": "x", "ts": {const}}}'])
            cp = run_cli("validate", str(p))
            self.assertEqual(cp.returncode, 2, const)
            self.assertIn("non-standard JSON constant", cp.stderr)
        # Schema enforces pos_uint for size and slots, and isr width=1.
        schema = json.loads((AUDIT_DIR / "lv-trace-v1.schema.json").read_text(encoding="utf-8"))
        self.assertIn("pos_uint", schema["$defs"])
        q_props = schema["$defs"]["header"]["properties"]["queues"]["items"]["properties"]
        self.assertEqual(q_props["size"]["$ref"], "#/$defs/pos_uint")
        u_props = schema["$defs"]["packed"]["properties"]["used"]["items"]["properties"]
        self.assertEqual(u_props["slots"]["$ref"], "#/$defs/pos_uint")
        isr_rule = next(r for r in schema["$defs"]["reg"]["allOf"]
                        if r["if"]["properties"].get("space", {}).get("const") == "isr")
        self.assertIn("width", isr_rule["then"]["properties"])

    def test_w6_viewer_base_validation_and_cli_exit_2(self):
        for good, want in (
            ("", ""),
            ("https://google.github.io/lean-virtio/", "https://google.github.io/lean-virtio/"),
            ("http://127.0.0.1:8080/book/#sec", "http://127.0.0.1:8080/book/"),
            ("viewer/", "viewer/"),
            ("./viewer/index.html", "./viewer/index.html"),
            ("/lean-virtio/", "/lean-virtio/"),
        ):
            self.assertEqual(lv_audit.resolve_viewer_base(good), want)
        for bad in (
            "javascript:alert(1)",
            "data:text/html,hi",
            "file:///etc/passwd",
            "ftp://example.test/v/",
            "//evil.test/v/",
            "https://",
            "https://x.test/with space",
            "https://x.test/nl\n",
            "https://x.test/ctrl\x07",
            "https://x.test/break)",
            "#only-fragment",
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    lv_audit.resolve_viewer_base(bad)
        p = write_trace(self.tmp, "t.jsonl", [self._hdr()])
        cp = run_cli("audit", str(p), "--viewer-base", "javascript:alert(1)")
        self.assertEqual(cp.returncode, 2, cp.stdout + cp.stderr)
        self.assertNotIn("Traceback", cp.stderr)

    def test_w6_parse_verdict_rejects_negative_and_non_ascii_and_standin_custom_root(self):
        base = ("VERDICT outcome=0 needs_reset=0 fault=0 obligation=0 err=0 "
                "clauses=1,2,3,4 used_id=0 used_len=0 writable_cap=0 reason=ok")
        for bad in (
            base.replace("outcome=0", "outcome=-1"),
            base.replace("clauses=1,2,3,4", "clauses=-1,2,3,4"),
            base.replace("outcome=0", "outcome=\u0663"),
            base.replace("used_len=0", "used_len=+1"),
        ):
            with self.assertRaises(lv_audit.OracleError):
                lv_audit.parse_verdict(bad)
        # zero_len_standin_clause supports optional repo_root.
        fake_root = self.tmp / "custom_repo"
        lean = fake_root / "LeanVirtio" / "Oracle" / "Virtqueue" / "Session.lean"
        lean.parent.mkdir(parents=True)
        lean.write_text(
            "if fSub == 20 then 12 else splitFaultClauseId\n"
            "if fSub == 20 then 34 else packedFaultClauseId\n",
            encoding="utf-8",
        )
        self.assertEqual(lv_audit.zero_len_standin_clause("split", repo_root=fake_root), 12)
        self.assertEqual(lv_audit.zero_len_standin_clause("packed", repo_root=fake_root), 34)
        self.assertEqual(lv_audit.CLAUSE_SPLIT_NOTIFY, lv_audit.CLAUSE_SPLIT_NOTIFY_NO_EVENT_IDX)


@needs_oracle
class RegressionAuditTests(_AuditCase):
    """Oracle-backed regressions for C-08..C-13 and W1..W6."""

    def _pci_suspend_prefix(self) -> list[dict]:
        """PCI bring-up with VIRTIO_F_SUSPEND + VIRTIO_F_EVENT_IDX negotiated and Q0 enabled."""
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")[:47]
        feat = 0x120000000 | SUSPEND_FEAT
        recs[0]["device_features"] = hex(feat)
        recs[9]["value"] = hex(feat >> 32)   # device_feature w1
        recs[13]["value"] = hex(feat >> 32)  # driver_feature w1
        return recs

    def test_pci_generation(self):
        def gen(value):
            return _pci_common("r", 0x15, 1, value)

        def data(value):
            return {"type": "reg", "dir": "r", "space": "device", "off": 0, "width": 4, "value": value}

        change = {"type": "dev", "event": "config_change", "off": 0, "data": "01000000"}
        prefix = self._pci_suspend_prefix() + [gen(5), data(0)]
        reset = _pci_common("w", 0x14, 1, 0)
        self._audit("reset.jsonl", prefix + [change, data(1), reset, gen(5), reset, gen(6)], rc=0)
        suspend = _pci_common("w", 0x14, 1, 0x1F)
        deferred = [suspend, {"type": "dev", "event": "suspend_done", "ok": True},
                    change, data(0), gen(5), suspend,
                    {"type": "dev", "event": "resume_done", "ok": True}]
        for name, updates in (("eager", [change, gen(6)]), ("lazy", [change, gen(5)]),
                              ("suspended", deferred)):
            with self.subTest(name):
                trace = prefix + updates + [data(1)]
                _, ok, _ = self._audit("ok.jsonl", trace + [gen(6)], rc=0)
                self.assertIn("config.generation.device_bump_on_change", ok["exercised"]["requirements"])
                _, bad, _ = self._audit("stale.jsonl", trace + [gen(5)], rc=1)
                finding, = bad["findings"]
                self.assertEqual((finding["reason"], finding["line"], finding["observed"]),
                                 ("config_generation_not_changed", len(trace) + 1, 5))

    def test_mmio_generation(self):
        recs = read_lines(EXAMPLES / "split_mmio_conformant.jsonl")[:-2]  # before reset
        change = {"type": "dev", "event": "config_change", "off": 0, "data": "01000000"}
        recs += [_mmio(0xFC, 3), _mmio(0x100, 0), change, _mmio(0x100, 1)]
        _, bad, _ = self._audit("stale.jsonl", recs + [_mmio(0xFC, 3)], rc=1)
        finding, = bad["findings"]
        self.assertEqual((finding["reason"], finding["register"]),
                         ("config_generation_not_changed", "ConfigGeneration"))
        self._audit("ok.jsonl", recs + [_mmio(0xFC, 4)], rc=0)

    def test_c08_missing_version_1_with_amb21_still_errors(self):
        # PCI: BIT42 without VIRTIO_F_VERSION_1 MUST fail (not conformant!).
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs[0]["device_features"] = hex(0x20000000 | BIT42)
        recs[9]["value"] = hex(BIT42 >> 32)
        _rc, res, _p = self._audit("c08_pci_amb_nov1.jsonl", recs, rc=1)
        reasons = {f["reason"]: f for f in res["findings"]}
        self.assertIn("device_offered_ambiguous_features", reasons)
        self.assertEqual(reasons["device_offered_ambiguous_features"]["severity"], "note")
        self.assertIn("device_offer_missing_version_1", reasons)
        self.assertEqual(reasons["device_offer_missing_version_1"]["severity"], "error")
        self.assertEqual(reasons["device_offer_missing_version_1"]["requirement"],
                         "lifecycle.features.version_1_required")
        # PCI: hard invalid BIT31 without VIRTIO_F_VERSION_1 reports BOTH.
        recs2 = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs2[0]["device_features"] = hex(0x20000000 | BIT31)
        recs2[7]["value"] = hex(0x20000000 | BIT31)
        recs2[9]["value"] = 0
        _rc, res2, _p = self._audit("c08_pci_hard_nov1.jsonl", recs2, rc=1)
        r2 = [f["reason"] for f in res2["findings"]]
        self.assertIn("device_offered_invalid_features", r2)
        self.assertIn("device_offer_missing_version_1", r2)

    def test_c09_needs_reset_and_failed_block_active_queue_service(self):
        # After `dev needs_reset` (status 0x4f): active service is rejected as device error.
        recs = _mmio_base()[:31] + [
            {"type": "dev", "event": "needs_reset"},
            dict(_mmio_base()[31], irq=False),
        ]
        _rc, res, _p = self._audit("c09_nr.jsonl", recs, rc=1)
        self.assertEqual([(f["reason"], f["actor"], f["severity"]) for f in res["findings"]],
                         [("queue_service_after_needs_reset", "device", "error")])
        self.assertEqual(res["findings"][0]["device_status"], 0x4F)
        # After driver writes FAILED (0x8f): active service is rejected as device error.
        recs2 = _mmio_base()[:30] + [
            _mmio(0x70, 0x8F, "w"),
            dict(_mmio_base()[31], irq=False),
        ]
        _rc, res2, _p = self._audit("c09_failed.jsonl", recs2, rc=1)
        self.assertEqual([(f["reason"], f["actor"], f["severity"]) for f in res2["findings"]],
                         [("queue_service_after_failed", "device", "error")])
        self.assertEqual(res2["findings"][0]["device_status"], 0x8F)

    def test_c09_suspending_drain_allowed_and_new_consume_or_suspended_or_resuming_blocked(self):
        prefix = self._pci_suspend_prefix()
        # Step 1 (live): buffer 0 made available, not completed yet.
        live_avail = {
            "type": "split", "queue": 0, "avail_flags": 0, "avail_idx": 1, "used_event": 0,
            "descs": [{"idx": 0, "addr": "0x10000", "len": 256, "flags": 2, "next": 0}],
            "avail_ring": [{"slot": 0, "head": 0}], "used": [], "dirty": [], "irq": False,
        }
        # Drain step while suspending (0x1f): completes in-flight buffer 0 without reading new descs.
        drain_ok = {
            "type": "split", "queue": 0, "avail_flags": 0, "avail_idx": 1, "used_event": 0,
            "used": [{"id": 0, "len": 64}], "dirty": [["0x10000", 64]], "irq": True,
        }
        # Resume and service buffer 1 cleanly (proves C-10 session cursor survived too!).
        after_resume = {
            "type": "split", "queue": 0, "avail_flags": 0, "avail_idx": 2, "used_event": 5,
            "descs": [{"idx": 1, "addr": "0x11000", "len": 256, "flags": 2, "next": 0}],
            "avail_ring": [{"slot": 1, "head": 1}],
            "used": [{"id": 1, "len": 32}], "dirty": [["0x11000", 32]], "irq": False,
        }
        ok_trace = prefix + [
            {"type": "reg", "dir": "w", "space": "notify", "off": 0, "width": 2, "value": 0},
            live_avail,
            _pci_common("w", 0x14, 1, 0x1F),   # driver requests suspend -> STATUS_SUSPENDING
            drain_ok,                          # valid §3.4.2 in-flight drain
            {"type": "dev", "event": "suspend_done", "ok": True},
            _pci_common("r", 0x14, 1, 0x1B),   # STATUS_SUSPENDED
            {"type": "split", "queue": 0, "avail_idx": 1},  # idle while suspended (C-10)
            _pci_common("w", 0x14, 1, 0x1F),   # driver requests resume -> resuming
            {"type": "dev", "event": "resume_done", "ok": True},
            _pci_common("r", 0x14, 1, 0x0F),   # live again
            {"type": "reg", "dir": "w", "space": "notify", "off": 0, "width": 2, "value": 0},
            after_resume,
        ]
        _rc, res, _p = self._audit("c09_drain_ok.jsonl", ok_trace, rc=0)
        q_verdicts = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertEqual(len(q_verdicts), 3)
        # Same session ID across suspend/idle/resume (C-10)!
        sids = {v["oracle"]["request"].split()[1] for v in q_verdicts}
        self.assertEqual(len(sids), 1)

        # Consuming a NEW buffer while suspending (0x0f -> 0x1f) MUST fail.
        consume_while_suspending = prefix + [
            _pci_common("w", 0x14, 1, 0x1F),
            live_avail,
        ]
        _rc, res2, _p = self._audit("c09_suspending_consume.jsonl", consume_while_suspending, rc=1)
        self.assertEqual([(f["reason"], f["requirement"]) for f in res2["findings"]],
                         [("queue_service_while_suspending",
                           "lifecycle.suspend.device_drain_before_suspended")])

        # Active drain-shaped service while fully SUSPENDED (0x1b) MUST fail.
        while_suspended = prefix + [
            live_avail,
            _pci_common("w", 0x14, 1, 0x1F),
            {"type": "dev", "event": "suspend_done", "ok": True},
            dict(drain_ok, irq=False),
        ]
        _rc, res3, _p = self._audit("c09_suspended_active.jsonl", while_suspended, rc=1)
        self.assertEqual([(f["reason"], f["requirement"]) for f in res3["findings"]],
                         [("queue_service_while_suspended",
                           "lifecycle.suspend.device_quiescence_and_deferred_config_irq")])

        # Active service while RESUMING (0x1b -> 0x1f, before resume_done) MUST fail.
        while_resuming = prefix + [
            live_avail,
            _pci_common("w", 0x14, 1, 0x1F),
            {"type": "dev", "event": "suspend_done", "ok": True},
            _pci_common("w", 0x14, 1, 0x1F),
            dict(drain_ok, irq=False),
        ]
        _rc, res4, _p = self._audit("c09_resuming_active.jsonl", while_resuming, rc=1)
        self.assertEqual([(f["reason"], f["requirement"]) for f in res4["findings"]],
                         [("queue_service_while_resuming",
                           "lifecycle.suspend.device_quiescence_and_deferred_config_irq")])

    def test_c10_mmio_queue_ready_zero_idle_preserves_session_cursor(self):
        recs = _mmio_base()
        # Post-DRIVER_OK QueueReady=1 requires VIRTIO_F_RING_RESET (bit 40) in Mmio.lean;
        # QueueReady=0 pauses execution without resetting cursors (unlike QueueReset=1).
        ring_reset = 1 << 40
        recs[0]["device_features"] = hex(VERSION_1_FEAT | ring_reset)
        recs[10]["value"] = hex(1 | (ring_reset >> 32))   # DeviceFeatures word 1
        recs[14]["value"] = hex(1 | (ring_reset >> 32))   # DriverFeatures word 1
        # Between step 1 (line 32) and step 2 (line 36): pause via QueueReady=0, emit idle,
        # re-enable via QueueReady=1 (with unchanged ring config).
        pause = [
            _mmio(0x30, 0, "w"),
            _mmio(0x44, 0, "w"),
            {"type": "split", "queue": 0, "avail_idx": 1},
            _mmio(0x44, 1, "w"),
        ]
        recs[34:34] = pause
        _rc, res, _p = self._audit("c10_mmio_pause.jsonl", recs, rc=0)
        q_verdicts = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertEqual(len(q_verdicts), 2)
        self.assertEqual(q_verdicts[0]["oracle"]["request"].split()[1],
                         q_verdicts[1]["oracle"]["request"].split()[1])

    def test_c11_in_order_and_packed_slots_are_device_errors(self):
        # Split VIRTIO_F_IN_ORDER violation: complete id=1 before id=0.
        split_hdr = {
            "type": "header", "format": "lv-trace-v1", "transport": "pci",
            "device_features": hex(VERSION_1_FEAT | IN_ORDER_FEAT),
            "driver_features": hex(VERSION_1_FEAT | IN_ORDER_FEAT),
            "ram": [["0x0", "0x100000"]],
            "queues": [{"index": 0, "max_size": 8, "size": 8, "desc": "0x1000",
                        "driver": "0x2000", "device": "0x3000", "layout": "split"}],
        }
        split_step = {
            "type": "split", "queue": 0, "avail_flags": 0, "avail_idx": 2,
            "descs": [
                {"idx": 0, "addr": "0x4000", "len": 64, "flags": 2, "next": 0},
                {"idx": 1, "addr": "0x5000", "len": 64, "flags": 2, "next": 0},
            ],
            "avail_ring": [{"slot": 0, "head": 0}, {"slot": 1, "head": 1}],
            "used": [{"id": 1, "len": 16}, {"id": 0, "len": 16}],
            "dirty": [["0x5000", 16], ["0x4000", 16]], "irq": True,
        }
        _rc, res, _p = self._audit("c11_split_inorder.jsonl", [split_hdr, split_step], rc=1)
        self.assertEqual(len(res["findings"]), 1, res["findings"])
        f = res["findings"][0]
        self.assertEqual((f["reason"], f["actor"], f["severity"]),
                         ("in_order_violation", "device", "error"))
        self.assertIn("VIRTIO_F_IN_ORDER", f["message"])

        # Packed used[].slots mismatch -> invalid_completion_id as device error.
        packed = read_lines(EXAMPLES / "packed_conformant.jsonl")[:4]
        packed[3]["used"] = [{"id": 1, "len": 48, "slots": 1}]  # 2-desc chain, reported 1 slot
        _rc, res2, _p = self._audit("c11_packed_slots.jsonl", packed, rc=1)
        self.assertEqual(len(res2["findings"]), 1, res2["findings"])
        f2 = res2["findings"][0]
        self.assertEqual((f2["reason"], f2["actor"], f2["severity"]),
                         ("invalid_completion_id", "device", "error"))
        self.assertEqual(f2["requirement"], "packed.ring.processing_and_completion_order")
        self.assertIn("used[].slots", f2["message"])

    def test_c12_empty_descs_catches_fabricated_completion(self):
        # Split with explicit empty descs & avail_ring + fabricated completion.
        recs = _mmio_base()[:31] + [{
            "type": "split", "queue": 0, "avail_flags": 0, "avail_idx": 0,
            "descs": [], "avail_ring": [],
            "used": [{"id": 0, "len": 16}], "dirty": [], "irq": True,
        }]
        _rc, res, _p = self._audit("c12_split_fab.jsonl", recs, rc=1)
        self.assertFalse(res["incomplete_evidence"])
        self.assertEqual([(f["reason"], f["actor"], f["severity"]) for f in res["findings"]],
                         [("unpopped_or_dup_used_id", "device", "error")])
        # Packed with explicit empty descs + fabricated completion.
        packed = [read_lines(EXAMPLES / "packed_conformant.jsonl")[0], {
            "type": "packed", "queue": 0, "event_off_wrap": 0, "event_flags": 0,
            "descs": [], "used": [{"id": 0, "len": 16}], "dirty": [], "irq": True,
        }]
        _rc, res2, _p = self._audit("c12_packed_fab.jsonl", packed, rc=1)
        self.assertFalse(res2["incomplete_evidence"])
        self.assertEqual([(f["reason"], f["actor"], f["severity"]) for f in res2["findings"]],
                         [("unpopped_or_dup_used_id", "device", "error")])

    def test_c13_pci_8byte_notify_and_contradictory_negotiated_split_layout(self):
        # PCI 8-byte notify write with value >= 2^32 reports NOTIFY_WIDTH_MISMATCH (no crash).
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs.insert(46, {"type": "reg", "dir": "w", "space": "notify", "off": 0,
                         "width": 8, "value": "0x100000000"})
        p = write_trace(self.tmp, "c13_notify8.jsonl", recs)
        self.assertEqual(run_cli("validate", str(p)).returncode, 0)
        _rc, res, _p = self._audit("c13_notify8_a.jsonl", recs, rc=1)
        self.assertEqual([(f["tag"], f["actor"], f["severity"], f["requirement"])
                          for f in res["findings"]],
                         [("E:NOTIFY_WIDTH_MISMATCH", "driver", "warning",
                           "pci.notify.width_and_payload_data")])
        # Transport negotiates VIRTIO_F_RING_PACKED while header fixes layout="split" -> exit 2.
        recs2 = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")[:48]
        feat = 0x120000000 | PACKED_FEAT
        recs2[0]["device_features"] = hex(feat)
        recs2[0]["queues"][0]["layout"] = "split"
        recs2[9]["value"] = hex(feat >> 32)
        recs2[13]["value"] = hex(feat >> 32)
        p2 = write_trace(self.tmp, "c13_split_vs_packed.jsonl", recs2)
        out2 = self.tmp / "c13_split_vs_packed.json"
        cp2 = run_cli("audit", str(p2), "--format", "json", "--out", str(out2),
                      "--oracle", str(ORACLE))
        self.assertEqual(cp2.returncode, 2, cp2.stderr)
        err_doc = json.loads(out2.read_text(encoding="utf-8"))
        self.assertEqual(err_doc["verdict"], "error")
        self.assertIn("contradicts negotiated VIRTIO_F_RING_PACKED", err_doc["error"])

    def test_w1_invalid_width_status_zero_does_not_wipe_live_session(self):
        recs = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        # Between step 1 (line 48) and step 2 (line 51): bogus 2-byte status=0 write.
        recs.insert(49, {"type": "reg", "dir": "w", "space": "common", "off": "0x14",
                         "width": 2, "value": 0})
        _rc, res, _p = self._audit("w1_bad_status_w.jsonl", recs, rc=1)
        self.assertEqual(len(res["findings"]), 1, res["findings"])
        self.assertEqual(res["findings"][0]["tag"], "E:INVALID_ACCESS")
        q_verdicts = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertEqual([v["outcome"] for v in q_verdicts], [0, 0])
        self.assertEqual(q_verdicts[0]["oracle"]["request"].split()[1],
                         q_verdicts[1]["oracle"]["request"].split()[1])

    def test_w2_header_driver_features_masked_with_reg_addrs_and_amb21_readback(self):
        # W2a: header.driver_features has unoffered bit 29, queue addrs come from regs.
        recs = _mmio_base()
        recs[0]["driver_features"] = "0x120000000"  # no queues[].size/desc/driver/device
        recs[12]["value"] = "0x20000000"            # DriverFeatures word 0
        _rc, res, _p = self._audit("w2a_hdr_reg.jsonl", recs, rc=1)
        q_verdicts = [v for v in res["verdicts"] if v["layer"] == "queue"]
        self.assertTrue(q_verdicts and all(v["outcome"] == 0 and v["event_idx"] is False
                                           for v in q_verdicts))

        # W2b: PCI AMB-21 driver_feature (0x0c) readback matching unmasked write stays note-only.
        recs2 = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs2[0]["device_features"] = hex(0x120000000 | BIT42)
        recs2[9]["value"] = hex(1 | (BIT42 >> 32))
        recs2[13]["value"] = hex(1 | (BIT42 >> 32))
        # Read back driver_feature word 1 both before and after FEATURES_OK.
        recs2.insert(14, _pci_common("r", 0x0C, 4, hex(1 | (BIT42 >> 32))))
        recs2.insert(17, _pci_common("r", 0x0C, 4, hex(1 | (BIT42 >> 32))))
        _rc, res2, _p = self._audit("w2b_amb21_readback.jsonl", recs2, rc=0)
        self.assertEqual(res2["verdict"], "conformant")
        self.assertTrue(all(f["severity"] == "note" for f in res2["findings"]), res2["findings"])

        # W2c: rejected DriverFeatures write before DRIVER does not poison accepted mask,
        # and invalid-width device_feature_select does not corrupt dev_feat_sel.
        recs3 = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs3.insert(4, _pci_common("w", 0x0C, 4, "0xdeadbeef"))  # before DRIVER -> rejected
        recs3.insert(8, _pci_common("w", 0x00, 2, 1))             # bad width selector -> rejected
        _rc, res3, _p = self._audit("w2c_rejected_writes.jsonl", recs3, rc=1)
        tags = [f["tag"] for f in res3["findings"]]
        self.assertEqual(tags, ["E:FEAT_WRITE_DISALLOWED", "E:INVALID_ACCESS"], res3["findings"])

        # W2d: multi-boot recovery filters each boot independently.
        boot1 = _mmio_base()
        boot1[12]["value"] = "0x20000000"  # unoffered bit 29 + VERSION_1 -> recoverable!
        boot2 = [
            _mmio(0x70, 1, "w"),
            _mmio(0x70, 3, "w"),
            _mmio(0x24, 0, "w"),
            _mmio(0x20, 0x20000000, "w"),
            _mmio(0x24, 1, "w"),
            _mmio(0x20, 0, "w"),           # missing VERSION_1 -> NOT recoverable!
            _mmio(0x70, 11, "w"),
            _mmio(0x70, 11, "r"),
        ]
        _rc, res4, _p = self._audit("w2d_multiboot.jsonl", boot1 + boot2, rc=1)
        # Boot 1 recovered cleanly: no QCFG_DISALLOWED cascade and both queue steps audited!
        boot1_qcfg = [f for f in res4["findings"]
                      if f["line"] <= len(boot1) and f["reason"] == "transport_rejected_qcfg_disallowed"]
        self.assertEqual(boot1_qcfg, [], res4["findings"])
        q_verdicts4 = [v for v in res4["verdicts"] if v["layer"] == "queue"]
        self.assertEqual([v["outcome"] for v in q_verdicts4], [0, 0])

    def test_w3_missing_irq_evidence_strict_guards(self):
        # 1. Explicit "irq": false on a queue step sets irq_evidence=True -> InterruptStatus=1
        # is a real device error, NOT missing_irq_evidence.
        recs = _mmio_base()[:34]
        recs[31]["irq"] = False
        _rc, res, _p = self._audit("w3_explicit_false.jsonl", recs, rc=1)
        reasons = {f["reason"] for f in res["findings"]}
        self.assertNotIn("missing_irq_evidence", reasons)
        self.assertIn("read_value_mismatch", reasons)

        # 2. Transport-only trace (no irq field) with InterruptStatus=3 (bit 1 config IRQ set)
        # MUST NOT be masked as missing_irq_evidence.
        recs2 = [r for r in _mmio_base() if r["type"] != "split"]
        irq_read = next(r for r in recs2 if r.get("off") == "0x060")
        irq_read["value"] = 3
        _rc, res2, _p = self._audit("w3_cfg_irq.jsonl", recs2, rc=1)
        line_match = [f for f in res2["findings"] if f["observed"] == 3]
        self.assertEqual(len(line_match), 1, res2["findings"])
        self.assertEqual((line_match[0]["reason"], line_match[0]["actor"], line_match[0]["severity"]),
                         ("read_value_mismatch", "device", "error"))

        # 3. Transport-only trace reading InterruptStatus=1 BEFORE DRIVER_OK MUST NOT be masked.
        recs3 = [r for r in _mmio_base()[:18] if r["type"] != "split"]
        recs3.append(_mmio(0x60, 1, "r"))
        _rc, res3, _p = self._audit("w3_before_driver_ok.jsonl", recs3, rc=1)
        self.assertEqual([(f["reason"], f["actor"], f["severity"]) for f in res3["findings"]],
                         [("read_value_mismatch", "device", "error")])

    def test_w4_citations_focus_and_packed_should_not_event_idx(self):
        # MMIO NOTIFY_INACTIVE_Q cites mmio.queue.size_ready_and_post_enable_immutability.
        recs = _mmio_base()[:31] + [_mmio(0x50, 1, "w")]  # queue 1 does not exist / inactive
        _rc, res, _p = self._audit("w4_mmio_inactive.jsonl", recs, rc=1)
        self.assertEqual([(f["tag"], f["requirement"]) for f in res["findings"]],
                         [("E:NOTIFY_INACTIVE_Q",
                           "mmio.queue.size_ready_and_post_enable_immutability")])

        # CFG_DISALLOWED while SUSPEND is set cites lifecycle.suspend.driver_quiescence.
        recs2 = self._pci_suspend_prefix() + [
            _pci_common("w", 0x14, 1, 0x1F),
            {"type": "reg", "dir": "w", "space": "device", "off": 0, "width": 1, "value": 1},
        ]
        _rc, res2, _p = self._audit("w4_cfg_suspend.jsonl", recs2, rc=1)
        self.assertEqual([(f["tag"], f["requirement"]) for f in res2["findings"]],
                         [("E:CFG_DISALLOWED", "lifecycle.suspend.driver_quiescence")])

        # sentence_focus on driver accepting invalid offered bits.
        recs3 = read_lines(EXAMPLES / "pci_bringup_conformant.jsonl")
        recs3[0]["device_features"] = hex(0x120000000 | BIT31)
        recs3[7]["value"] = hex(0x20000000 | BIT31)
        recs3[11]["value"] = hex(0x20000000 | BIT31)
        _rc, res3, _p = self._audit("w4_focus.jsonl", recs3, rc=1)
        fok = next(f for f in res3["findings"] if f["reason"] == "features_ok_rejected")
        self.assertEqual(fok["sentence_focus"],
                         ["marked as reserved", "not supported for the specific transport"])

        # Packed event_flags == 2 without VIRTIO_F_EVENT_IDX (under non-strict policy where
        # outcome=0, obligation=may) produces NO --note-should-not note.
        packed = read_lines(EXAMPLES / "packed_conformant.jsonl")[:3]
        packed[0]["policy"] = {"strict_oasis": False}
        packed[2]["event_flags"] = 2
        packed[2]["irq"] = True
        _rc, res4, _p = self._audit("w4_packed_desc_no_evidx.jsonl", packed,
                                    "--note-should-not", rc=0)
        self.assertEqual(res4["findings"], [])
        # With VIRTIO_F_EVENT_IDX negotiated and event_off_wrap not crossed, it DOES emit a note.
        packed_ev = read_lines(EXAMPLES / "packed_conformant.jsonl")[:3]
        ev_feat = VERSION_1_FEAT | PACKED_FEAT | (1 << lv_audit.VIRTIO_F_EVENT_IDX)
        packed_ev[0]["device_features"] = hex(ev_feat)
        packed_ev[0]["driver_features"] = hex(ev_feat)
        packed_ev[2]["event_flags"] = 2
        packed_ev[2]["event_off_wrap"] = (1 << 15) | 5  # wrap=1, off=5 (not crossed by slot 0)
        packed_ev[2]["irq"] = True
        _rc, res5, _p = self._audit("w4_packed_desc_with_evidx.jsonl", packed_ev,
                                    "--note-should-not", rc=0)
        self.assertEqual([(f["severity"], f["reason"]) for f in res5["findings"]],
                         [("note", "notification_under_suppression")])

    def test_w6_sarif_percent_encoding_and_non_oasis_short_descriptions(self):
        # Trace filename with spaces and '#' is percent-encoded in SARIF URIs.
        recs = _mmio_base()
        recs[31].pop("descs")
        recs[31].pop("avail_ring")
        tr = write_trace(self.tmp, "my trace #1.jsonl", recs)
        out = self.tmp / "enc.sarif"
        cp = run_cli("audit", str(tr), "--format", "sarif", "--out", str(out),
                     "--oracle", str(ORACLE))
        self.assertEqual(cp.returncode, 1, cp.stderr)
        sarif = json.loads(out.read_text(encoding="utf-8"))
        run = sarif["runs"][0]
        uri = run["artifacts"][0]["location"]["uri"]
        self.assertIn("my%20trace%20%231.jsonl", uri)
        self.assertEqual(run["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
                         uri)
        # recorder.incomplete_trace shortDescription does not claim to be an OASIS rule.
        rule = run["tool"]["driver"]["rules"][0]
        self.assertEqual(rule["id"], "recorder.incomplete_trace")
        self.assertNotIn("OASIS VIRTIO 1.4", rule["shortDescription"]["text"])
        # Non-OASIS policy, contract, and read_value shortDescriptions.
        self.assertNotIn("OASIS VIRTIO 1.4 queue rule",
                         lv_audit._sarif_short_description("queue.policy.zero_len_descriptor", "queue"))
        self.assertNotIn("OASIS VIRTIO 1.4 queue rule",
                         lv_audit._sarif_short_description(
                             lv_audit.SPURIOUS_NO_COMPLETION_RULE, "queue"))
        self.assertNotIn("OASIS VIRTIO 1.4 transport rule",
                         lv_audit._sarif_short_description("pci.common.read_value.queue_desc_lo", "transport"))


if __name__ == "__main__":
    unittest.main()
