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

"""Tests for `conformance/auditor/explain` (lv_explain catalog / explain and scorecard)."""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
import unittest
from contextlib import redirect_stdout
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPLAIN_DIR = HERE.parent
AUDITOR_DIR = EXPLAIN_DIR.parent
REPO_ROOT = HERE.parents[3]
sys.path.insert(0, str(EXPLAIN_DIR))

if __name__ == "__main__":
    # `--oracle PATH` must be known before the skip decorators below are evaluated.
    _pre = argparse.ArgumentParser(add_help=False)
    _pre.add_argument("--oracle", default=None)
    _known, _rest = _pre.parse_known_args()
    if _known.oracle:
        os.environ["LEAN_VIRTIO_ORACLE"] = _known.oracle
    sys.argv = [sys.argv[0], *_rest]

import lv_explain  # noqa: E402
import scorecard  # noqa: E402

LEDGER_NAMES = ("virtqueue", "transport", "device_console", "device_entropy")
AUDIT_EXAMPLES = AUDITOR_DIR / "audit" / "examples"
DEMO_DIR = EXPLAIN_DIR / "examples" / "demo"


def oracle_path() -> Path:
    return lv_explain.resolve_oracle(os.environ.get("LEAN_VIRTIO_ORACLE"))


def have_oracle() -> bool:
    p = oracle_path()
    return p.is_file() and os.access(p, os.X_OK)


CAT = lv_explain.load_catalog()
HAVE_SENTENCES = bool(CAT.sentences)


def s_view(sid: str) -> dict:
    """Catalog sentence view (as cited by a requirement) for sentence id `sid`."""
    for r in CAT.requirements.values():
        for s in r["sentences"]:
            if s["id"] == sid:
                return s
    raise KeyError(sid)


class CatalogTest(unittest.TestCase):
    def test_every_queue_clause_id_resolves(self) -> None:
        self.assertEqual([c["id"] for c in CAT.queue_clauses], list(range(64)))
        for cid in range(64):
            ex = lv_explain.explain_clause(cid, CAT)
            self.assertEqual(ex["id"], cid)
            self.assertTrue(ex["name"], cid)
            # Without the OASIS sentence inventory (e.g. a source tarball with an empty
            # third_party/virtio-spec) section-level citations degrade to `unmapped`.
            allowed = {"exact", "prefix", "section"} if HAVE_SENTENCES else {"exact", "prefix", "unmapped"}
            self.assertIn(ex["mapping"], allowed, cid)
            self.assertTrue(ex["viewer_anchor"].startswith("#"), cid)
            if cid < 50:
                self.assertEqual(ex["mapping"], "exact", cid)
            if ex["mapping"] in ("exact", "prefix"):
                self.assertIn(ex["requirement"], CAT.requirements)
            else:
                self.assertIsNone(ex["requirement"])
            if HAVE_SENTENCES:
                self.assertTrue(ex["sentences"], f"clause {cid} has no cited sentence")
                for s in ex["sentences"]:
                    self.assertTrue(s["text"], (cid, s["id"]))

    def test_out_of_range_clause_is_unmapped_not_guessed(self) -> None:
        for cid in (64, 999, 0xFFFF):
            ex = lv_explain.explain_clause(cid, CAT)
            self.assertEqual(ex["mapping"], "unmapped")
            self.assertIsNone(ex["requirement"])
            self.assertEqual(ex["sentences"], [])

    def test_every_ledger_requirement_in_catalog(self) -> None:
        doc = CAT.to_json()
        ids = {r["id"] for r in doc["requirements"]}
        for name in LEDGER_NAMES:
            with (REPO_ROOT / "traceability" / "ledgers" / f"{name}.toml").open("rb") as fh:
                ledger = tomllib.load(fh)
            for r in ledger["requirements"]:
                self.assertIn(r["id"], ids, f"{name}: {r['id']}")
                self.assertEqual([s["id"] for s in CAT.requirements[r["id"]]["sentences"]],
                                 r["sentence_ids"])
            for amb in ledger.get("ambiguities", {}):
                self.assertIn(amb, CAT.ambiguities)

    @unittest.skipUnless(HAVE_SENTENCES, "OASIS sentence inventory unavailable (third_party/virtio-spec)")
    def test_required_sentence_text_non_empty(self) -> None:
        n = 0
        for r in CAT.requirements.values():
            for s in r["sentences"]:
                self.assertTrue(s["available"], (r["id"], s["id"]))
                if s["required"]:
                    n += 1
                    self.assertTrue(s["text"] and s["text"].strip(), (r["id"], s["id"]))
        self.assertGreater(n, 300)

    @unittest.skipUnless(HAVE_SENTENCES, "OASIS sentence inventory unavailable")
    def test_citations_are_verbatim_oasis(self) -> None:
        for r in CAT.requirements.values():
            for s in r["sentences"]:
                self.assertEqual(s["text"], CAT.sentences[s["id"]]["text"])
                self.assertEqual(s["rfc2119"], CAT.sentences[s["id"]]["rfc2119"])

    def test_mapping_basis_is_honest(self) -> None:
        for c in CAT.queue_clauses:
            if c["mapping"] == "exact":
                self.assertEqual(c["name"], c["requirement"])
            elif c["mapping"] == "prefix":
                self.assertTrue(c["name"].startswith(c["requirement"] + "."))
            else:
                self.assertIsNone(c["requirement"])
        for e in CAT.error_tags:
            self.assertEqual(e["mapping"] == "unmapped", not e["requirements"], e["tag"])

    def test_fault_and_reason_tables_parsed(self) -> None:
        codes = [f["code"] for f in CAT.faults]
        self.assertEqual(codes, list(range(1, 20)))
        for f in CAT.faults:
            if f["sub_errors"]:
                for s in f["sub_errors"]:
                    self.assertIn(s["split_clause"], range(64))
                    self.assertIn(s["packed_clause"], range(64))
            else:
                self.assertIn(f["split_clause"], range(64))
                self.assertIn(f["packed_clause"], range(64))
                self.assertTrue(f["token"])
        for reason in ("used_len_exceeds_writable_cap", "dirty_outside_writable", "missed_must_irq",
                       "spurious_must_not_irq", "<fault>"):
            self.assertIn(reason, CAT.reason_sites)

    def test_transport_and_device_tags_cover_eval(self) -> None:
        tags = {(e["layer"], e["tag"]) for e in CAT.error_tags}
        for t in ("BAD_QSIZE", "NOTIFY_BEFORE_DRIVER_OK", "UNDEF_BITS", "PLACEHOLDER_DEVICE"):
            self.assertIn(("transport", t), tags)
        for t in ("READABLE_FORBIDDEN", "USED_LEN_GT_CAP"):
            self.assertIn(("device", t), tags)

    def test_catalog_json_deterministic(self) -> None:
        a = json.dumps(CAT.to_json(), sort_keys=True)
        b = json.dumps(lv_explain.Catalog(REPO_ROOT).to_json(), sort_keys=True)
        self.assertEqual(a, b)

    def test_viewer_anchor_scheme(self) -> None:
        self.assertEqual(lv_explain.req_anchor("split.used.len_and_write_bounds"),
                         "#req-split-used-len_and_write_bounds")
        self.assertEqual(lv_explain.sec_anchor("\u00a74.1.4.3"), "#oasis-sec-4-1-4-3")
        self.assertEqual(lv_explain.sent_anchor("content.tex:x#815247a4"), "#sent-815247a4")
        self.assertEqual(lv_explain.amb_anchor("AMB-CON-02"), "#amb-amb-con-02")


class ExplainTest(unittest.TestCase):
    def test_used_len_violation(self) -> None:
        rec = {"layer": "queue", "line": 36, "ring": "split", "outcome": 3,
               "clauses": [22, 6, 63, 51], "fault": 15, "err": 32,
               "reason": "used_len_exceeds_writable_cap", "used_len": 4096, "writable_cap": 64}
        ex = lv_explain.explain(rec)
        self.assertEqual(ex["outcome_name"], "safety_or_contract_bug")
        self.assertEqual(ex["violated_clauses"], [22, 63])
        self.assertEqual(ex["primary"]["requirement"], "split.used.len_and_write_bounds")
        self.assertEqual(ex["primary"]["rfc2119"], "MUST")
        self.assertEqual(ex["fault"]["constructor"], "writeExceedsWritableCapacity")
        self.assertEqual(ex["fault"]["clause"], 22)
        self.assertEqual(ex["line"], 36)
        self.assertIn("used.len=4096", ex["message"])
        roles = {c["id"]: c["role"] for c in [ex["primary"], *ex["related"]]}
        self.assertEqual(roles, {22: "violated", 63: "violated", 6: "context", 51: "context"})
        if HAVE_SENTENCES:
            self.assertTrue(any("MUST" in s["rfc2119"] for s in ex["primary"]["sentences"]))

    def test_violation_attribution_rules(self) -> None:
        cases = [
            ({"outcome": 3, "clauses": [29, 62, 0xFFFF, 51], "reason": "dirty_outside_writable"}, [62]),
            ({"outcome": 3, "clauses": [53, 62, 0xFFFF, 51], "reason": "dirty_outside_writable"}, [53, 62]),
            ({"outcome": 2, "clauses": [13, 6, 53, 19], "reason": "avail_head_oob", "fault": 2}, [13, 53]),
            ({"outcome": 3, "clauses": [29, 6, 22, 63], "reason": "missed_must_irq"}, [51, 63]),
            ({"outcome": 2, "clauses": [53, 6, 22, 19], "reason": "unexpected_needs_reset"}, [53]),
            ({"outcome": 0, "clauses": [8, 6, 22, 19], "reason": "ok"}, []),
            ({"outcome": 1, "clauses": [8, 6, 22, 19], "reason": "driver_violation_tolerated"}, []),
            ({"outcome": 3, "clauses": [1, 2, 0xFFFF, 4], "reason": "not_a_known_reason"}, [1, 2, 4]),
        ]
        for rec, want in cases:
            self.assertEqual(lv_explain.violation_clauses(dict(rec, layer="queue"), CAT), want, rec)

    def test_transport_tag(self) -> None:
        ex = lv_explain.explain({"layer": "transport", "transport": "pci", "line": 9,
                                 "tag": "E:NOTIFY_BEFORE_DRIVER_OK"})
        self.assertEqual(ex["primary"]["requirement"], "lifecycle.notify.no_before_driver_ok")
        self.assertEqual(ex["primary"]["mapping"], "ledger-mention")
        ex = lv_explain.explain({"layer": "transport", "tag": "E:BAD_QSIZE"})
        self.assertEqual(ex["primary"]["mapping"], "unmapped")
        self.assertIsNone(ex["primary"]["requirement"])
        ex = lv_explain.explain({"layer": "device", "tag": "D_DFAULT:READABLE_FORBIDDEN:C0"})
        self.assertEqual(ex["primary"]["kind"], "tag")
        self.assertTrue(ex["primary"]["candidates"])

    def test_explicit_requirement_and_ambiguity_lane(self) -> None:
        ex = lv_explain.explain({"layer": "device", "requirement": "console.emerg.allow_unconfigured_write"})
        self.assertEqual(ex["primary"]["requirement"], "console.emerg.allow_unconfigured_write")
        self.assertIn("AMB-CON-02", [a["id"] for a in ex["ambiguities"]])

    def test_cli(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = lv_explain.main(["clause", "22"])
        self.assertEqual(rc, 0)
        self.assertIn("split.used.len_and_write_bounds", buf.getvalue())
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = lv_explain.main(["catalog", "--format", "md"])
        self.assertEqual(rc, 0)
        self.assertIn("| 63 |", buf.getvalue())
        with redirect_stdout(io.StringIO()):
            self.assertEqual(lv_explain.main(["clause", "64"]), 1)

    @unittest.skipUnless(have_oracle(), "lean_virtio_oracle not built")
    def test_catalog_matches_live_oracle(self) -> None:
        self.assertEqual(lv_explain.verify_against_oracle(CAT, oracle_path()), [])


# (ring, extra finding fields, expected notification clause, expected requirement, §)
NOTIFY_CASES = [
    ("packed", {}, 35, "packed.notify.event_suppression_protocol", "\u00a72.8.10"),
    ("packed", {"event_idx": True}, 35, "packed.notify.event_suppression_protocol", "\u00a72.8.10"),
    ("split", {"event_idx": True}, 20, "split.notify.dev_used_event_idx", "\u00a72.7.7.2"),
    ("split", {"event_idx": False}, 19, "split.notify.dev_used_no_event_idx", "\u00a72.7.7.2"),
    ("split", {"features": hex(1 << 29 | 1 << 32)}, 20, "split.notify.dev_used_event_idx",
     "\u00a72.7.7.2"),
    ("split", {"driver_features": "0x100000000"}, 19, "split.notify.dev_used_no_event_idx",
     "\u00a72.7.7.2"),
]


def _irq_verdict(ring: str, reason: str, **extra) -> dict:
    # Exactly the oracle's shape: slot 3 overwritten with clause 63.
    clauses = [37, 0xFFFF, 0xFFFF, 63] if ring == "packed" else [8, 6, 22, 63]
    rec = {"layer": "queue", "line": 7, "ring": ring, "outcome": 3, "severity": "error",
           "actor": "device", "clauses": clauses, "fault": 0,
           "err": 33 if reason == "missed_must_irq" else 34, "reason": reason}
    rec.update(extra)
    return rec


class NotificationCitationTest(unittest.TestCase):
    """`missed_must_irq` cites §2.7.7.2 / §2.8.10; zero-progress `spurious_must_not_irq`
    cites only the oracle no-progress contract (clause 63)."""

    def test_violation_clauses_route_to_notification_requirement(self) -> None:
        for reason in (lv_explain.NOTIFY_MUST_IRQ_REASON,):
            for ring, extra, cid, _rid, _sec in NOTIFY_CASES:
                with self.subTest(reason=reason, ring=ring, extra=extra):
                    rec = _irq_verdict(ring, reason, **extra)
                    self.assertEqual(lv_explain.notification_clause(rec), cid)
                    self.assertEqual(lv_explain.violation_clauses(rec, CAT), [cid, 63])
        for ring, extra, _cid, _rid, _sec in NOTIFY_CASES:
            with self.subTest(reason="spurious_must_not_irq", ring=ring, extra=extra):
                rec = _irq_verdict(ring, "spurious_must_not_irq", **extra)
                self.assertIsNone(lv_explain.notification_clause(rec))
                self.assertEqual(lv_explain.violation_clauses(rec, CAT), [63])

    def test_unknown_event_idx_and_ring_inference(self) -> None:
        # Legacy audit JSON without `event_idx`: section-level §2.7.7.2 clause 51, which
        # lists the §2.7.7.2 notification requirements as candidates (never a guess).
        rec = _irq_verdict("split", "missed_must_irq")
        self.assertEqual(lv_explain.violation_clauses(rec, CAT), [51, 63])
        self.assertEqual(CAT.clause(51)["oracle_section"], "\u00a72.7.7.2")
        if HAVE_SENTENCES:
            self.assertEqual(
                set(CAT.clause(51)["candidates"]),
                {"split.notify.dev_used_event_idx",
                 "split.notify.dev_used_event_idx.should_not",
                 "split.notify.dev_used_no_event_idx",
                 "split.notify.dev_used_no_event_idx.should_not"})
        # Clause-slot hints and ring inference from packed-only clauses.
        self.assertEqual(lv_explain.notification_clause(
            {"reason": "missed_must_irq", "outcome": 3, "clauses": [50, 6, 22, 63]}), 20)
        self.assertEqual(lv_explain.notification_clause(
            {"reason": "missed_must_irq", "outcome": 3, "clauses": [27, 6, 22, 63]}), 19)
        self.assertEqual(lv_explain.notification_clause(
            {"reason": "missed_must_irq", "outcome": 3, "clauses": [37, 0xFFFF, 0xFFFF, 63]}),
            35)
        self.assertIsNone(lv_explain.notification_clause(
            {"reason": "spurious_must_not_irq", "outcome": 3, "clauses": [37, 0xFFFF, 0xFFFF, 63]}))
        # Other reasons and non-violating outcomes are untouched.
        self.assertIsNone(lv_explain.notification_clause(
            {"reason": "used_len_exceeds_writable_cap", "outcome": 3, "ring": "packed"}))
        self.assertIsNone(lv_explain.notification_clause(
            {"reason": "missed_must_irq", "outcome": 0, "ring": "packed"}))

    def test_explain_cites_notification_requirement(self) -> None:
        for reason in (lv_explain.NOTIFY_MUST_IRQ_REASON,):
            for ring, extra, cid, rid, sec in NOTIFY_CASES:
                with self.subTest(reason=reason, ring=ring, extra=extra):
                    ex = lv_explain.explain(_irq_verdict(ring, reason, **extra), CAT)
                    p = ex["primary"]
                    self.assertEqual((p["id"], p["requirement"], p["mapping"], p["role"]),
                                     (cid, rid, "exact", "violated"))
                    self.assertEqual(p["viewer_anchor"], lv_explain.req_anchor(rid))
                    self.assertEqual(ex["violated_clauses"], [cid, 63])
                    related = {c["id"]: c for c in ex["related"]}
                    self.assertEqual(related[63]["role"], "violated")
                    self.assertNotIn("2.7.8.2", p["oasis_section"])
                    if HAVE_SENTENCES:
                        # Requirement sections come from the OASIS sentence inventory.
                        self.assertEqual(p["oasis_section"], sec)
                        self.assertIn(sec, ex["message"])
                        self.assertTrue(p["sentences"])
                        for s in p["sentences"]:
                            self.assertEqual(s["text"], CAT.sentences[s["id"]]["text"])
                            self.assertNotEqual(s["section"], "\u00a72.7.8.2")
                        self.assertTrue(any(s["section"] == sec for s in p["sentences"]))
        for ring, extra, _cid, _rid, _sec in NOTIFY_CASES:
            with self.subTest(reason="spurious_must_not_irq", ring=ring, extra=extra):
                ex = lv_explain.explain(_irq_verdict(ring, "spurious_must_not_irq", **extra), CAT)
                p = ex["primary"]
                self.assertEqual((p["kind"], p["id"], p["requirement"], p["mapping"], p["role"]),
                                 ("contract", lv_explain.SPURIOUS_NO_COMPLETION_RULE,
                                  None, "unmapped", "violated"))
                self.assertEqual((p["oasis_section"], p["sentences"]), ("", []))
                self.assertEqual((ex["violated_clauses"], ex["sentence_focus"]), ([63], []))
                self.assertEqual({c["id"]: c for c in ex["related"]}[63]["role"], "violated")
                for sec in ("2.7.7.2", "2.7.8.2", "2.8.10"):
                    self.assertNotIn(sec, ex["message"])
        if HAVE_SENTENCES:
            ex = lv_explain.explain(_irq_verdict("split", "missed_must_irq", event_idx=False), CAT)
            self.assertIn("If flags is 0, the device MUST send a notification.",
                          [s["text"] for s in ex["primary"]["sentences"]])

    def test_explain_suppression_notes_distinguish_split_and_packed(self) -> None:
        cases = (
            ("split", False, "split.notify.dev_used_no_event_idx.should_not", "SHOULD NOT",
             "If flags is 1, the device SHOULD NOT send a notification.",
             ["should not send a notification"]),
            ("split", True, "split.notify.dev_used_event_idx.should_not", "SHOULD NOT",
             "Otherwise the device SHOULD NOT send a notification.",
             ["should not send a notification"]),
            ("packed", False, "packed.notify.event_suppression_protocol", "",
             "expected to consult", ["consult the relevant structure"]),
        )
        for ring, ev, rid, want_kw, want_text, focus in cases:
            with self.subTest(ring=ring, event_idx=ev):
                rec = {"layer": "queue", "line": 9, "ring": ring, "severity": "note",
                       "actor": "device", "outcome": None,
                       "reason": "notification_under_suppression", "clauses": [],
                       "rule_id": rid, "requirement": rid, "event_idx": ev,
                       "sentence_focus": focus}
                ex = lv_explain.explain(rec, CAT)
                p = ex["primary"]
                self.assertEqual((p["role"], p["requirement"], p["rfc2119"]), ("note", rid, want_kw))
                if ring == "packed":
                    self.assertIn("without an explicit SHOULD NOT", p["note"])
                    self.assertNotIn("MUST)", ex["message"])
                if HAVE_SENTENCES:
                    self.assertTrue(any(want_text in s["text"] for s in p["sentences"]))
                sc = scorecard.build_scorecard(
                    [("n", _doc([rec], verdict="conformant"))], CAT)
                req = {r["id"]: r for r in sc["requirements"]}
                self.assertEqual(sc["unattributed_findings"], [])
                self.assertEqual(req[rid]["status"], "unexercised")
                self.assertEqual(req[rid]["evidence"]["exercised"], 0)
                if ring == "split" and HAVE_SENTENCES:
                    self.assertTrue(all(s["status"] == "unexercised"
                                        for s in sc["sentences"] if rid in s["requirements"]))

    def test_scorecard_marks_notification_requirement_violated(self) -> None:
        for reason in (lv_explain.NOTIFY_MUST_IRQ_REASON,):
            for ring, extra, cid, rid, sec in NOTIFY_CASES:
                with self.subTest(reason=reason, ring=ring, extra=extra):
                    doc = {"format": "lv-audit-v1", "trace": "n.jsonl", "subject_actor": "device",
                           "layers": ["queue"], "steps": 1, "verdict": "violations",
                           "verdicts": [_irq_verdict(ring, reason, **extra)],
                           "exercised": {"clauses": [], "requirements": []}}
                    sc = scorecard.build_scorecard([("n", doc)], CAT)
                    req = {r["id"]: r for r in sc["requirements"]}
                    self.assertEqual(req[rid]["status"], "violated")
                    self.assertEqual(req[rid]["evidence"]["violations"], 1)
                    self.assertEqual(sc["summary"]["requirements"]["violated"], 1)
                    clauses = {c["id"]: c for c in sc["queue_clauses"]}
                    self.assertEqual(clauses[cid]["status"], "violated")
                    self.assertEqual(clauses[63]["status"], "violated")
                    # Clause 63 is section-mapped: it never marks the §2.7.8.2 used.len rules.
                    for used in ("split.used.len_and_write_bounds", "split.used.len_prior_to_idx"):
                        self.assertNotEqual(req[used]["status"], "violated", used)
                    if HAVE_SENTENCES:
                        self.assertEqual(sc["summary"]["by_section"][sec]["violated"], 1)
        for ring, extra, cid, rid, _sec in NOTIFY_CASES:
            with self.subTest(reason="spurious_must_not_irq", ring=ring, extra=extra):
                doc = {"format": "lv-audit-v1", "trace": "n.jsonl", "subject_actor": "device",
                       "layers": ["queue"], "steps": 1, "verdict": "violations",
                       "verdicts": [_irq_verdict(ring, "spurious_must_not_irq", **extra)],
                       "exercised": {"clauses": [], "requirements": []}}
                sc = scorecard.build_scorecard([("n", doc)], CAT)
                self.assertEqual((sc["summary"]["verdict"]["result"],
                                  sc["summary"]["verdict"]["violated_queue_clauses"],
                                  sc["summary"]["requirements"]["violated"]), ("fail", 1, 0))
                clauses = {c["id"]: c for c in sc["queue_clauses"]}
                self.assertEqual(clauses[63]["status"], "violated")
                self.assertNotEqual(clauses[cid]["status"], "violated")
                self.assertEqual((sc["violations"][0]["rule"], sc["violations"][0]["quote"],
                                  sc["violations"][0]["section"]),
                                 (lv_explain.SPURIOUS_NO_COMPLETION_RULE, "", ""))
                self.assertEqual([s for s in sc["sentences"] if s["status"] == "violated"], [])


def _synthetic_audit(name: str) -> tuple[str, dict]:
    return name, {
        "format": "lv-audit-v1", "trace": f"{name}.jsonl", "subject_actor": "device",
        "layers": ["queue", "transport"], "steps": 3, "verdict": "violations",
        "verdicts": [
            {"layer": "queue", "line": 2, "ring": "split", "outcome": 0,
             "clauses": [8, 6, 22, 19], "reason": "ok"},
            {"layer": "queue", "line": 3, "ring": "split", "outcome": 3, "severity": "error",
             "clauses": [22, 6, 63, 51], "fault": 15, "err": 32,
             "reason": "used_len_exceeds_writable_cap"},
            {"layer": "transport", "line": 4, "tag": "E:NOTIFY_BEFORE_DRIVER_OK", "severity": "note"},
        ],
        "exercised": {"clauses": [8, 6, 22, 19, 63, 51],
                      "requirements": ["lifecycle.status.monotonic_init"]},
    }


class ScorecardTest(unittest.TestCase):
    def test_statuses(self) -> None:
        sc = scorecard.build_scorecard([_synthetic_audit("a")], CAT)
        req = {r["id"]: r for r in sc["requirements"]}
        self.assertEqual(req["split.used.len_and_write_bounds"]["status"], "violated")
        self.assertEqual(req["split.desc.no_write_readable"]["status"], "interpretation-dependent")
        self.assertEqual(req["split.desc.total_len_and_no_loops"]["status"], "not-observable-for-actor")
        self.assertEqual(req["split.notify.dev_used_no_event_idx"]["status"], "conformant-exercised")
        drv = req["lifecycle.notify.no_before_driver_ok"]
        self.assertEqual(drv["status"], "not-observable-for-actor")
        self.assertEqual(drv["evidence"]["peer_violations"], 1)
        self.assertEqual(req["console.emerg.allow_unconfigured_write"]["status"], "unexercised")
        self.assertEqual(set(r["status"] for r in sc["requirements"]) - set(scorecard.STATUS_ORDER), set())
        clauses = {c["id"]: c for c in sc["queue_clauses"]}
        self.assertEqual(clauses[63]["status"], "violated")
        self.assertEqual(clauses[6]["status"], "conformant-exercised")
        self.assertEqual(len(sc["queue_clauses"]), 64)
        self.assertEqual(sum(sc["summary"]["requirements"].values()), len(CAT.requirements))
        for s in sc["sentences"]:
            if "split.used.len_and_write_bounds" in s["requirements"]:
                # Only sentences that can be violated (required prose, not MAY-only, not a
                # C listing / table) inherit `violated`; the rest show it as exercised.
                want = "violated" if scorecard.violable(s_view(s["id"])) else "conformant-exercised"
                self.assertEqual(s["status"], want, s["id"])
        if HAVE_SENTENCES:
            self.assertTrue(any(s["status"] == "violated" for s in sc["sentences"]))

    def test_actor_mismatch_never_marks_peer_rule_violated(self) -> None:
        name, doc = _synthetic_audit("m")
        doc["verdicts"] = [
            # Device mishandled a driver fault: fault clause 13 names a driver rule.
            {"layer": "queue", "line": 5, "ring": "split", "outcome": 2, "actor": "device",
             "clauses": [13, 6, 53, 19], "fault": 2, "reason": "avail_head_oob"},
            # Device read-value mismatch mapped (by tag) to a driver-only requirement.
            {"layer": "transport", "line": 6, "actor": "device", "severity": "error",
             "tag": "E:READ_ONLY"},
        ]
        sc = scorecard.build_scorecard([(name, doc)], CAT)
        req = {r["id"]: r for r in sc["requirements"]}
        for rid in ("split.desc.index_bounds_and_ram", "pci.common.readonly_fields"):
            self.assertEqual(CAT.requirements[rid]["actor"], "driver")
            self.assertNotEqual(req[rid]["status"], "violated", rid)
            self.assertEqual(req[rid]["evidence"]["actor_mismatch"], 1, rid)
        clauses = {c["id"]: c for c in sc["queue_clauses"]}
        self.assertEqual(clauses[53]["status"], "violated")
        self.assertEqual(clauses[13]["evidence"]["actor_mismatch"], 1)
        self.assertEqual(clauses[13]["evidence"]["peer_actor_violations"], 0)
        self.assertEqual(sc["peer_actor_violations"], [])
        self.assertTrue(any("actor mismatch" in f["note"] for f in sc["unattributed_findings"]))
        for r in sc["requirements"]:
            if r["status"] == "violated":
                self.assertIn(r["actor"], ("device", "invariant"), r["id"])
        # Under `--subject driver`, a device-actor verdict on driver clause 13 must not blame driver.
        sc_drv = scorecard.build_scorecard([(name, doc)], CAT, subject="driver")
        c_drv = {c["id"]: c for c in sc_drv["queue_clauses"]}
        self.assertNotEqual(c_drv[13]["status"], "violated")
        self.assertEqual(c_drv[13]["evidence"]["actor_mismatch"], 1)
        ex = lv_explain.explain({"layer": "transport", "actor": "device", "tag": "E:READ_ONLY"})
        self.assertIn("binds the driver", ex["primary"]["actor_note"])

    def test_deterministic(self) -> None:
        a = json.dumps(scorecard.build_scorecard([_synthetic_audit("a"), _synthetic_audit("b")], CAT))
        b = json.dumps(scorecard.build_scorecard([_synthetic_audit("a"), _synthetic_audit("b")],
                                                 lv_explain.Catalog(REPO_ROOT)))
        self.assertEqual(a, b)
        m1 = scorecard.render_markdown(json.loads(a))
        m2 = scorecard.render_markdown(json.loads(b))
        self.assertEqual(m1, m2)

    def test_cli_and_bad_input(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "a.json"
            p.write_text(json.dumps(_synthetic_audit("a")[1]), encoding="utf-8")
            with redirect_stdout(io.StringIO()):
                self.assertEqual(scorecard.main([str(p), "--out-dir", td]), 0)
                self.assertEqual(scorecard.main([str(p), "--out-dir", td, "--fail-on-violation"]), 1)
            doc = json.loads((Path(td) / "scorecard.json").read_text(encoding="utf-8"))
            self.assertEqual(doc["schema"], "lv-scorecard-v1")
            self.assertTrue((Path(td) / "scorecard.md").read_text(encoding="utf-8").startswith("# Spec"))
            bad = Path(td) / "bad.json"
            bad.write_text('{"format": "something-else"}', encoding="utf-8")
            self.assertEqual(scorecard.main([str(bad), "--stdout", "json"]), 2)

    @unittest.skipUnless(have_oracle() and AUDIT_EXAMPLES.is_dir(), "oracle or audit examples missing")
    @unittest.skipUnless(HAVE_SENTENCES, "OASIS sentence inventory unavailable (third_party/virtio-spec)")
    def test_demo_scorecard_up_to_date(self) -> None:
        traces = sorted(AUDIT_EXAMPLES.glob("*.jsonl"))
        self.assertTrue(traces)
        # Generated demo scorecards are never committed to the repository.
        for name in ("scorecard.json", "scorecard.md", "scorecard.html"):
            self.assertFalse((DEMO_DIR / name).exists(), f"{name} must not be committed")
        rel_traces = [str(t.relative_to(REPO_ROOT)) for t in traces]
        viewer_url = "https://google.github.io/lean-virtio/"
        with (tempfile.TemporaryDirectory() as td1,
              tempfile.TemporaryDirectory() as td2,
              tempfile.TemporaryDirectory() as td_nt):
            for td in (td1, td2):
                proc = subprocess.run(
                    [sys.executable, "-B", str(EXPLAIN_DIR / "scorecard.py"),
                     *rel_traces, "--out-dir", td, "--oracle", str(oracle_path()),
                     "--viewer-base", viewer_url],
                    cwd=REPO_ROOT, capture_output=True, text=True, check=False)
                self.assertEqual(proc.returncode, 0, proc.stderr)
            # Determinism across all three output formats.
            for name in ("scorecard.json", "scorecard.md", "scorecard.html"):
                self.assertEqual((Path(td1) / name).read_text(encoding="utf-8"),
                                 (Path(td2) / name).read_text(encoding="utf-8"), name)
            doc = json.loads((Path(td1) / "scorecard.json").read_text(encoding="utf-8"))
            self.assertEqual(doc["schema"], "lv-scorecard-v1")
            self.assertEqual(doc["summary"]["verdict"]["result"], "fail")
            self.assertEqual(doc["summary"]["verdict"]["violated_requirements"], 1)
            self.assertEqual(len(doc["queue_clauses"]), 64)
            req = {r["id"]: r for r in doc["requirements"]}
            self.assertEqual(req["split.used.len_and_write_bounds"]["status"], "violated")
            self.assertIn(viewer_url + "#req-", (Path(td1) / "scorecard.md").read_text(encoding="utf-8"))
            self.assertIn(viewer_url + "#req-", (Path(td1) / "scorecard.html").read_text(encoding="utf-8"))
            # `--no-text` strips OASIS sentence text and quotes from JSON, Markdown, AND HTML.
            proc_nt = subprocess.run(
                [sys.executable, "-B", str(EXPLAIN_DIR / "scorecard.py"),
                 *rel_traces, "--no-text", "--out-dir", td_nt, "--oracle", str(oracle_path())],
                cwd=REPO_ROOT, capture_output=True, text=True, check=False)
            self.assertEqual(proc_nt.returncode, 0, proc_nt.stderr)
            doc_nt = json.loads((Path(td_nt) / "scorecard.json").read_text(encoding="utf-8"))
            md_nt = (Path(td_nt) / "scorecard.md").read_text(encoding="utf-8")
            html_nt = (Path(td_nt) / "scorecard.html").read_text(encoding="utf-8")
            self.assertTrue(all("text" not in s for s in doc_nt["sentences"]))
            self.assertTrue(all("quote" not in r for r in doc_nt["violations"]))
            viol_quotes = [r["quote"] for r in doc["violations"] if r.get("quote")]
            self.assertTrue(viol_quotes)
            for q in viol_quotes:
                self.assertNotIn(q, md_nt)
                self.assertNotIn(q, html_nt)
            viol_sids = [s["id"] for s in doc_nt["sentences"] if s["status"] == "violated"]
            self.assertTrue(viol_sids)
            for sid in viol_sids:
                self.assertIn(sid, md_nt)
                self.assertIn(sid, html_nt)
            self.assertNotIn("****", md_nt)
            self.assertNotIn("<b></b>", html_nt)


# A device-subject fault trace in the shape lv_audit writes for real recordings: two driver
# faults (one tolerated and latched, one not answered with DEVICE_NEEDS_RESET), a driver
# transport access rejected by the model, and one genuine device bug.
def _fault_audit(name: str = "fault") -> tuple[str, dict]:
    return name, {
        "format": "lv-audit-v1", "trace": f"{name}.jsonl", "subject_actor": "device",
        "layers": ["queue", "transport"], "steps": 6, "verdict": "violations",
        "verdicts": [
            # Out-of-range head: driver fault, device latched NEEDS_RESET (outcome 1).
            {"layer": "queue", "line": 10, "ring": "split", "outcome": 1, "severity": "note",
             "actor": "driver", "clauses": [13, 53, 51], "fault": 2, "err": 0,
             "reason": "fault_latched_needs_reset"},
            # Packed indirect entry with NEXT: driver fault the device did not latch.
            {"layer": "queue", "line": 11, "ring": "packed", "outcome": 2, "severity": "warning",
             "actor": "driver", "clauses": [49, 38, 60, 55], "fault": 9, "err": 9,
             "reason": "invalid_indirect_entry_flags"},
            # Driver notified before DRIVER_OK (transport model rejection, driver warning).
            {"layer": "transport", "line": 12, "actor": "driver", "severity": "warning",
             "tag": "E:NOTIFY_BEFORE_DRIVER_OK",
             "requirement": "lifecycle.notify.no_before_driver_ok"},
            # A genuine device bug: used.len above the writable capacity.
            {"layer": "queue", "line": 13, "ring": "split", "outcome": 3, "severity": "error",
             "actor": "device", "clauses": [22, 6, 63, 51], "fault": 15, "err": 32,
             "reason": "used_len_exceeds_writable_cap"},
        ],
        "exercised": {"clauses": [], "requirements": []},
    }


DRIVER_RULES = ("split.desc.index_bounds_and_ram", "packed.indirect.table_and_chaining_rules",
                "lifecycle.notify.no_before_driver_ok")


class SubjectActorTest(unittest.TestCase):
    """Only requirements binding the subject actor can be `violated` (no evidence is lost)."""

    def test_device_subject_never_marks_driver_rules_violated(self) -> None:
        sc = scorecard.build_scorecard([_fault_audit()], CAT, subject="device")
        self.assertEqual(sc["subject_actor"], "device")
        req = {r["id"]: r for r in sc["requirements"]}
        for rid in DRIVER_RULES:
            self.assertEqual(CAT.requirements[rid]["actor"], "driver")
            self.assertEqual(req[rid]["status"], "not-observable-for-actor", rid)
        # The unanswered driver fault is kept as a peer-actor violation, not dropped.
        pk = req["packed.indirect.table_and_chaining_rules"]
        self.assertEqual(pk["evidence"]["violations"], 0)
        self.assertEqual(pk["evidence"]["peer_actor_violations"], 1)
        self.assertIn("1 driver violation(s) recorded", pk["reason"])
        peers = {(p["kind"], p["id"]): p for p in sc["peer_actor_violations"]}
        self.assertIn(("requirement", "packed.indirect.table_and_chaining_rules"), peers)
        self.assertIn(("queue_clause", 49), peers)
        self.assertEqual(peers[("requirement", "packed.indirect.table_and_chaining_rules")]
                         ["first_violations"][0]["line"], 11)
        self.assertEqual(sc["summary"]["peer_actor_violations"],
                         {"requirements": 1, "queue_clauses": 1})
        # The device bug is still a device violation, and the only violated requirement.
        self.assertEqual(req["split.used.len_and_write_bounds"]["status"], "violated")
        viol = [r["id"] for r in sc["requirements"] if r["status"] == "violated"]
        self.assertEqual(viol, ["split.used.len_and_write_bounds"])
        self.assertEqual(sc["summary"]["requirements"]["violated"], 1)
        for r in sc["requirements"]:
            if r["status"] == "violated":
                self.assertIn(r["actor"], ("device", "invariant"), r["id"])
        clauses = {c["id"]: c for c in sc["queue_clauses"]}
        self.assertEqual(clauses[49]["status"], "not-observable-for-actor")
        self.assertEqual(clauses[13]["status"], "not-observable-for-actor")
        # The device-side latch clause stays a device finding (not answered with NEEDS_RESET).
        self.assertEqual(clauses[60]["status"], "violated")
        # Violated sentences: device rules only, never a C listing, table or MAY-only text.
        for s in sc["sentences"]:
            if s["status"] != "violated":
                continue
            self.assertTrue(scorecard.violable(s_view(s["id"])), s["id"])
            self.assertTrue(any(CAT.requirements[r]["actor"] in ("device", "invariant")
                                and req[r]["status"] == "violated" for r in s["requirements"]))
        md = scorecard.render_markdown(sc)
        self.assertIn("## Peer-actor violations (not counted against the device)", md)
        viol_md = md.split("## Violated OASIS sentences", 1)[1].split("\n## ", 1)[0]
        self.assertNotIn("struct virtq_desc", viol_md)
        self.assertNotIn("The driver MUST", viol_md)
        if HAVE_SENTENCES:
            self.assertEqual(sc["summary"]["required_sentences"]["violated"],
                             sum(1 for s in sc["sentences"]
                                 if s["required"] and s["status"] == "violated"))
            self.assertGreater(sc["summary"]["required_sentences"]["violated"], 0)

    def test_input_subject_actor_is_the_default(self) -> None:
        a = scorecard.build_scorecard([_fault_audit()], CAT)
        b = scorecard.build_scorecard([_fault_audit()], CAT, subject="device")
        self.assertEqual(json.dumps(a, sort_keys=True), json.dumps(b, sort_keys=True))

    def test_driver_subject_marks_driver_rules_violated(self) -> None:
        sc = scorecard.build_scorecard([_fault_audit()], CAT, subject="driver")
        self.assertEqual(sc["subject_actor"], "driver")
        req = {r["id"]: r for r in sc["requirements"]}
        for rid in DRIVER_RULES:
            self.assertEqual(req[rid]["status"], "violated", rid)
            self.assertGreaterEqual(req[rid]["evidence"]["violations"], 1, rid)
        # The device bug binds the peer actor now: not-observable, kept as peer evidence.
        dev = req["split.used.len_and_write_bounds"]
        self.assertEqual(dev["status"], "not-observable-for-actor")
        self.assertEqual(dev["evidence"]["peer_actor_violations"], 1)
        for r in sc["requirements"]:
            if r["status"] == "violated":
                self.assertIn(r["actor"], ("driver", "invariant"), r["id"])
        clauses = {c["id"]: c for c in sc["queue_clauses"]}
        self.assertEqual(clauses[13]["status"], "violated")
        self.assertEqual(clauses[49]["status"], "violated")
        for cid in (22, 60, 63):  # device-side clauses
            self.assertEqual(clauses[cid]["status"], "not-observable-for-actor", cid)
        if HAVE_SENTENCES:
            texts = [s["text"] for s in sc["sentences"] if s["status"] == "violated"]
            self.assertIn("The driver MUST NOT set any flags except DESC_F_WRITE within an "
                          "indirect descriptor.", texts)

    def test_cli_subject_flag(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "fault.json"
            p.write_text(json.dumps(_fault_audit()[1]), encoding="utf-8")
            for subj, want in (("device", 1), ("driver", 3)):
                with redirect_stdout(io.StringIO()):
                    self.assertEqual(scorecard.main([str(p), "--out-dir", td, "--subject", subj]), 0)
                doc = json.loads((Path(td) / "scorecard.json").read_text(encoding="utf-8"))
                self.assertEqual((doc["subject_actor"], doc["summary"]["requirements"]["violated"]),
                                 (subj, want))


def _zero_len_verdict(ring: str, outcome: int = 2) -> dict:
    # Exactly the oracle's shape for fault 20: the ring's writable-after-readable clause in
    # slot 0 (split 5, packed 44), the needs-reset latch clause, the notification clause.
    if ring == "packed":
        clauses = [44, 0xFFFF, 60, 56]
    else:
        clauses = [5, 0xFFFF, 53, 51]
    return {"layer": "queue", "line": 35, "ring": ring, "outcome": outcome,
            "severity": "warning", "actor": "driver", "clauses": clauses, "fault": 20,
            "err": 20, "reason": "invalid_buffer_range"}


class ZeroLenPolicyTest(unittest.TestCase):
    """Fault 20 (`policyZeroLenDescriptor`) never cites writable-after-readable."""

    def test_standin_clauses_parsed_from_session(self) -> None:
        self.assertEqual(CAT.zero_len_standin, {"split": 5, "packed": 44})
        self.assertEqual(CAT.clause(5)["name"], "split.framing.writable_after_readable")
        self.assertEqual(CAT.clause(44)["name"], "packed.sg.writable_after_readable")

    def test_explain_cites_policy_not_write_order(self) -> None:
        for ring, standin in (("split", 5), ("packed", 44)):
            with self.subTest(ring=ring):
                rec = _zero_len_verdict(ring)
                self.assertEqual(lv_explain.violation_clauses(rec, CAT), [])
                ex = lv_explain.explain(rec, CAT)
                p = ex["primary"]
                self.assertEqual((p["kind"], p["id"], p["mapping"], p["requirement"]),
                                 ("policy", "queue.policy.zero_len_descriptor", "unmapped", None))
                self.assertEqual(ex["violated_clauses"], [])
                self.assertEqual(ex["fault"]["constructor"], "policyZeroLenDescriptor")
                self.assertIsNone(ex["fault"]["clause"])
                cited = [c.get("id") for c in [p, *ex["related"]]]
                self.assertNotIn(standin, cited)
                for c in [p, *ex["related"]]:
                    self.assertNotIn("writable_after_readable", str(c.get("requirement")))
                    for s in c.get("sentences") or []:
                        self.assertNotIn("device-writable descriptor elements after", s["text"] or "")
                self.assertIn("allow_zero_len_desc", ex["message"])
                self.assertNotIn("writable", ex["message"])
                self.assertNotIn("violates a normative OASIS rule", ex["message"])

    def test_scorecard_reports_policy_finding_unattributed(self) -> None:
        for subj in ("device", "driver"):
            doc = {"format": "lv-audit-v1", "trace": "z.jsonl", "subject_actor": "device",
                   "layers": ["queue"], "steps": 2, "verdict": "violations",
                   "verdicts": [_zero_len_verdict("split"), _zero_len_verdict("packed")],
                   "exercised": {"clauses": [], "requirements": []}}
            sc = scorecard.build_scorecard([("z", doc)], CAT, subject=subj)
            req = {r["id"]: r for r in sc["requirements"]}
            for rid in ("split.framing.writable_after_readable", "packed.sg.writable_after_readable"):
                self.assertNotEqual(req[rid]["status"], "violated", (subj, rid))
                self.assertEqual(req[rid]["evidence"]["peer_actor_violations"], 0, (subj, rid))
            self.assertEqual(sc["summary"]["requirements"]["violated"], 0, subj)
            notes = [f["note"] for f in sc["unattributed_findings"]]
            self.assertEqual(len(notes), 2, notes)
            self.assertTrue(all("zero-length descriptor" in n for n in notes), notes)


@unittest.skipUnless(HAVE_SENTENCES, "OASIS sentence inventory unavailable (third_party/virtio-spec)")
class SentenceHygieneTest(unittest.TestCase):
    def test_code_listings_are_never_quoted_first(self) -> None:
        # Out-of-range head (clause 13): the requirement cites §2.7.5 prose plus the
        # `struct virtq_desc` listing; the quoted sentence is the prose one.
        cit = lv_explain.explain_clause(13, CAT)
        self.assertTrue(any(lv_explain.is_listing(s) for s in cit["sentences"]))
        best = lv_explain.cited_sentences(cit["sentences"])
        self.assertTrue(best)
        self.assertFalse(any(lv_explain.is_listing(s) for s in best))
        # A citation made only of listings still quotes them (never an empty citation).
        listings = [s for s in cit["sentences"] if lv_explain.is_listing(s)]
        self.assertEqual(lv_explain.cited_sentences(listings), listings)
        ex = lv_explain.explain({"layer": "queue", "ring": "split", "outcome": 1,
                                 "clauses": [13, 53, 51], "fault": 2,
                                 "reason": "fault_latched_needs_reset"}, CAT)
        self.assertNotIn("struct virtq_desc", ex["message"])
        # RFC 2119 prose comes first when it exists.
        cit = lv_explain.explain_clause(22, CAT)
        self.assertTrue(lv_explain.cited_sentences(cit["sentences"])[0]["rfc2119"])

    def test_violable(self) -> None:
        kinds = {"listing": 0, "may_only": 0, "descriptive": 0, "normative": 0, "no_keyword": 0}
        for r in CAT.requirements.values():
            for s in r["sentences"]:
                kw = set(s["rfc2119"])
                if lv_explain.is_listing(s):
                    kinds["listing"] += 1
                    self.assertFalse(scorecard.violable(s), s["id"])
                elif not s["required"]:
                    kinds["descriptive"] += 1
                    self.assertFalse(scorecard.violable(s), s["id"])
                elif not kw:
                    # Required but no RFC 2119 keyword (e.g. "... are expected to consult
                    # ..."): describes, never violated.
                    kinds["no_keyword"] += 1
                    self.assertFalse(scorecard.violable(s), s["id"])
                elif kw and kw <= {"MAY", "OPTIONAL"}:
                    kinds["may_only"] += 1
                    self.assertFalse(scorecard.violable(s), s["id"])
                elif kw & {"MUST", "MUST NOT"}:
                    kinds["normative"] += 1
                    self.assertTrue(scorecard.violable(s), s["id"])
        self.assertTrue(all(kinds.values()), kinds)
        # Without the inventory a sentence keeps its requirement's status.
        self.assertTrue(scorecard.violable({"id": "x", "available": False, "required": None}))


# --------------------------------------------------------------------------------------
# Verdict gate (`--fail-on-violation`), aborted audits and malformed inputs
# --------------------------------------------------------------------------------------


def _doc(verdicts: list, verdict: str = "violations", errors: int = 0, **extra) -> dict:
    d = {"format": "lv-audit-v1", "trace": "t.jsonl", "subject_actor": "device",
         "layers": ["queue", "transport"], "steps": len(verdicts), "verdict": verdict,
         "summary": {"findings": {"error": errors, "warning": 0, "note": 0}},
         "verdicts": verdicts, "exercised": {"clauses": [], "requirements": []}}
    d.update(extra)
    return d


DIRTY_VERDICT = {"layer": "queue", "line": 36, "ring": "split", "outcome": 3, "severity": "error",
                 "actor": "device", "clauses": [5, 62, 22, 51], "fault": 0, "err": 0,
                 "reason": "dirty_outside_writable", "rule_id": "consumer.contract.dirty_outside_writable",
                 "message": "queue 0: device wrote guest memory outside every device-writable buffer"}
SHM_READ = {"layer": "transport", "line": 36, "severity": "error", "actor": "device",
            "reason": "read_value_mismatch", "tag": "R:0", "requirement": None,
            "rule_id": "mmio.regs.read_value.SHMLenLow", "expected": 0, "observed": 4096,
            "message": "device returned 0x1000 for SHMLenLow read (`R:0`), the MMIO transport model expects 0x0"}


def _run_scorecard(doc: dict, *extra: str) -> tuple[int, str, dict]:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "a.json"
        p.write_text(json.dumps(doc), encoding="utf-8")
        with redirect_stdout(io.StringIO()):
            rc = scorecard.main([str(p), "--out-dir", td, *extra])
        if rc == 2:
            return rc, "", {}
        return (rc, (Path(td) / "scorecard.md").read_text(encoding="utf-8"),
                json.loads((Path(td) / "scorecard.json").read_text(encoding="utf-8")))


class VerdictGateTest(unittest.TestCase):
    """B1: `--fail-on-violation` fails on every kind of subject violation."""

    def test_queue_clause_only_violation_fails(self) -> None:
        # dirty_outside_writable (clause 62) maps to no requirement: requirements.violated
        # stays 0, but the verdict must still FAIL.
        rc, md, sc = _run_scorecard(_doc([DIRTY_VERDICT], errors=1), "--fail-on-violation")
        self.assertEqual(rc, 1)
        v = sc["summary"]["verdict"]
        self.assertEqual((v["result"], v["violated_requirements"], v["violated_queue_clauses"]),
                         ("fail", 0, 1))
        self.assertTrue(md.startswith("# Spec Compliance Scorecard\n\n## Verdict: \u274c FAIL"))
        self.assertIn("consumer.contract.dirty_outside_writable", md.split("## Coverage")[0])
        # Same doc with the audit verdict/summary stripped: the clause alone still fails.
        rc, _md, _sc = _run_scorecard(_doc([DIRTY_VERDICT], verdict="conformant"), "--fail-on-violation")
        self.assertEqual(rc, 1)
        for reason, clauses in (("unexpected_needs_reset", [53, 6, 22, 19]),
                                ("in_order_violation", [52, 6, 22, 19])):
            rec = dict(DIRTY_VERDICT, reason=reason, clauses=clauses, rule_id=None, outcome=2)
            rc, _md, sc = _run_scorecard(_doc([rec], verdict="conformant"), "--fail-on-violation")
            self.assertEqual(rc, 1, (reason, sc.get("summary", {}).get("verdict")))

    def test_unmapped_tag_and_null_requirement_fail_and_keep_message(self) -> None:
        tag = {"layer": "device", "line": 12, "severity": "error", "actor": "device",
               "tag": "EF_FAULT:USED_LEN_GT_CAP:C0", "message": "used len above capacity"}
        qsize = {"layer": "transport", "line": 13, "severity": "error", "actor": "device",
                 "tag": "E:BAD_QSIZE", "message": "bad queue size"}
        for rec in (tag, qsize, SHM_READ):
            rc, md, sc = _run_scorecard(_doc([rec], verdict="conformant"), "--fail-on-violation")
            self.assertEqual(rc, 1, rec)
            self.assertEqual(sc["summary"]["verdict"]["unattributed_errors"], 1, rec)
            self.assertEqual(sc["unattributed_findings"][0]["class"], "error")
            self.assertEqual(sc["unattributed_findings"][0]["message"], rec["message"])
            self.assertIn(rec["message"].replace("|", "\\|"), md)
        # H3: repeats are folded (x4 with every line) and counted in the verdict.
        reads = [dict(SHM_READ, line=n) for n in (36, 37, 38, 39)]
        rc, md, sc = _run_scorecard(_doc(reads, errors=4), "--fail-on-violation")
        self.assertEqual(rc, 1)
        self.assertEqual(sc["summary"]["verdict"]["unattributed_errors"], 4)
        self.assertEqual(len(sc["unattributed_findings"]), 4)
        self.assertIn("\u00d74 (lines 36, 37, 38, 39)", md)
        self.assertEqual(md.count("for SHMLenLow read"), 2)  # once in Violations, once below
        viol = sc["violations"]
        self.assertEqual((len(viol), viol[0]["count"], viol[0]["lines"]), (1, 4, [36, 37, 38, 39]))

    def test_non_conformant_input_fails(self) -> None:
        rc, _md, sc = _run_scorecard(_doc([], verdict="violations", errors=2), "--fail-on-violation")
        self.assertEqual(rc, 1)
        self.assertEqual(sc["summary"]["verdict"]["inputs_with_violations"], 1)
        self.assertEqual(sc["summary"]["verdict"]["audit_errors"], 2)

    def test_queue_finding_without_clauses_cites_its_requirement(self) -> None:
        rid = "lifecycle.status.device_operational_and_needs_reset"
        rec = {"layer": "queue", "line": 30, "ring": "split", "queue": 0, "severity": "error",
               "actor": "device", "outcome": None, "clauses": [], "reason": "queue_service_before_driver_ok",
               "rule_id": rid, "requirement": rid, "message": "queue 0 serviced before DRIVER_OK"}
        ex = lv_explain.explain(rec, CAT)
        self.assertEqual((ex["primary"]["requirement"], ex["primary"]["role"]), (rid, "violated"))
        rc, md, sc = _run_scorecard(_doc([rec], verdict="conformant"), "--fail-on-violation")
        self.assertEqual(rc, 1)
        status = {r["id"]: r["status"] for r in sc["requirements"]}[rid]
        self.assertEqual(status, "violated" if CAT.requirements[rid]["actor"] in ("device", "invariant")
                         else "not-observable-for-actor")
        self.assertIn("serviced before DRIVER_OK", md)

    def test_policy_only_and_clean_pass(self) -> None:
        rc, md, sc = _run_scorecard(_doc([_zero_len_verdict("split")], verdict="conformant"),
                                    "--fail-on-violation")
        self.assertEqual(rc, 0)
        self.assertEqual(sc["summary"]["verdict"]["result"], "pass")
        self.assertEqual(sc["unattributed_findings"][0]["class"], "policy")
        self.assertIn("## Verdict: \u2705 PASS", md)

    def test_aborted_audit_is_an_error_not_a_pass(self) -> None:
        aborted = {"format": "lv-audit-v1", "trace": "x", "verdict": "error",
                   "error": "malformed trace: line 1: header", "verdicts": [], "findings": []}
        for extra in ((), ("--fail-on-violation",)):
            rc, _md, _sc = _run_scorecard(aborted, *extra)
            self.assertEqual(rc, 2, extra)
        with self.assertRaises(scorecard.ScorecardError):
            scorecard.build_scorecard([("x", aborted)], CAT)

    @unittest.skipUnless(have_oracle() and AUDIT_EXAMPLES.is_dir(), "oracle or audit examples missing")
    def test_real_dirty_outside_writable_trace_fails(self) -> None:
        src = (AUDIT_EXAMPLES / "split_mmio_conformant.jsonl").read_text(encoding="utf-8").splitlines()
        rec = json.loads(src[35])
        self.assertEqual(rec["type"], "split")
        rec["dirty"] = [["0x5000", 16]]  # a device-READABLE buffer
        src[35] = json.dumps(rec)
        with tempfile.TemporaryDirectory() as td:
            trace = Path(td) / "dirty.jsonl"
            trace.write_text("\n".join(src) + "\n", encoding="utf-8")
            with redirect_stdout(io.StringIO()):
                rc = scorecard.main([str(trace), "--out-dir", td, "--oracle", str(oracle_path()),
                                     "--fail-on-violation"])
            self.assertEqual(rc, 1)
            sc = json.loads((Path(td) / "scorecard.json").read_text(encoding="utf-8"))
            clauses = {c["id"]: c for c in sc["queue_clauses"]}
            self.assertEqual(clauses[62]["status"], "violated")
            self.assertEqual(sc["summary"]["verdict"]["result"], "fail")


class MalformedInputTest(unittest.TestCase):
    """M1/M2: every malformed input exits 2 cleanly, never a traceback (exit 1)."""

    def _finding_rc(self, payload: bytes) -> tuple[int, str]:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "f.json"
            p.write_bytes(payload)
            proc = subprocess.run([sys.executable, "-B", str(EXPLAIN_DIR / "lv_explain.py"), "finding", str(p)],
                                  capture_output=True, text=True, check=False)
            return proc.returncode, proc.stderr

    def test_lv_explain_finding_rejects_bad_input(self) -> None:
        cases = {
            "non-utf8": b"\xff\xfe{}",
            "list": b"[1, 2]",
            "string": b'"x"',
            "clauses-int": b'{"layer": "queue", "clauses": 5}',
            "clauses-str": b'{"layer": "queue", "clauses": "22,6"}',
            "requirement-list": b'{"layer": "device", "requirement": ["a"]}',
            "clause-float": b'{"layer": "queue", "clauses": [1.5]}',
            "deep": b"[" * 100000 + b"]" * 100000,
            "bad-json": b"{",
        }
        for name, payload in cases.items():
            with self.subTest(name):
                rc, err = self._finding_rc(payload)
                self.assertEqual(rc, 2, err)
                self.assertNotIn("Traceback", err)
        with redirect_stdout(io.StringIO()):
            self.assertEqual(lv_explain.main(["finding", "/nonexistent/finding.json"]), 2)
        with self.assertRaises(lv_explain.ExplainError):
            lv_explain.explain({"layer": "queue", "clauses": "22,6"}, CAT)

    def test_scorecard_rejects_bad_input(self) -> None:
        base = _synthetic_audit("a")[1]
        bad_docs = {
            "clauses-int": dict(base, verdicts=[{"layer": "queue", "clauses": 5}]),
            "exercised-list": dict(base, exercised=["x"]),
            "exercised-clauses-str": dict(base, exercised={"clauses": "22"}),
            "verdict-str": dict(base, verdicts=["x"]),
            "unknown-verdict": dict(base, verdict="maybe"),
        }
        for name, doc in bad_docs.items():
            with self.subTest(name):
                self.assertEqual(_run_scorecard(doc)[0], 2)
        with tempfile.TemporaryDirectory() as td:
            for name, payload in (("nonutf.json", b"\xff"), ("deep.json", b"[" * 100000),
                                  ("list.json", b"[]")):
                p = Path(td) / name
                p.write_bytes(payload)
                proc = subprocess.run([sys.executable, "-B", str(EXPLAIN_DIR / "scorecard.py"), str(p),
                                       "--stdout", "json"], capture_output=True, text=True, check=False)
                self.assertEqual(proc.returncode, 2, (name, proc.stderr))
                self.assertNotIn("Traceback", proc.stderr)
            with redirect_stdout(io.StringIO()):
                self.assertEqual(scorecard.main([str(Path(td) / "missing.json")]), 2)

    def test_relative_oracle_never_resolves_through_path(self) -> None:
        p = lv_explain.resolve_oracle("./lean_virtio_oracle")
        self.assertTrue(p.is_absolute())
        self.assertEqual(p, (Path.cwd() / "lean_virtio_oracle").resolve())
        with tempfile.TemporaryDirectory() as td:
            # A fake oracle on PATH must never run in place of the missing ./x.
            fake = Path(td) / "bin" / "lean_virtio_oracle"
            fake.parent.mkdir()
            fake.write_text("#!/bin/sh\necho 'CLAUSES 0:shadow'\n", encoding="utf-8")
            fake.chmod(0o755)
            env = dict(os.environ, PATH=f"{fake.parent}:{os.environ.get('PATH', '')}")
            proc = subprocess.run([sys.executable, "-B", str(EXPLAIN_DIR / "lv_explain.py"),
                                   "--oracle", "./lean_virtio_oracle", "catalog", "--verify-oracle"],
                                  cwd=td, env=env, capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 2, proc.stderr)
            self.assertIn(str(Path(td).resolve() / "lean_virtio_oracle"), proc.stderr)

    def test_broken_oracles_exit_2(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            scripts = {"fails": "#!/bin/sh\nexit 3\n", "noexec": "#!/bin/sh\necho hi\n",
                       "garbage": "#!/bin/sh\necho 'CLAUSES zz'\n"}
            for name, body in scripts.items():
                p = Path(td) / name
                p.write_text(body, encoding="utf-8")
                p.chmod(0o644 if name == "noexec" else 0o755)
                with self.subTest(name):
                    with redirect_stdout(io.StringIO()):
                        rc = lv_explain.main(["--oracle", str(p), "catalog", "--verify-oracle"])
                    self.assertEqual(rc, 2)
            slow = Path(td) / "slow"
            slow.write_text("#!/bin/sh\nsleep 5\n", encoding="utf-8")
            slow.chmod(0o755)
            with self.assertRaises(lv_explain.ExplainError):
                lv_explain.oracle_clause_catalog(slow, timeout=0.3)


class ClauseCliTest(unittest.TestCase):
    def _clause(self, cid: str) -> tuple[int, str]:
        buf = io.StringIO()
        with redirect_stdout(buf), contextlib.redirect_stderr(io.StringIO()):
            rc = lv_explain.main(["clause", cid])
        return rc, buf.getvalue()

    def test_synthesized_rule_ids_round_trip(self) -> None:
        for rid, kind in (("mmio.regs.read_value.SHMLenLow", "rule"),
                          ("pci.common.read_value.num_queues", "rule"),
                          ("queue.policy.zero_len_descriptor", "policy"),
                          ("recorder.incomplete_trace", "recorder"),
                          ("clause.22", "clause"),
                          ("transport.notify_before_driver_ok", "tag"),
                          ("queue.init.bad_layout", "rule")):
            with self.subTest(rid):
                rc, out = self._clause(rid)
                self.assertEqual(rc, 0, out)
                self.assertTrue(out.startswith(kind + " "), out)
        rid = "pci.common.read_value.device_feature"  # governed by a requirement
        self.assertEqual(lv_explain.explain_clause(rid, CAT)["requirement"], "pci.common.feature_selectors")
        self.assertEqual(self._clause("no.such.rule")[0], 1)

    def test_inline_error_tags_in_catalog(self) -> None:
        tags = {(e["layer"], e["tag"]): e for e in CAT.error_tags}
        self.assertIn(("transport", "BAD_NOTIFY_BAR"), tags)
        self.assertIn("inline", tags[("transport", "BAD_NOTIFY_BAR")]["families"])
        self.assertIn(("device", "D_QFAULT"), tags)
        self.assertEqual(self._clause("E:BAD_NOTIFY_BAR")[0], 0)

    @unittest.skipUnless(HAVE_SENTENCES, "OASIS sentence inventory unavailable")
    def test_clause_text_omits_listings_and_unifies_sections(self) -> None:
        rc, out = self._clause("22")
        self.assertEqual(rc, 0)
        self.assertNotIn("struct virtq_used_elem", out)
        self.assertIn("C listing / table unit(s) omitted", out)
        rc, out = self._clause("27")
        self.assertIn("\u00a72.7.10.2 (oracle catalog: \u00a72.7.7.1)", out)
        sc = scorecard.build_scorecard([_synthetic_audit("a")], CAT)
        row = {c["id"]: c for c in sc["queue_clauses"]}[27]
        self.assertEqual((row["section"], row["oracle_section"]), ("\u00a72.7.10.2", "\u00a72.7.7.1"))

    def test_missing_sentence_inventory_prints_hint(self) -> None:
        cit = dict(lv_explain.explain_clause(22, CAT))
        cit["sentences"] = [dict(s, text=None, available=False) for s in cit["sentences"]] or [
            {"id": "x", "text": None, "available": False}]
        out = lv_explain.explanation_text(cit)
        self.assertIn("git submodule update --init", out)
        doc = CAT.to_json()
        md = lv_explain.catalog_markdown(dict(doc, sentence_source="unavailable", oasis={}))
        self.assertNotIn("``", md)
        self.assertIn("git submodule update --init", md)
        self.assertNotIn("](#", md)  # no dead viewer links without --viewer-base
        self.assertIn("](https://v/#req-", lv_explain.catalog_markdown(doc, "https://v/"))

    def test_used_len_fault_record_honours_both_sites(self) -> None:
        # Packed fault-15 verdict built from the fault-token record: slot 0 is the fault
        # clause (37) and slot 2 the needs-reset latch (60); neither is dropped (L3).
        rec = {"layer": "queue", "ring": "packed", "outcome": 2, "fault": 15, "err": 0,
               "clauses": [37, 0xFFFF, 60, 56], "reason": "used_len_exceeds_writable_cap"}
        got = lv_explain.violation_clauses(rec, CAT)
        self.assertIn(37, got)
        self.assertIn(60, got)

    @unittest.skipUnless(have_oracle(), "lean_virtio_oracle not built")
    def test_live_clause_catalog_preferred_with_oracle(self) -> None:
        live = lv_explain.load_catalog(None, str(oracle_path()))
        self.assertEqual(live.clause_source, "oracle CLAUSE_CATALOG")
        self.assertEqual(live.queue_clauses, CAT.queue_clauses)


class SentenceFocusTest(unittest.TestCase):
    """H2: only the broken sentence of a violated requirement is marked violated."""

    @unittest.skipUnless(HAVE_SENTENCES, "OASIS sentence inventory unavailable")
    def test_notification_violations_mark_only_matching_sentence(self) -> None:
        must_cases = [
            (False, "If flags is 0, the device MUST send a notification."),
            (True, "If the idx field in the used ring (which determined where that descriptor "
                   "index was placed) was equal to used_event, the device MUST send a notification."),
        ]
        for ev, want in must_cases:
            with self.subTest(reason="missed_must_irq", event_idx=ev):
                sc = scorecard.build_scorecard(
                    [("n", _doc([_irq_verdict("split", "missed_must_irq", event_idx=ev)]))], CAT)
                viol = [s["text"] for s in sc["sentences"] if s["status"] == "violated"]
                self.assertEqual(viol, [want])
                self.assertEqual(sc["summary"]["required_sentences"]["violated"], 1)
                self.assertEqual(sc["violations"][0]["quote"], want)
                self.assertNotIn("ignore", " ".join(viol))
        # Zero-progress spurious_must_not_irq marks no OASIS sentence or requirement violated.
        for ring, ev in (("split", False), ("split", True), ("packed", False)):
            with self.subTest(reason="spurious_must_not_irq", ring=ring, event_idx=ev):
                sc = scorecard.build_scorecard(
                    [("n", _doc([_irq_verdict(ring, "spurious_must_not_irq", event_idx=ev)]))], CAT)
                self.assertEqual([s for s in sc["sentences"] if s["status"] == "violated"], [])
                self.assertEqual(sc["summary"]["requirements"]["violated"], 0)
                self.assertEqual(sc["violations"][0]["quote"], "")

    @unittest.skipUnless(HAVE_SENTENCES, "OASIS sentence inventory unavailable")
    def test_explicit_sentence_focus_wins_and_descriptive_never_violated(self) -> None:
        rec = _irq_verdict("split", "missed_must_irq", event_idx=False,
                           sentence_focus=["must ignore the used_event"])
        sc = scorecard.build_scorecard([("n", _doc([rec]))], CAT)
        self.assertEqual([s["text"] for s in sc["sentences"] if s["status"] == "violated"],
                         ["The device MUST ignore the used_event value."])
        # Packed §2.8.10 has no RFC 2119 sentence: for missed_must_irq the requirement is
        # violated, no descriptive sentence is listed as violated, and the quote is §2.8.10 prose.
        sc = scorecard.build_scorecard([("n", _doc([_irq_verdict("packed", "missed_must_irq")]))], CAT)
        req = {r["id"]: r for r in sc["requirements"]}
        self.assertEqual(req["packed.notify.event_suppression_protocol"]["status"], "violated")
        self.assertEqual([s for s in sc["sentences"] if s["status"] == "violated"], [])
        self.assertIn("expected to consult", sc["violations"][0]["quote"])


class EvidenceGapTest(unittest.TestCase):
    def test_confinement_unobserved_never_marks_write_rules_exercised(self) -> None:
        ok = {"layer": "queue", "line": 2, "ring": "split", "outcome": 0, "clauses": [8, 6, 22, 19],
              "reason": "ok"}
        doc = _doc([ok], verdict="conformant", confinement_unobserved=True,
                   incomplete_notes=["line 2: queue record has `used` but no `descs`"])
        doc["exercised"] = {"clauses": [8, 6, 22, 19], "requirements": ["split.desc.no_write_readable"]}
        rc, md, sc = _run_scorecard(doc, "--fail-on-violation")
        self.assertEqual(rc, 0)
        req = {r["id"]: r for r in sc["requirements"]}
        self.assertEqual(req["split.desc.no_write_readable"]["status"], "unexercised")
        self.assertIn("dirty", req["split.desc.no_write_readable"]["reason"])
        self.assertEqual({c["id"]: c for c in sc["queue_clauses"]}[6]["status"], "unexercised")
        self.assertEqual(sc["summary"]["verdict"]["evidence_gaps"], 2)
        self.assertIn("## Evidence gaps", md)
        # Without the flag the same evidence exercises the rule.
        doc.pop("confinement_unobserved")
        sc = scorecard.build_scorecard([("a", doc)], CAT)
        self.assertNotEqual({r["id"]: r for r in sc["requirements"]}["split.desc.no_write_readable"]["status"],
                            "unexercised")

    def test_recorder_notes_are_gaps_not_violations(self) -> None:
        note = {"layer": "trace", "line": 9, "severity": "warning", "actor": "device",
                "rule_id": "recorder.incomplete_trace", "message": "lv-rec: snapshot capacity exceeded"}
        rc, md, sc = _run_scorecard(_doc([note], verdict="conformant"), "--fail-on-violation")
        self.assertEqual(rc, 0)
        self.assertEqual(sc["unattributed_findings"], [])
        self.assertEqual(sc["evidence_gaps"][0]["message"], "lv-rec: snapshot capacity exceeded")
        self.assertIn("snapshot capacity exceeded", md)


class RenderingTest(unittest.TestCase):
    def test_markdown_scan_layout_and_no_dead_links(self) -> None:
        sc = scorecard.build_scorecard([_fault_audit()], CAT)
        md = scorecard.render_markdown(sc)
        head = md.split("## Coverage", 1)[0]
        self.assertTrue(md.startswith("# Spec Compliance Scorecard\n\n## Verdict: \u274c FAIL"))
        self.assertLess(md.index("## Violations"), md.index("## Coverage"))
        self.assertIn("split.used.len_and_write_bounds", head)
        self.assertNotIn("](#", md)
        self.assertNotIn("\u25cb", md)  # aligned badges only
        self.assertRegex(md, r"queue requirements +[\u2588\u2591]{20} +\d+/\d+")
        # not-observable / unexercised rows and the full clause table are folded.
        self.assertIn("<summary>All 64 queue clauses</summary>", md)
        visible = re.sub(r"<details>.*?</details>", "", md, flags=re.S)
        self.assertNotIn("\u2796 not observable |", visible)
        self.assertNotIn("\u2b1c unexercised |", visible)
        linked = scorecard.render_markdown(sc, "https://viewer.example/")
        self.assertIn("](https://viewer.example/#req-split-used-len_and_write_bounds)", linked)
        # Peer-actor findings are listed once per finding, with every rule they touch.
        peer = md.split("## Peer-actor violations", 1)[1].split("\n## ", 1)[0]
        self.assertEqual(peer.count("`fault:11`"), 1)

    def test_html_report(self) -> None:
        import html.parser

        class Checker(html.parser.HTMLParser):
            VOID = {"meta", "br", "hr", "img", "input", "link"}

            def __init__(self) -> None:
                super().__init__()
                self.stack: list[str] = []
                self.errors: list[str] = []

            def handle_starttag(self, tag, attrs):  # noqa: ANN001
                if tag not in self.VOID:
                    self.stack.append(tag)

            def handle_endtag(self, tag):  # noqa: ANN001
                if not self.stack or self.stack.pop() != tag:
                    self.errors.append(tag)

        for doc, want in ((_fault_audit()[1], "FAIL"), (_doc([], verdict="conformant"), "PASS")):
            sc = scorecard.build_scorecard([("f", doc)], CAT)
            page = scorecard.render_html(sc, "https://viewer.example/")
            chk = Checker()
            chk.feed(page)
            self.assertEqual((chk.errors, chk.stack), ([], []), want)
            self.assertIn(f"Verdict: {want}", page)
            self.assertIn('data-f="s"', page)
            self.assertNotIn("http://", page.replace("https://viewer.example/", ""))
            self.assertLess(len(page.splitlines()), 600)
        self.assertIn('href="https://viewer.example/#req-split-used-len_and_write_bounds"',
                      scorecard.render_html(scorecard.build_scorecard([_fault_audit()], CAT),
                                            "https://viewer.example/"))
        self.assertNotIn("<a href", scorecard.render_html(scorecard.build_scorecard([_fault_audit()], CAT)))
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "a.json"
            p.write_text(json.dumps(_fault_audit()[1]), encoding="utf-8")
            with redirect_stdout(io.StringIO()):
                self.assertEqual(scorecard.main([str(p), "--out-dir", td,
                                                 "--html-out", str(Path(td) / "x.html")]), 0)
            for name in ("scorecard.json", "scorecard.md", "scorecard.html", "x.html"):
                self.assertTrue((Path(td) / name).is_file(), name)


class RegressionFixesTest(unittest.TestCase):
    """Regressions for C-02, C-05, C-06, C-07, and W1..W9 review findings."""

    # -- C-05: compacted clause slots ---------------------------------------------------

    def test_compacted_fault_slots_retain_needs_reset_latch(self) -> None:
        split_rec = {"layer": "queue", "ring": "split", "outcome": 2,
                     "clauses": [13, 53, 51], "fault": 2, "reason": "avail_head_oob"}
        self.assertEqual(lv_explain.violation_clauses(split_rec, CAT), [13, 53])
        packed_rec = {"layer": "queue", "ring": "packed", "outcome": 2,
                      "clauses": [49, 60, 56], "fault": 9, "reason": "invalid_indirect_entry_flags"}
        self.assertEqual(lv_explain.violation_clauses(packed_rec, CAT), [49, 60])

    @unittest.skipUnless(have_oracle() and AUDIT_EXAMPLES.is_dir(), "oracle or audit examples missing")
    def test_real_idle_fault_compacted_slots_e2e(self) -> None:
        src = (AUDIT_EXAMPLES / "split_mmio_conformant.jsonl").read_text(encoding="utf-8").splitlines()
        rec = json.loads(src[35])
        self.assertEqual(rec["type"], "split")
        # Idle driver fault (out-of-range head, no used/dirty, device fails to latch NEEDS_RESET).
        src[35] = json.dumps({
            "type": "split", "queue": 0, "avail_flags": 0, "avail_idx": 2,
            "descs": [], "avail_ring": [{"slot": 1, "head": 999}],
            "used": [], "dirty": [], "irq": False, "needs_reset": False,
        })
        with tempfile.TemporaryDirectory() as td:
            trace = Path(td) / "idle_fault.jsonl"
            trace.write_text("\n".join(src[:36]) + "\n", encoding="utf-8")
            audit_doc = scorecard.audit_trace(trace, str(oracle_path()))
            fault_vs = [v for v in audit_doc["verdicts"] if v.get("reason") == "avail_head_oob"]
            self.assertTrue(fault_vs, audit_doc["verdicts"])
            # lv_audit compacts out 65535 so clause 53 sits at index 1 instead of slot 2.
            self.assertEqual(fault_vs[0]["clauses"], [13, 53, 51])
            self.assertEqual(lv_explain.violation_clauses(fault_vs[0], CAT), [13, 53])
            with redirect_stdout(io.StringIO()):
                rc = scorecard.main([str(trace), "--out-dir", td, "--oracle", str(oracle_path()),
                                     "--fail-on-violation"])
            self.assertEqual(rc, 1)
            sc = json.loads((Path(td) / "scorecard.json").read_text(encoding="utf-8"))
            clauses = {c["id"]: c for c in sc["queue_clauses"]}
            self.assertEqual(clauses[53]["status"], "violated")
            self.assertEqual(sc["summary"]["verdict"]["result"], "fail")

    # -- C-06: viewer_base URL validation -----------------------------------------------

    def test_viewer_base_validation_and_xss_rejection(self) -> None:
        for ok in ("", "https://google.github.io/lean-virtio/", "http://127.0.0.1:8000/v/",
                   "viewer/index.html", "/viewer/", "./viewer/", "viewer/p.html?k=a:b"):
            self.assertEqual(lv_explain.validate_viewer_base(ok), ok)
        bad_urls = [
            "javascript:alert(1)",
            "JAVASCRIPT:alert(1)",
            "javascript://%0aalert(1)",
            "data:text/html,<script>alert(1)</script>",
            "vbscript:msgbox(1)",
            "file:///etc/passwd",
            "http:alert(1)",
            "https://",
            "https://example.com/a b",
            "https://example.com/a)b",
            "java\tscript:alert(1)",
            "\x01javascript:alert(1)",
            "foo:bar/baz",
        ]
        sc = scorecard.build_scorecard([_fault_audit()], CAT)
        cat_doc = CAT.to_json()
        cit = lv_explain.explain_clause(22, CAT)
        for bad in bad_urls:
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    lv_explain.validate_viewer_base(bad)
                with self.assertRaises(ValueError):
                    scorecard.render_html(sc, bad)
                with self.assertRaises(ValueError):
                    scorecard.render_markdown(sc, bad)
                with self.assertRaises(ValueError):
                    lv_explain.catalog_markdown(cat_doc, bad)
                with self.assertRaises(ValueError):
                    lv_explain.explanation_text(cit, bad)
        # CLI rejects invalid --viewer-base and LV_VIEWER_BASE with exit code 2.
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "a.json"
            p.write_text(json.dumps(_synthetic_audit("a")[1]), encoding="utf-8")
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(scorecard.main([str(p), "--out-dir", td,
                                                 "--viewer-base", "javascript:alert(1)"]), 2)
                self.assertEqual(lv_explain.main(["--viewer-base", "javascript:alert(1)",
                                                  "clause", "22"]), 2)
            env = dict(os.environ, LV_VIEWER_BASE="data:text/html,boom")
            for script, argv in ((EXPLAIN_DIR / "scorecard.py", [str(p), "--stdout", "html"]),
                                 (EXPLAIN_DIR / "lv_explain.py", ["clause", "22"])):
                proc = subprocess.run([sys.executable, "-B", str(script), *argv],
                                      env=env, capture_output=True, text=True, check=False)
                self.assertEqual(proc.returncode, 2, (script, proc.stderr))

    # -- C-07: verdict gate loopholes ---------------------------------------------------

    def test_verdict_gate_loopholes_closed(self) -> None:
        # (a) Unknown violated clause id (999) routes to unattributed error and fails.
        unk = {"layer": "queue", "line": 4, "ring": "split", "outcome": 3, "severity": "error",
               "actor": "device", "clauses": [999], "reason": "mystery_reason"}
        rc, _md, sc = _run_scorecard(_doc([unk], verdict="conformant"), "--fail-on-violation")
        self.assertEqual(rc, 1)
        self.assertEqual(sc["summary"]["verdict"]["result"], "fail")
        self.assertEqual(sc["summary"]["verdict"]["unattributed_errors"], 1)
        self.assertTrue(sc["violations"])

        # (b1) Malformed outcome values rejected with exit 2 / ExplainError.
        for bad_out in (True, False, "3", -1, 5, 1.5):
            with self.subTest(outcome=bad_out):
                with self.assertRaises(lv_explain.ExplainError):
                    lv_explain.validate_finding({"layer": "queue", "outcome": bad_out})
                rc_bad, _m, _s = _run_scorecard(_doc([{"layer": "queue", "outcome": bad_out}],
                                                     verdict="conformant"))
                self.assertEqual(rc_bad, 2)

        # (b2) Queue finding with severity="error" and empty violated clauses does not mark
        # clauses conformant-exercised; it routes to unattributed_findings and fails.
        q_err = {"layer": "queue", "line": 5, "ring": "split", "outcome": 0, "severity": "error",
                 "actor": "device", "clauses": [8, 6, 22, 19], "reason": "ok",
                 "message": "unexpected queue error"}
        rc, _md, sc = _run_scorecard(_doc([q_err], verdict="conformant"), "--fail-on-violation")
        self.assertEqual(rc, 1)
        self.assertEqual(sc["summary"]["verdict"]["unattributed_errors"], 1)
        clauses = {c["id"]: c for c in sc["queue_clauses"]}
        for cid in (8, 6, 22, 19):
            self.assertEqual(clauses[cid]["evidence"]["exercised"], 0, cid)
        for cid in (6, 22, 19):
            self.assertEqual(clauses[cid]["status"], "unexercised", cid)

        # (b3) outcome == 4 (protocol_error) fails in both queue and non-queue branches.
        for proto in ({"layer": "queue", "line": 6, "ring": "split", "outcome": 4,
                       "clauses": [8, 6], "reason": "bad_request"},
                      {"layer": "queue", "line": 7, "ring": "split", "outcome": 4,
                       "clauses": [], "reason": "bad_request"},
                      {"layer": "transport", "line": 8, "outcome": 4, "reason": "bad_request"}):
            with self.subTest(proto=proto):
                rc, _md, sc = _run_scorecard(_doc([proto], verdict="conformant"), "--fail-on-violation")
                self.assertEqual(rc, 1)
                self.assertEqual(sc["summary"]["verdict"]["unattributed_errors"], 1)
                self.assertEqual(sc["unattributed_findings"][0]["note"], "protocol_error")
                clauses = {c["id"]: c for c in sc["queue_clauses"]}
                self.assertEqual(clauses[8]["evidence"]["exercised"], 0)
                self.assertEqual(clauses[6]["status"], "unexercised")

        # (c) Missing or null `verdict` rejected as malformed (exit 2).
        missing_v = _doc([], verdict="conformant")
        missing_v.pop("verdict")
        self.assertEqual(_run_scorecard(missing_v)[0], 2)
        self.assertEqual(_run_scorecard(_doc([], verdict=None))[0], 2)

        # (d) Evidence-gap markers never swallow severity=="error" or outcome in (2, 3, 4).
        for disguised in (
            {"layer": "trace", "line": 9, "severity": "error", "actor": "recorder",
             "rule_id": "recorder.incomplete_trace", "incomplete_evidence": True,
             "message": "disguised error"},
            dict(DIRTY_VERDICT, incomplete_evidence=True),
            {"layer": "queue", "line": 10, "ring": "split", "outcome": 4, "severity": "warning",
             "actor": "recorder", "clauses": [8], "incomplete_evidence": True, "reason": "proto"},
        ):
            with self.subTest(disguised=disguised):
                rc, _md, sc = _run_scorecard(_doc([disguised], verdict="conformant"),
                                             "--fail-on-violation")
                self.assertEqual(rc, 1)
                self.assertEqual(sc["summary"]["verdict"]["result"], "fail")

    # -- W1: Markdown escaping, field validation, and HTML safety -----------------------

    def test_markdown_escaping_and_field_validation(self) -> None:
        self.assertEqual(scorecard._md("a|b"), r"a\|b")
        self.assertEqual(scorecard._md("a\\|b"), r"a\\\|b")
        self.assertEqual(scorecard._md("a\r\nb\rc\nd"), "a b c d")
        self.assertEqual(scorecard._code("a`b"), "``a`b``")
        self.assertEqual(scorecard._code("`a`"), "`` `a` ``")
        self.assertEqual(scorecard._code("a\\|b\nc"), r"`a\\\|b c`")
        # Field validation: line, section, subject_actor.
        for bad_finding in (
            {"layer": "queue", "line": True},
            {"layer": "queue", "line": "10"},
            {"layer": "queue", "section": 123},
        ):
            with self.assertRaises(lv_explain.ExplainError):
                lv_explain.validate_finding(bad_finding)
        self.assertEqual(_run_scorecard(_doc([], verdict="conformant", subject_actor="other"))[0], 2)
        self.assertEqual(_run_scorecard(_doc([], verdict="conformant", subject_actor=123))[0], 2)
        # Hostile table values must never split rows or leak raw newlines.
        hostile = {"layer": "transport", "line": None, "severity": "error", "actor": "device",
                   "tag": "R:0", "rule_id": "r`1|2\n3", "section": "2.7|bad\r\nsec",
                   "message": "msg\\|pipe\r\nnewline `tick`"}
        sc = scorecard.build_scorecard([("in|put`x\ny", _doc([hostile], verdict="violations", errors=1))], CAT)
        md = scorecard.render_markdown(sc)
        viol_section = md.split("## Violations", 1)[1].split("\n## ", 1)[0]
        table_lines = [ln for ln in viol_section.splitlines() if ln.startswith("|")]
        self.assertEqual(len(table_lines), 3)  # header, separator, exactly 1 data row
        # Empty lines in HTML card must not emit bare "line(s) ".
        page = scorecard.render_html(sc)
        self.assertNotIn("line(s) ", page)

    # -- W2: PCI/MMIO error-tag attribution ---------------------------------------------

    def test_error_tag_excludes_alignment_snippets_and_filters_transport(self) -> None:
        # PCI E:NOTIFY_INACTIVE_Q must NOT match mmio.queue.size_ready_and_post_enable_immutability.
        ex_pci_ni = lv_explain.explain({"layer": "transport", "transport": "pci",
                                        "tag": "E:NOTIFY_INACTIVE_Q"}, CAT)
        self.assertEqual(ex_pci_ni["primary"]["mapping"], "unmapped")
        self.assertIsNone(ex_pci_ni["primary"]["requirement"])
        self.assertEqual(ex_pci_ni["primary"]["candidates"], [])
        # MMIO E:NOTIFY_INACTIVE_Q still matches the MMIO requirement (from authored alignment note).
        ex_mmio_ni = lv_explain.explain({"layer": "transport", "transport": "mmio",
                                         "tag": "E:NOTIFY_INACTIVE_Q"}, CAT)
        self.assertEqual(ex_mmio_ni["primary"]["requirement"],
                         "mmio.queue.size_ready_and_post_enable_immutability")
        # E:BAD_QSEL must not match queue_reset via incidental `end_line_text` snippets.
        for tr in ("pci", "mmio"):
            ex_qsel = lv_explain.explain({"layer": "transport", "transport": tr,
                                          "tag": "E:BAD_QSEL"}, CAT)
            self.assertEqual(ex_qsel["primary"]["mapping"], "unmapped", tr)
            self.assertIsNone(ex_qsel["primary"]["requirement"], tr)
        # In scorecard, PCI E:NOTIFY_INACTIVE_Q error does not falsely mark MMIO requirement.
        pci_err = {"layer": "transport", "transport": "pci", "line": 3, "severity": "error",
                   "actor": "device", "tag": "E:NOTIFY_INACTIVE_Q", "message": "notify inactive"}
        sc = scorecard.build_scorecard([("p", _doc([pci_err], verdict="violations", errors=1))], CAT)
        req = {r["id"]: r for r in sc["requirements"]}
        self.assertNotEqual(req["mmio.queue.size_ready_and_post_enable_immutability"]["status"], "violated")
        self.assertEqual(sc["summary"]["verdict"]["unattributed_errors"], 1)

    # -- W3: context-clause ambiguities -------------------------------------------------

    def test_context_clause_ambiguities_do_not_leak_onto_violations(self) -> None:
        rec = {"layer": "queue", "line": 36, "ring": "split", "outcome": 3,
               "clauses": [22, 6, 63, 51], "fault": 15, "err": 32,
               "reason": "used_len_exceeds_writable_cap"}
        ex = lv_explain.explain(rec, CAT)
        self.assertEqual(ex["ambiguities"], [])
        # All-context conformant verdict still reports its ambiguities.
        ok = {"layer": "queue", "line": 2, "ring": "split", "outcome": 0,
              "clauses": [8, 6, 22, 19], "reason": "ok"}
        ex_ok = lv_explain.explain(ok, CAT)
        self.assertIn("AMB-01", [a["id"] for a in ex_ok["ambiguities"]])

    # -- W4: missing third_party/virtio-spec rendering ----------------------------------

    def test_missing_oasis_submodule_clean_rendering_and_section_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_root = Path(td)
            (fake_root / "LeanVirtio").symlink_to(REPO_ROOT / "LeanVirtio")
            (fake_root / "traceability" / "ledgers").mkdir(parents=True)
            for p in (REPO_ROOT / "traceability" / "ledgers").glob("*.toml"):
                (fake_root / "traceability" / "ledgers" / p.name).symlink_to(p)
            no_sent_cat = lv_explain.Catalog(fake_root)
            self.assertEqual(no_sent_cat.sentence_source, "unavailable")
            self.assertEqual(no_sent_cat.sentences, {})
            # Clause 22 falls back to oracle_section when r["sections"] is empty.
            cit22 = lv_explain.explain_clause(22, no_sent_cat)
            self.assertEqual(cit22["oasis_section"], "\u00a72.7.8.2")
            self.assertEqual(cit22["oasis_sections"], ["\u00a72.7.8.2"])
            # Sub-clause 63 prints SENTENCES_UNAVAILABLE_HINT in text output.
            txt63 = lv_explain.explanation_text(lv_explain.explain_clause(63, no_sent_cat))
            self.assertIn(lv_explain.SENTENCES_UNAVAILABLE_HINT, txt63)
            # Scorecard MD and HTML render cleanly without empty quotes or headings.
            sc = scorecard.build_scorecard([_synthetic_audit("a")], no_sent_cat)
            md = scorecard.render_markdown(sc)
            page = scorecard.render_html(sc)
            self.assertNotIn("****", md)
            self.assertNotIn("[-] \u201c\u201d", md)
            self.assertIn(lv_explain.SENTENCES_UNAVAILABLE_HINT, md)
            self.assertIn(scorecard._h(lv_explain.SENTENCES_UNAVAILABLE_HINT), page)
            self.assertNotIn("<b></b>", page)
            self.assertNotIn("&ldquo;&rdquo;", page)
            viol_sids = [s["id"] for s in sc["sentences"] if s["status"] == "violated"]
            self.assertTrue(viol_sids)
            for sid in viol_sids:
                self.assertIn(sid, md)
                self.assertIn(sid, page)

    # -- W5: status_order & HTML peer_actor_violations parity ---------------------------

    def test_html_renders_peer_actor_violations_and_status_order_matches(self) -> None:
        sc = scorecard.build_scorecard([_fault_audit()], CAT, subject="device")
        self.assertEqual(sc["status_order"],
                         ["violated", "interpretation-dependent", "conformant-exercised",
                          "not-observable-for-actor", "unexercised"])
        page = scorecard.render_html(sc)
        self.assertIn("Peer-actor violations (not counted against the device)", page)
        self.assertIn("packed.indirect.table_and_chaining_rules", page)
        self.assertIn("<code>clause 49</code>", page)

    # -- W6: --subject driver + outcome == 1 --------------------------------------------

    def test_subject_driver_device_only_bug_passes_and_outcome1_reason(self) -> None:
        dev_bug = {"layer": "queue", "line": 36, "ring": "split", "outcome": 3, "severity": "error",
                   "actor": "device", "clauses": [22, 6, 63, 51], "fault": 15, "err": 32,
                   "reason": "used_len_exceeds_writable_cap"}
        rc, _md, sc = _run_scorecard(_doc([dev_bug], verdict="violations", errors=1),
                                     "--subject", "driver", "--fail-on-violation")
        self.assertEqual(rc, 0)
        self.assertEqual(sc["summary"]["verdict"]["result"], "pass")
        self.assertEqual(sc["summary"]["verdict"]["audit_errors"], 0)
        self.assertEqual(sc["summary"]["verdict"]["inputs_with_violations"], 0)
        # outcome == 1 with reason == "driver_violation_tolerated" must NOT blame slot 0 (c0Base).
        tol = {"layer": "queue", "line": 5, "ring": "split", "outcome": 1, "severity": "note",
               "actor": "driver", "clauses": [8, 6, 22, 19], "fault": 0, "err": 0,
               "reason": "driver_violation_tolerated"}
        rc2, _md2, sc2 = _run_scorecard(_doc([tol], verdict="conformant"),
                                        "--subject", "driver", "--fail-on-violation")
        self.assertEqual(rc2, 0)
        clauses = {c["id"]: c for c in sc2["queue_clauses"]}
        self.assertEqual(clauses[8]["status"], "conformant-exercised")
        self.assertEqual(clauses[8]["evidence"]["violations"], 0)

    # -- W7, W8, W9, S2, Nits -----------------------------------------------------------

    def test_confinement_clause_7_and_duplicate_basenames_and_order_independence(self) -> None:
        # Clause 7 (split.desc.no_write_desc_table) is in confinement_clauses.
        self.assertIn(7, scorecard.confinement_clauses(CAT))
        doc7 = _doc([{"layer": "queue", "line": 2, "ring": "split", "outcome": 0,
                      "clauses": [7, 6, 22, 19], "reason": "ok"}],
                    verdict="conformant", confinement_unobserved=True)
        sc7 = scorecard.build_scorecard([("a", doc7)], CAT)
        self.assertEqual({c["id"]: c for c in sc7["queue_clauses"]}[7]["status"], "unexercised")

        # Duplicate input basenames disambiguated by shortest unique trailing suffix.
        with tempfile.TemporaryDirectory() as td:
            p1 = Path(td) / "dir_a" / "audit.json"
            p2 = Path(td) / "dir_b" / "audit.json"
            p1.parent.mkdir()
            p2.parent.mkdir()
            p1.write_text(json.dumps(_doc([], verdict="conformant")), encoding="utf-8")
            p2.write_text(json.dumps(_doc([], verdict="conformant")), encoding="utf-8")
            with redirect_stdout(io.StringIO()):
                rc = scorecard.main([str(p1), str(p2), "--out-dir", td])
            self.assertEqual(rc, 0)
            sc_dup = json.loads((Path(td) / "scorecard.json").read_text(encoding="utf-8"))
            self.assertEqual([i["name"] for i in sc_dup["inputs"]],
                             ["dir_a/audit.json", "dir_b/audit.json"])

        # Order-independent evidence.exercised counts.
        doc_ex_only = _doc([], verdict="conformant", exercised={"clauses": [8], "requirements": ["lifecycle.status.monotonic_init"]})
        doc_verdict = _doc([{"layer": "queue", "line": 2, "ring": "split", "outcome": 0,
                             "clauses": [8, 6, 22, 19], "reason": "ok"}],
                           verdict="conformant", exercised={"clauses": [8], "requirements": ["lifecycle.status.monotonic_init"]})
        sc_ab = scorecard.build_scorecard([("a", doc_ex_only), ("b", doc_verdict)], CAT)
        sc_ba = scorecard.build_scorecard([("b", doc_verdict), ("a", doc_ex_only)], CAT)
        self.assertEqual({c["id"]: c["evidence"]["exercised"] for c in sc_ab["queue_clauses"]},
                         {c["id"]: c["evidence"]["exercised"] for c in sc_ba["queue_clauses"]})
        self.assertEqual({r["id"]: r["evidence"]["exercised"] for r in sc_ab["requirements"]},
                         {r["id"]: r["evidence"]["exercised"] for r in sc_ba["requirements"]})

    def test_fault_ring_inference_and_nits(self) -> None:
        # _fault_view infers packed ring when `ring` is omitted.
        ex = lv_explain.explain({"layer": "queue", "outcome": 2, "clauses": [49, 60, 56],
                                 "fault": 9, "err": 9, "reason": "invalid_indirect_entry_flags"}, CAT)
        self.assertEqual(ex["fault"]["clause"], 49)
        # Non-ASCII superscript digits do not crash explain_clause.
        for bad_id in ("\u00b2", "clause.\u00b2", "\u0662"):
            res = lv_explain.explain_clause(bad_id, CAT)
            self.assertEqual(res["kind"], "unknown", bad_id)
        # Catalog.clause indexes by id dict (works with sparse ids).
        sparse = lv_explain.Catalog(REPO_ROOT, live_clauses=[(10, "split.used.len_and_write_bounds", "2.7.8.2")])
        self.assertIsNotNone(sparse.clause(10))
        self.assertIsNone(sparse.clause(0))
        # _synthesized_rule uses _audit.read_value_requirement with expected/observed.
        ex_rv = lv_explain.explain({"layer": "transport", "transport": "pci", "tag": "R:0",
                                    "rule_id": "pci.common.read_value.device_status",
                                    "expected": 0, "observed": 1}, CAT)
        self.assertEqual(ex_rv["primary"]["requirement"], "pci.common.device_reset_and_sync")
        # verify_against_oracle checks specSection too.
        with tempfile.TemporaryDirectory() as td:
            fake_oracle = Path(td) / "fake_oracle"
            clauses_line = ",".join(f"{c['id']}:{c['name']}" for c in CAT.queue_clauses)
            lines = [
                "#!/bin/sh",
                "while IFS= read -r req; do",
                f'  if [ "$req" = "CLAUSE_CATALOG" ]; then echo "CLAUSES {clauses_line}";',
                '  else cid="${req#CLAUSE_CATALOG }"; echo "CLAUSE $cid x 9.9.9"; fi',
                "done",
            ]
            fake_oracle.write_text("\n".join(lines) + "\n", encoding="utf-8")
            fake_oracle.chmod(0o755)
            errs = lv_explain.verify_against_oracle(CAT, fake_oracle)
            self.assertTrue(errs)


if __name__ == "__main__":
    unittest.main()
