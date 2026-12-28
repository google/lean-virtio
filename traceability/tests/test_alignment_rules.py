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

"""Positive and negative tests for the viewer traceability rules R8 (alignment),
R9 (rich display parity), R10 (glossary), R11 (walkthrough flows), and R12 (walkthrough unit
coverage), and for the schema_version 2 payload."""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
TRACEABILITY_DIR = TESTS_DIR.parent
LEAN_VIRTIO_DIR = TRACEABILITY_DIR.parent
SPEC_DIR = LEAN_VIRTIO_DIR
BUILD_DIR = LEAN_VIRTIO_DIR / "build"
if str(TRACEABILITY_DIR) not in sys.path:
    sys.path.insert(0, str(TRACEABILITY_DIR))

import check_trace  # noqa: E402
import oasis_tex  # noqa: E402

BASE_ALIGN = """
[[requirements.alignments]]
sentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"
lean_target = "LeanVirtio.SplitIndirectError.unnegotiatedIndirect"
in_decl = "LeanVirtio.walkSplitChainWithIndirect"
"""


class TestAlignmentRules(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.oasis_dir = LEAN_VIRTIO_DIR / "third_party" / "virtio-spec"
        cls.sentences_path = BUILD_DIR / "sentences.json"
        oasis_tex.ensure_sentences_file(cls.oasis_dir, cls.sentences_path)
        cls.requirements_path = TRACEABILITY_DIR / "ledgers"
        cls.virtqueue_req_path = cls.requirements_path / "virtqueue.toml"
        cls.export_path = BUILD_DIR / "export.json"
        cls.base_req = cls.virtqueue_req_path.read_text(encoding="utf-8")
        cls.errs, cls.payload = check_trace.verify_all(
            lean_root=LEAN_VIRTIO_DIR,
            oasis_dir=cls.oasis_dir,
            sentences_path=cls.sentences_path,
            requirements_path=cls.requirements_path,
            export_path=cls.export_path,
        )

    def _payload_with(
        self, req_txt: str, *, extra_files: dict[str, str] | None = None
    ) -> tuple[list[str], dict]:
        with tempfile.TemporaryDirectory() as tmp:
            mut_dir = Path(tmp) / "requirements"
            shutil.copytree(self.requirements_path, mut_dir)
            (mut_dir / "virtqueue.toml").write_text(req_txt, encoding="utf-8")
            for rel_name, content in (extra_files or {}).items():
                dst = mut_dir / rel_name
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_text(content, encoding="utf-8")
            return check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_dir,
                export_path=self.export_path,
            )

    def _run_with(self, req_txt: str, *, extra_files: dict[str, str] | None = None) -> list[str]:
        errs, _ = self._payload_with(req_txt, extra_files=extra_files)
        return errs

    def _with_alignment(self, block: str) -> str:
        # Append to the `split.desc.indirect_negotiated` requirement (branch-mode anchor used by the suite).
        return self.base_req.replace(BASE_ALIGN, BASE_ALIGN + block, 1)

    # --- baseline / payload shape -------------------------------------------------

    def test_baseline_passes_and_payload_is_v2(self) -> None:
        self.assertEqual(self.errs, [])
        p = self.payload
        self.assertEqual(p["schema_version"], 2)
        self.assertGreater(p["counts"]["alignment_required_aligned"], 0)
        expected_rich_ids = {
            s["id"]
            for s in json.loads(self.sentences_path.read_text(encoding="utf-8"))["sentences"]
            if s["unit_kind"] in ("table", "code")
        }
        self.assertEqual(set(p["sentences_display"]), expected_rich_ids)
        self.assertGreaterEqual(len(p["sentences_display"]), 37)
        vq_rich = [
            sid
            for sid in p["sentences_display"]
            if sid.startswith(("split-ring.tex:", "packed-ring.tex:", "virtio-queue.h:"))
        ]
        self.assertEqual(len(vq_rich), 37)
        self.assertGreaterEqual(len(p["glossary"]), 10)
        self.assertEqual(p["counts"]["symbol_index_total"], len(p["symbol_index"]))
        self.assertIn("LeanVirtio.SplitQueueLayoutOk.desc_aligned", p["symbol_index"])
        self.assertTrue(p["symbol_index"]["LeanVirtio.SplitQueueLayoutOk.desc_aligned"]["is_projection"])
        self.assertIsNotNone(p["policy_matrix"])
        self.assertEqual(len(p["policy_matrix"]["columns"]), 2)

    def test_branch_alignment_resolves_to_ilean_usage(self) -> None:
        self.assertIn(BASE_ALIGN, self.base_req)
        req = next(r for r in self.payload["requirements"] if r["id"] == "split.desc.indirect_negotiated")
        hit = next(a for a in req["alignment"] if a["decl"] == "LeanVirtio.SplitIndirectError.unnegotiatedIndirect")
        self.assertEqual(hit["mode"], "branch")
        self.assertEqual(hit["file_rel"], "LeanVirtio/Spec/Virtqueue/Split.lean")
        src_lines = (SPEC_DIR / hit["file_rel"]).read_text(encoding="utf-8").splitlines()
        self.assertIn(".unnegotiatedIndirect", src_lines[hit["line_start"] - 1])
        self.assertIsNotNone(hit["col_start"])

    def test_symbol_refs_only_point_into_index(self) -> None:
        idx = self.payload["symbol_index"]
        for owner in [*self.payload["requirements"], *self.payload.get("flows", [])]:
            for items in owner["roles"].values():
                for d in items:
                    for ref in d.get("refs", []):
                        self.assertIn(ref["c"], idx)
                        self.assertGreaterEqual(ref["line"], d["line_start"])
                        self.assertLessEqual(ref["end_line"], d["line_end"])

    def test_flows_and_kernel_trace_steps_present(self) -> None:
        flows = self.payload.get("flows", [])
        self.assertGreaterEqual(len(flows), 10)
        by_id = {f["id"]: f for f in flows}
        self.assertIn("packed.flow.lifecycle", by_id)
        self.assertIn("split.flow.lifecycle", by_id)
        packed_life = by_id["packed.flow.lifecycle"]
        sids = {s["id"] for s in packed_life["sentences"]}
        self.assertIn("packed-ring.tex:packed-virtqueues#319a43d5", sids)
        spans_319a = [
            a for a in packed_life["alignment"]
            if a["sentence_id"] == "packed-ring.tex:packed-virtqueues#319a43d5"
        ]
        self.assertGreaterEqual(len(spans_319a), 3)
        self.assertTrue(all(a.get("perspective") in check_trace.VALID_FLOW_PERSPECTIVES for a in packed_life["alignment"]))
        wit = packed_life["roles"]["witness"][0]
        self.assertEqual(wit["name"], "LeanVirtio.Strong.witness_packed_coupled_non_pow2_multilap_ooo")
        self.assertGreaterEqual(len(wit.get("trace_steps", [])), 15)
        self.assertEqual(wit["trace_steps"][0]["side"], "driver")
        defect_decls = [d for f in flows for d in f["roles"].get("ambiguity", [])]
        expected_vq_defects = [
            "LeanVirtio.Strong.oasis_defect_12_split_sec_2_7_14_inverted_loop",
            "LeanVirtio.Strong.oasis_defect_13a_packed_sec_2_8_21_1_wrap_cursor_stuck",
            "LeanVirtio.Strong.oasis_defect_13b_packed_duplicate_buffer_id_ooo_desync",
            "LeanVirtio.Strong.oasis_defect_15_packed_desc_event_multislot_skip_loses_wakeup",
            "LeanVirtio.Strong.oasis_defect_16_split_in_order_batch_skips_point_used_event",
        ]
        self.assertEqual(sorted(d["name"] for d in defect_decls), expected_vq_defects)
        vq_defect_decls = [
            d for f in flows if f.get("layer") == "virtqueue" for d in f["roles"].get("ambiguity", [])
        ]
        self.assertEqual(sorted(d["name"] for d in vq_defect_decls), expected_vq_defects)
        supply_bufs = by_id["packed.flow.supply_buffers"]
        self.assertEqual(
            supply_bufs["unit_status"]["packed-ring.tex:implementation-example#cbe62bf2"]["state"],
            "declared",
        )
        self.assertEqual(
            supply_bufs["unit_status"]["packed-ring.tex:implementation-example#cbe62bf2"]["unaligned"]["status"],
            "not-modelled",
        )
        self.assertFalse(
            any(
                a["sentence_id"] == "packed-ring.tex:implementation-example#cbe62bf2"
                for a in supply_bufs["alignment"]
            )
        )
        for d in defect_decls:
            self.assertTrue(d.get("have_bindings") or d.get("eq_rows"), d["name"])

    def test_evidence_shape_matches_statement(self) -> None:
        req = next(r for r in self.payload["requirements"] if r["id"] == "split.layout.max_queue_size")
        shapes = {x["name"]: x["shape"] for x in req["evidence"]["refinements"]}
        self.assertEqual(shapes["LeanVirtio.splitWF_iff_layoutOk"], "iff")
        self.assertTrue(req["evidence"]["has_iff"])
        claims = req["roles"]["obligation"]
        self.assertEqual([d["name"] for d in claims], ["LeanVirtio.split_layout_max_queue_size"])
        self.assertFalse(claims[0]["is_private"])
        self.assertFalse(claims[0]["is_helper"])
        bridge = self.payload["symbol_index"]["LeanVirtio.splitWF_iff_layoutOk"]
        self.assertFalse(bridge["is_private"])
        self.assertTrue(bridge["is_helper"])
        self.assertIn("LeanVirtio.VqConfig.splitWF", {ref["c"] for ref in bridge["refs"]})
        self.assertIn(bridge["name"], {ref["c"] for ref in claims[0]["refs"]})
        wit = self.payload["symbol_index"]["LeanVirtio.neg_split_layout_size_exceeds_max"]
        self.assertFalse(wit["is_private"])
        self.assertTrue(wit["is_helper"])
        self.assertTrue(
            self.payload["symbol_index"]["LeanVirtio.Transport.neg_lifecycle_failed_blocks_progress"]["is_private"]
        )

    # --- R8 negatives ---------------------------------------------------------------

    def test_r8_unknown_target_fails(self) -> None:
        errs = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'lean_target = "LeanVirtio.DoesNotExist"\n'))
        self.assertTrue(any("R8 (Alignment)" in e and "DoesNotExist" in e for e in errs), errs)

    def test_r8_no_usage_inside_in_decl_fails(self) -> None:
        errs = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'lean_target = "LeanVirtio.ChainErr.MidChainUnavailable"\nin_decl = "LeanVirtio.walkSplitChainWithIndirect"\n'))
        self.assertTrue(any("no usage of" in e for e in errs), errs)

    def test_r8_ambiguous_usage_requires_line_text(self) -> None:
        # `SplitDesc.len` is used on several lines of walkSplitChainWithIndirect.
        errs = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'lean_target = "LeanVirtio.SplitDesc.len"\nin_decl = "LeanVirtio.walkSplitChainWithIndirect"\n'))
        self.assertTrue(any("add `line_text`" in e for e in errs), errs)
        errs2 = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'lean_target = "LeanVirtio.SplitDesc.len"\nin_decl = "LeanVirtio.walkSplitChainWithIndirect"\n'
            'line_text = "this line does not exist"\n'))
        self.assertTrue(any("matches 0 usage line(s)" in e for e in errs2), errs2)
        errs3 = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'lean_target = "LeanVirtio.SplitDesc.len"\nin_decl = "LeanVirtio.walkSplitChainWithIndirect"\n'
            'line_text = "let newTotal := totalBytes + d.len.toNat"\n'))
        self.assertFalse(any("R8" in e for e in errs3), errs3)

    def test_r8_non_unique_span_fails(self) -> None:
        errs = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'oasis_span = "e"\nlean_target = "LeanVirtio.SplitIndirectFlagValid"\n'))
        self.assertTrue(any("exactly once" in e for e in errs), errs)

    def test_r8_theorem_in_decl_rejected(self) -> None:
        errs = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'lean_target = "LeanVirtio.SplitIndirectFlagValid"\nin_decl = "LeanVirtio.splitIndirectFlagCheck_iff"\n'))
        self.assertTrue(any("must be a `def`" in e for e in errs), errs)

    def test_r8_unrelated_structure_projection_rejected(self) -> None:
        errs = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'lean_target = "LeanVirtio.PackedQueueLayoutOk.desc_aligned"\n'))
        self.assertTrue(any("parent structure" in e for e in errs), errs)

    def test_r8_foreign_sentence_rejected(self) -> None:
        errs = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:split-virtqueues#30574c13"\n'
            'lean_target = "LeanVirtio.SplitIndirectFlagValid"\n'))
        self.assertTrue(any("not one of the requirement's sentence_ids" in e for e in errs), errs)

    def test_r8_extended_polarities_and_mandatory_inversion_note(self) -> None:
        sid = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"
        target = "LeanVirtio.SplitIndirectFlagValid"

        def align_block(pol: str, note_line: str = "") -> str:
            return (
                f'\n[[requirements.alignments]]\nsentence_id = "{sid}"\n'
                f'lean_target = "{target}"\npolarity = {pol}\n{note_line}'
            )

        # Direct and rejection-branch do not require an inversion note.
        base_len = len(
            next(r for r in self.payload["requirements"] if r["id"] == "split.desc.indirect_negotiated")["alignment"]
        )
        for ok_pol in ('"direct"', '"rejection-branch"'):
            errs, payload = self._payload_with(self._with_alignment(align_block(ok_pol)))
            self.assertEqual(errs, [], f"polarity {ok_pol} should pass without note, got {errs}")
            req = next(r for r in payload["requirements"] if r["id"] == "split.desc.indirect_negotiated")
            self.assertEqual(len(req["alignment"]), base_len + 1)
            expected_pol = json.loads(ok_pol)
            self.assertTrue(
                any(a["decl"] == target and a["polarity"] == expected_pol for a in req["alignment"]),
                req["alignment"],
            )

        # Polarity-inverted values pass with a non-empty note and fail closed without one.
        for inv_pol in ("violation-negated", "positive-guard"):
            errs_ok, payload_ok = self._payload_with(
                self._with_alignment(align_block(f'"{inv_pol}"', 'note = "Explains polarity inversion."\n'))
            )
            self.assertEqual(errs_ok, [], f"polarity {inv_pol} with note should pass, got {errs_ok}")
            req = next(r for r in payload_ok["requirements"] if r["id"] == "split.desc.indirect_negotiated")
            self.assertTrue(
                any(
                    a["decl"] == target
                    and a["polarity"] == inv_pol
                    and a["note"] == "Explains polarity inversion."
                    for a in req["alignment"]
                ),
                req["alignment"],
            )

            errs_missing = self._run_with(self._with_alignment(align_block(f'"{inv_pol}"')))
            self.assertTrue(
                any("R8 (Alignment)" in e and inv_pol in e and "requires a non-empty `note`" in e for e in errs_missing),
                errs_missing,
            )
            errs_blank = self._run_with(self._with_alignment(align_block(f'"{inv_pol}"', 'note = "   "\n')))
            self.assertTrue(
                any("R8 (Alignment)" in e and inv_pol in e and "requires a non-empty `note`" in e for e in errs_blank),
                errs_blank,
            )

        # Unknown or non-string polarity fails cleanly without tracebacks.
        for bad_pol in ('"bogus"', '["direct"]'):
            errs_bad = self._run_with(self._with_alignment(align_block(bad_pol)))
            self.assertTrue(
                any("R8 (Alignment)" in e and "polarity" in e and "must be one of" in e for e in errs_bad),
                errs_bad,
            )

        # Walkthrough alignments enforce the same mandatory note on inverted polarities.
        errs_flow_bad = self._run_with(self._sample(next_extra='polarity = "positive-guard"\n'))
        self.assertTrue(
            any("R11 (Flows)" in e and "positive-guard" in e and "requires a non-empty `note`" in e for e in errs_flow_bad),
            errs_flow_bad,
        )
        errs_flow_ok = self._run_with(
            self._sample(next_extra='polarity = "positive-guard"\nnote = "Positive precondition guards prohibition."\n')
        )
        self.assertEqual(errs_flow_ok, [], errs_flow_ok)

    def test_symbol_index_projection_ref_inheritance_and_r3b_inclusion(self) -> None:
        idx = self.payload["symbol_index"]
        proj_entries = [v for v in idx.values() if v.get("is_projection")]
        proj_with_refs = [v for v in proj_entries if v.get("refs")]
        self.assertGreaterEqual(len(proj_entries), 400)
        self.assertGreaterEqual(len(proj_with_refs), 200)
        for v in proj_with_refs:
            for ref in v["refs"]:
                self.assertIn(ref["c"], idx, v["name"])
                self.assertGreaterEqual(ref["line"], v["line_start"], v["name"])
                self.assertLessEqual(ref["end_line"], v["line_end"], v["name"])

        # All R3b positive/negative witnesses and write-confinement theorems are indexed and carry `refs`.
        role_witness_names = {
            d["name"]
            for r in self.payload["requirements"]
            for d in r["roles"].get("witness", [])
        }
        r3b_hidden_found = False
        for r in self.payload["requirements"]:
            for fld in ("positive_witnesses", "negative_witnesses", "write_confinement_theorems"):
                for w in r.get(fld) or []:
                    self.assertIn(w["name"], idx, f"{r['id']}.{fld} missing from symbol_index: {w['name']}")
                    self.assertIsInstance(w.get("refs"), list, f"{w['name']} missing `refs` list")
                    for ref in w["refs"]:
                        self.assertIn(ref["c"], idx, w["name"])
                        self.assertGreaterEqual(ref["line"], w["line_start"], w["name"])
                        self.assertLessEqual(ref["end_line"], w["line_end"], w["name"])
                    if w["name"] not in role_witness_names:
                        r3b_hidden_found = True
        self.assertTrue(r3b_hidden_found, "Expected previously hidden R3b witnesses to be indexed")

    def test_decl_view_lock_surface_axioms_type_hash_and_additive_enrich_fields(self) -> None:
        idx = self.payload["symbol_index"]
        valid_surfaces = {None, "trust", "theorem", "witness"}
        # Check provenance fields across symbol_index, requirement roles/witnesses, and flow roles.
        for v in idx.values():
            self.assertIn("lock_surface", v)
            self.assertIn(v["lock_surface"], valid_surfaces)
            self.assertIsInstance(v.get("axioms"), list)
            self.assertTrue(all(a in check_trace.ALLOWED_AXIOMS for a in v["axioms"]), v["name"])
            th = v.get("type_hash")
            self.assertIsInstance(th, str, v["name"])
            self.assertEqual(len(th), 8, v["name"])
            self.assertTrue(all(ch in "0123456789abcdef" for ch in th), v["name"])
            if v.get("in_trust_surface"):
                self.assertEqual(v["lock_surface"], "trust", v["name"])

        self.assertEqual(idx["LeanVirtio.MAX_QUEUE_SIZE"]["lock_surface"], "trust")
        self.assertTrue(idx["LeanVirtio.MAX_QUEUE_SIZE"]["in_trust_surface"])
        self.assertEqual(idx["LeanVirtio.splitWF_iff_layoutOk"]["lock_surface"], "theorem")
        self.assertEqual(idx["LeanVirtio.neg_packed_chained_order_wrap_mismatch"]["lock_surface"], "witness")
        self.assertTrue(any(v["lock_surface"] is None for v in idx.values()))

        for r in self.payload["requirements"]:
            for items in [
                *r["roles"].values(),
                r.get("positive_witnesses") or [],
                r.get("negative_witnesses") or [],
                r.get("write_confinement_theorems") or [],
            ]:
                for d in items:
                    self.assertIn(d["lock_surface"], valid_surfaces)
                    self.assertIsInstance(d["axioms"], list)
                    self.assertEqual(len(d["type_hash"]), 8)

        # Direct _decl_view tests for backward-compatible schema-1/2 vs additive Tier 2 Enrich fields.
        minimal_dobj = {
            "name": "LeanVirtio.Sample",
            "userName": "LeanVirtio.Sample",
            "module": "LeanVirtio.Core.Types",
            "kind": "defn",
            "lineStart": None,
            "lineEnd": None,
            "ppType": "Nat",
            "docString": None,
            "typeHash": "deadbeef12345678",
            "axioms": ["propext"],
        }
        v_min = check_trace._decl_view(
            LEAN_VIRTIO_DIR,
            minimal_dobj,
            {},
            lock_surface_by_name={"LeanVirtio.Sample": "trust"},
        )
        self.assertEqual(v_min["lock_surface"], "trust")
        self.assertEqual(v_min["axioms"], ["propext"])
        self.assertEqual(v_min["type_hash"], "deadbeef")
        for opt_k in ("conclusion_tokens", "shape_kind", "trace_runs"):
            self.assertNotIn(opt_k, v_min)

        enriched_dobj = {
            **minimal_dobj,
            "kind": "thm",
            "params": [
                {
                    "name": "x",
                    "type": "Nat",
                    "is_prop": False,
                    "explicit": True,
                    "binder_info": "explicit",
                    "type_tokens": [{"t": "Nat"}],
                }
            ],
            "conclusionTokens": [{"t": "True"}],
            "shapeKind": "equality",
            "traceSteps": [
                {"step": 1, "side": "pci", "action": "a", "outcome": "o", "state_fields": [{"k": "status", "v": "0x0f"}]}
            ],
            "traceRuns": [{"runner": "runPciTrace", "steps": [{"step": 1, "side": "pci", "action": "a", "outcome": "o"}]}],
            "eqRows": [{"fn": "LeanVirtio.Sample", "fn_params": [], "args": [], "op": "≠", "value": "0"}],
        }
        v_enr = check_trace._decl_view(LEAN_VIRTIO_DIR, enriched_dobj, {})
        self.assertEqual(v_enr["params"][0]["binder_info"], "explicit")
        self.assertEqual(v_enr["params"][0]["type_tokens"], [{"t": "Nat"}])
        self.assertEqual(v_enr["conclusion_tokens"], [{"t": "True"}])
        self.assertEqual(v_enr["shape_kind"], "equality")
        self.assertEqual(v_enr["trace_steps"][0]["state_fields"], [{"k": "status", "v": "0x0f"}])
        self.assertEqual(len(v_enr["trace_runs"]), 1)
        self.assertEqual(v_enr["eq_rows"][0]["op"], "≠")

    # --- R10 negatives --------------------------------------------------------------

    def test_r10_unknown_lean_name_fails(self) -> None:
        errs = self._run_with(self.base_req + '\n[[glossary]]\nterm = "Queue Size"\nlean = "LeanVirtio.Nope"\n')
        self.assertTrue(any("R10 (Glossary)" in e and "Nope" in e for e in errs), errs)

    def test_r10_term_absent_from_oasis_fails(self) -> None:
        errs = self._run_with(self.base_req + '\n[[glossary]]\nterm = "zzz-not-in-spec"\nlean = "LeanVirtio.VqConfig.size"\n')
        self.assertTrue(any("do not occur" in e or "neither the term" in e for e in errs), errs)

    # --- R11 negatives --------------------------------------------------------------

    def test_r11_missing_perspective_fails(self) -> None:
        bad = self.base_req + (
            '\n[[flows]]\nid = "split.flow.bad_no_persp"\ntitle = "Bad"\nactor = "driver"\nkind = "protocol"\n'
            'sentence_ids = ["split-ring.tex:split-virtqueues#30728006"]\nsummary = "s"\n'
            'declarations = ["LeanVirtio.SplitSharedRing"]\n'
            'theorems = ["LeanVirtio.Strong.splitDrvSupply_then_devPopAvail_roundtrip"]\n'
            'related_requirements = ["split.avail.monotonic_idx"]\n'
            '[[flows.alignments]]\nsentence_id = "split-ring.tex:split-virtqueues#30728006"\n'
            'lean_target = "LeanVirtio.SplitSharedRing.availRing"\n'
        )
        errs = self._run_with(bad)
        self.assertTrue(any("R11 (Flows)" in e and "missing required `perspective`" in e for e in errs), errs)

    def test_r11_invalid_perspective_fails(self) -> None:
        bad = self.base_req + (
            '\n[[flows]]\nid = "split.flow.bad_persp"\ntitle = "Bad"\nactor = "driver"\nkind = "protocol"\n'
            'sentence_ids = ["split-ring.tex:split-virtqueues#30728006"]\nsummary = "s"\n'
            'declarations = ["LeanVirtio.SplitSharedRing"]\n'
            'theorems = ["LeanVirtio.Strong.splitDrvSupply_then_devPopAvail_roundtrip"]\n'
            'related_requirements = ["split.avail.monotonic_idx"]\n'
            '[[flows.alignments]]\nsentence_id = "split-ring.tex:split-virtqueues#30728006"\n'
            'lean_target = "LeanVirtio.SplitSharedRing.availRing"\nperspective = "bogus"\n'
        )
        errs = self._run_with(bad)
        self.assertTrue(any("R11 (Flows)" in e and "perspective" in e for e in errs), errs)

    def test_r11_missing_or_unlinked_theorems_fail(self) -> None:
        no_thms = self.base_req + (
            '\n[[flows]]\nid = "split.flow.no_thms"\ntitle = "Bad"\nactor = "driver"\nkind = "protocol"\n'
            'sentence_ids = ["split-ring.tex:split-virtqueues#30728006"]\nsummary = "s"\n'
            'declarations = ["LeanVirtio.SplitSharedRing"]\n'
            'related_requirements = ["split.avail.monotonic_idx"]\n'
            '[[flows.alignments]]\nsentence_id = "split-ring.tex:split-virtqueues#30728006"\n'
            'lean_target = "LeanVirtio.SplitSharedRing.availRing"\nperspective = "data-layout"\n'
        )
        errs1 = self._run_with(no_thms)
        self.assertTrue(any("missing required `theorems`" in e for e in errs1), errs1)

        unlinked_thm = self.base_req + (
            '\n[[flows]]\nid = "packed.flow.unlinked_thm"\ntitle = "Bad"\nactor = "driver"\nkind = "protocol"\n'
            'sentence_ids = ["packed-ring.tex:packed-virtqueues#319a43d5"]\nsummary = "s"\n'
            'declarations = ["LeanVirtio.PackedDesc"]\n'
            'theorems = ["LeanVirtio.splitWF_iff_layoutOk"]\n'
            'related_requirements = ["packed.sg.ring_space_before_publish"]\n'
            '[[flows.alignments]]\nsentence_id = "packed-ring.tex:packed-virtqueues#319a43d5"\n'
            'lean_target = "LeanVirtio.PackedDesc"\nperspective = "data-layout"\n'
        )
        errs2 = self._run_with(unlinked_thm)
        self.assertTrue(any("statement does not reference any declaration in `declarations`" in e for e in errs2), errs2)

    def test_r11_witness_without_trace_steps_and_unknown_keys_fail(self) -> None:
        bad = self.base_req + (
            '\n[[flows]]\nid = "packed.flow.bad_wit_keys"\ntitle = "Bad"\nactor = "driver"\nkind = "protocol"\n'
            'sentence_ids = ["packed-ring.tex:packed-virtqueues#319a43d5"]\nsummary = "s"\n'
            'declarations = ["LeanVirtio.PackedDesc"]\n'
            'theorems = ["LeanVirtio.Strong.packedDrvDirectChain_accepted"]\n'
            'witnesses = ["LeanVirtio.pos_packed_indirect_accepts"]\n'
            'related_requirements = ["packed.sg.ring_space_before_publish"]\n'
            'bogus_flow_key = "typo"\n'
            '[[flows.alignments]]\nsentence_id = "packed-ring.tex:packed-virtqueues#319a43d5"\n'
            'lean_target = "LeanVirtio.PackedDesc"\nperspective = "data-layout"\nbogus_align_key = 1\n'
        )
        errs = self._run_with(bad)
        self.assertTrue(any("non-empty kernel-reduced `traceSteps`" in e for e in errs), errs)
        self.assertTrue(any("unknown flow field(s)" in e and "bogus_flow_key" in e for e in errs), errs)
        self.assertTrue(any("unknown alignment field(s)" in e and "bogus_align_key" in e for e in errs), errs)

    def test_r11_role_kind_mismatch_and_unknown_related_req_fail(self) -> None:
        bad = self.base_req + (
            '\n[[flows]]\nid = "packed.flow.bad_roles"\ntitle = "Bad"\nactor = "driver"\nkind = "algorithm"\n'
            'sentence_ids = ["packed-ring.tex:packed-virtqueues#319a43d5"]\nsummary = "s"\n'
            'declarations = ["LeanVirtio.Strong.packedDrvDirectChain_accepted"]\n'
            'theorems = ["LeanVirtio.PackedDesc"]\n'
            'related_requirements = ["packed.does.not.exist"]\n'
            '[[flows.alignments]]\nsentence_id = "packed-ring.tex:packed-virtqueues#319a43d5"\n'
            'lean_target = "LeanVirtio.PackedDesc"\nperspective = "data-layout"\n'
        )
        errs = self._run_with(bad)
        self.assertTrue(any("cannot target `thm`" in e for e in errs), errs)
        self.assertTrue(any("requires `kind == 'thm'`" in e for e in errs), errs)
        self.assertTrue(any("unknown requirement `packed.does.not.exist`" in e for e in errs), errs)

    # --- R11 extensions: range / all-usages anchors, status, unaligned, state_map; R12 ---------

    SAMPLE_FLOW = (
        '\n[[flows]]\nid = "split.flow.sample_ext"\ntitle = "Sample"\nactor = "driver"\nkind = "algorithm"\n'
        'sentence_ids = [\n'
        '  "split-ring.tex:placing-buffers-into-the-descriptor-table#2faf9bf9",\n'
        '  "split-ring.tex:placing-buffers-into-the-descriptor-table#fc6d17d0",\n'
        '  "split-ring.tex:supplying-buffers-to-the-device#32bee4b2",\n'
        ']\nsummary = "s"\n'
        'declarations = ["LeanVirtio.splitDrvBuildDirectChainAux", "LeanVirtio.splitDrvPublishDirectBuffer"]\n'
        'theorems = ["LeanVirtio.Strong.splitDrvDirectChain_accepted"]\n'
        'related_requirements = ["split.avail.monotonic_idx"]\n'
    )
    ALIGN_ADDR = (
        '[[flows.alignments]]\n'
        'sentence_id = "split-ring.tex:placing-buffers-into-the-descriptor-table#2faf9bf9"\n'
        'oasis_span = "Set d.addr to the physical address"\n'
        'lean_target = "LeanVirtio.SplitDesc.addr"\nin_decl = "LeanVirtio.splitDrvBuildDirectChainAux"\n'
        'perspective = "driver-step"\n'
    )
    ALIGN_NEXT = (
        '[[flows.alignments]]\n'
        'sentence_id = "split-ring.tex:placing-buffers-into-the-descriptor-table#fc6d17d0"\n'
        'lean_target = "LeanVirtio.VIRTQ_DESC_F_NEXT"\nin_decl = "LeanVirtio.splitDrvBuildDirectChainAux"\n'
        'perspective = "driver-step"\n'
    )
    UNALIGNED_BARRIER = (
        '[[flows.unaligned]]\nsentence_id = "split-ring.tex:supplying-buffers-to-the-device#32bee4b2"\n'
        'status = "not-modelled"\nnote = "No memory-barrier operation."\n'
    )
    END_LINE = 'end_line_text = "splitDrvBuildDirectChainAux (nextSlot :: restSlots) restSegs"\n'

    def _sample(self, *, addr_extra: str = "all_usages = 2\n", next_extra: str = "", tail: str | None = None) -> str:
        tail = self.UNALIGNED_BARRIER if tail is None else tail
        return self.base_req + self.SAMPLE_FLOW + self.ALIGN_NEXT + next_extra + self.ALIGN_ADDR + addr_extra + tail

    def test_r11_range_all_usages_reading_order_and_coverage_payload(self) -> None:
        errs, payload = self._payload_with(self._sample(next_extra=self.END_LINE + 'status = "abstracted"\nnote = "n"\n'))
        self.assertEqual(errs, [])
        flow = next(f for f in payload["flows"] if f["id"] == "split.flow.sample_ext")
        addr, nxt = flow["alignment"]
        # Markers follow OASIS reading order (`2faf9bf9` precedes `fc6d17d0`), not TOML order.
        self.assertEqual((addr["decl"], addr["marker"], addr["toml_index"]), ("LeanVirtio.SplitDesc.addr", 1, 2))
        self.assertEqual((nxt["decl"], nxt["marker"], nxt["toml_index"]), ("LeanVirtio.VIRTQ_DESC_F_NEXT", 2, 1))
        # `all_usages`: one segment per usage site (both cases of the pattern match), no columns on the bounding range.
        self.assertEqual(len(addr["segments"]), 2)
        self.assertEqual((addr["line_start"], addr["line_end"]), (addr["segments"][0]["line"], addr["segments"][1]["line"]))
        self.assertLess(addr["line_start"], addr["line_end"])
        self.assertIsNotNone(addr["segments"][0]["col_start"])
        # `end_line_text`: whole lines from the usage line down to the quoted line.
        self.assertTrue(nxt["range"])
        self.assertEqual(nxt["line_end"], nxt["line_start"] + 1)
        self.assertIsNone(nxt["col_start"])
        self.assertEqual((nxt["status"], addr["status"]), ("abstracted", "direct"))
        # R12 classification and counts.
        self.assertEqual(flow["coverage"], {"units": 3, "aligned": 2, "requirement": 0, "declared": 1})
        barrier = flow["unit_status"]["split-ring.tex:supplying-buffers-to-the-device#32bee4b2"]
        self.assertEqual(barrier["state"], "declared")
        self.assertEqual(barrier["unaligned"]["status"], "not-modelled")
        base_c, c = self.payload["counts"], payload["counts"]
        self.assertEqual(c["flow_units_total"], base_c["flow_units_total"] + 3)
        self.assertEqual(c["flow_units_aligned"], base_c["flow_units_aligned"] + 2)
        self.assertEqual(c["flow_units_declared_unaligned"], base_c["flow_units_declared_unaligned"] + 1)

    def test_baseline_flow_coverage_is_total_and_ordinals_are_display_only(self) -> None:
        c = self.payload["counts"]
        self.assertEqual(
            c["flow_units_aligned"] + c["flow_units_by_requirement"] + c["flow_units_declared_unaligned"],
            c["flow_units_total"],
        )
        self.assertEqual(c["flow_units_total"], c["flow_sentences_covered"])
        for f in self.payload["flows"]:
            self.assertEqual(set(f["unit_status"]), {u["id"] for u in f["sentences"]}, f["id"])
            self.assertEqual([a["marker"] for a in f["alignment"]], list(range(1, len(f["alignment"]) + 1)), f["id"])
            order = {u["id"]: i for i, u in enumerate(f["sentences"])}
            pos = [order[a["sentence_id"]] for a in f["alignment"]]
            self.assertEqual(pos, sorted(pos), f["id"])
        # Requirement cards keep their authored marker numbers.
        for r in self.payload["requirements"]:
            for a in r["alignment"]:
                self.assertEqual(a["marker"], a["toml_index"], r["id"])
        ords = self.payload["sentences_ordinals"]
        self.assertEqual(ords["split-ring.tex:placing-buffers-into-the-descriptor-table#2faf9bf9"], ["2."])
        self.assertEqual(ords["split-ring.tex:placing-buffers-into-the-descriptor-table#fc6d17d0"], ["(b)"])
        self.assertEqual(ords["split-ring.tex:placing-buffers-into-the-descriptor-table#dfc0474a"], ["5.", "(a)"])
        # A requirement-owned unit records the owning requirement ids (the disposition stays in the requirement).
        owned = [
            st for f in self.payload["flows"] for st in f["unit_status"].values() if st["state"] == "requirement"
        ]
        self.assertEqual(len(owned), c["flow_units_by_requirement"])
        req_ids = {r["id"] for r in self.payload["requirements"]}
        self.assertTrue(all(st["requirements"] and set(st["requirements"]) <= req_ids for st in owned))
        sentences = __import__("json").loads(self.sentences_path.read_text(encoding="utf-8"))["sentences"]
        self.assertTrue(set(ords) <= {s["id"] for s in sentences})
        self.assertFalse(any("ordinal" in s for s in sentences))  # the pinned inventory is untouched

    def test_r12_unit_without_alignment_requirement_or_reason_fails(self) -> None:
        errs = self._run_with(self._sample(tail=""))
        hits = [e for e in errs if e.startswith("R12 (Coverage)")]
        self.assertEqual(len(hits), 1, errs)
        self.assertIn("split.flow.sample_ext", hits[0])
        self.assertIn("#32bee4b2", hits[0])
        # Dropping one reason from a real walkthrough is caught too.
        marker = '[[flows.unaligned]]\n'
        self.assertIn(marker, self.base_req)
        i = self.base_req.index(marker)
        j = self.base_req.index("\n\n", i)
        errs2 = self._run_with(self.base_req[:i] + self.base_req[j + 2 :])
        self.assertEqual(len([e for e in errs2 if e.startswith("R12 (Coverage)")]), 1, errs2)

    def test_r11_anchor_extension_negatives(self) -> None:
        def errs_for(**kw: str) -> list[str]:
            return [e for e in self._run_with(self._sample(**kw)) if "split.flow.sample_ext" in e]

        # The target is used in both cases of the match: one must be picked, or all claimed.
        self.assertTrue(any("add `line_text`" in e and "all_usages = 2" in e for e in errs_for(addr_extra="")))
        # The stated count must match: a usage added or removed later fails the build instead of
        # silently changing what the alignment claims.
        self.assertTrue(any("`all_usages = 3` but" in e and "2 site(s)" in e for e in errs_for(addr_extra="all_usages = 3\n")))
        for bad in ("true", "1", '"2"'):
            self.assertTrue(
                any("`all_usages` must be the expected number of usage sites" in e for e in errs_for(addr_extra=f"all_usages = {bad}\n")),
                bad,
            )
        self.assertTrue(any("excludes `line_text`" in e for e in errs_for(addr_extra='all_usages = 2\nline_text = "x"\n')))
        # Wrongly typed values are reported as errors, not tracebacks.
        self.assertTrue(any("must be one of" in e for e in errs_for(next_extra='status = ["abstracted"]\n')))
        self.assertTrue(any("matches 0 line(s)" in e for e in errs_for(next_extra='end_line_text = "no such line"\n')))
        self.assertTrue(any("precedes the aligned usage" in e for e in errs_for(next_extra='end_line_text = "| [], _ => []"\n')))
        self.assertTrue(any("status 'vague' must be one of" in e for e in errs_for(next_extra='status = "vague"\n')))
        self.assertTrue(any("requires a `note`" in e for e in errs_for(next_extra='status = "abstracted"\n')))
        # `end_line_text` needs a branch alignment; `status` belongs to walkthroughs only.
        no_decl = self.base_req + self.SAMPLE_FLOW + self.ALIGN_NEXT + self.ALIGN_ADDR.replace(
            'lean_target = "LeanVirtio.SplitDesc.addr"\nin_decl = "LeanVirtio.splitDrvBuildDirectChainAux"\n',
            'lean_target = "LeanVirtio.splitDrvBuildDirectChainAux"\nend_line_text = "x"\n',
        ) + self.UNALIGNED_BARRIER
        self.assertTrue(any("`end_line_text` requires `in_decl`" in e for e in self._run_with(no_decl)))
        req_status = self._run_with(self._with_alignment(
            '\n[[requirements.alignments]]\nsentence_id = "split-ring.tex:drv-indirect-descriptors#b4a5a29d"\n'
            'lean_target = "LeanVirtio.SplitIndirectFlagValid"\nstatus = "abstracted"\nnote = "n"\n'))
        self.assertTrue(any("R8 (Alignment)" in e and "only valid on `[[flows.alignments]]`" in e for e in req_status), req_status)

    def test_r11_unaligned_and_state_map_negatives(self) -> None:
        sid_barrier = "split-ring.tex:supplying-buffers-to-the-device#32bee4b2"
        sid_addr = "split-ring.tex:placing-buffers-into-the-descriptor-table#2faf9bf9"

        def errs_for(tail: str) -> list[str]:
            return [e for e in self._run_with(self._sample(tail=tail)) if "split.flow.sample_ext" in e]

        def un(sid: str, body: str) -> str:
            return f'[[flows.unaligned]]\nsentence_id = "{sid}"\n{body}'

        self.assertTrue(any("status 'skip' must be one of" in e for e in errs_for(un(sid_barrier, 'status = "skip"\nnote = "n"\n'))))
        self.assertTrue(any("must be one of" in e for e in errs_for(un(sid_barrier, 'status = ["narrative"]\n'))))
        self.assertTrue(any("not one of the flow's sentence_ids" in e
                            for e in errs_for(self.UNALIGNED_BARRIER + '[[flows.unaligned]]\nsentence_id = ["x"]\nstatus = "narrative"\n')))
        self.assertTrue(any("requires `by` to name an aligned" in e
                            for e in errs_for(un(sid_barrier, 'status = "subsumed"\nby = ["x"]\nnote = "n"\n'))))
        self.assertTrue(any("requires a `note`" in e for e in errs_for(un(sid_barrier, 'status = "not-modelled"\n'))))
        self.assertEqual(errs_for(un(sid_barrier, 'status = "narrative"\n')), [])  # narrative needs no note
        self.assertTrue(any("requires `by` to name an aligned" in e for e in errs_for(un(sid_barrier, 'status = "subsumed"\nnote = "n"\n'))))
        self.assertTrue(any("requires `by` to name an aligned" in e
                            for e in errs_for(un(sid_barrier, f'status = "subsumed"\nby = "{sid_barrier}"\nnote = "n"\n'))))
        self.assertEqual(errs_for(un(sid_barrier, f'status = "subsumed"\nby = "{sid_addr}"\nnote = "n"\n')), [])
        self.assertTrue(any("`by` is only valid with status `subsumed`" in e
                            for e in errs_for(un(sid_barrier, f'status = "narrative"\nby = "{sid_addr}"\n'))))
        self.assertTrue(any("already has a `[[flows.alignments]]` entry" in e
                            for e in errs_for(self.UNALIGNED_BARRIER + un(sid_addr, 'status = "narrative"\n'))))
        self.assertTrue(any("duplicate unaligned entry" in e for e in errs_for(self.UNALIGNED_BARRIER + self.UNALIGNED_BARRIER)))
        self.assertTrue(any("not one of the flow's sentence_ids" in e
                            for e in errs_for(self.UNALIGNED_BARRIER + un("split-ring.tex:split-virtqueues#30728006", 'status = "narrative"\n'))))
        self.assertTrue(any("unknown unaligned field(s)" in e for e in errs_for(un(sid_barrier, 'status = "narrative"\nreason = "x"\n'))))

        def sm(body: str) -> str:
            return self.UNALIGNED_BARRIER + "[[flows.state_map]]\n" + body

        ok_errs, payload = self._payload_with(self._sample(tail=sm('oasis_term = "d.addr"\nlean = "LeanVirtio.SplitDesc.addr"\n')))
        self.assertEqual(ok_errs, [])
        flow = next(f for f in payload["flows"] if f["id"] == "split.flow.sample_ext")
        self.assertEqual(flow["state_map"], [{"oasis_term": "d.addr", "lean": "LeanVirtio.SplitDesc.addr", "note": None}])
        self.assertIn("LeanVirtio.SplitDesc.addr", payload["symbol_index"])
        self.assertTrue(any("must occur verbatim in a unit of this flow" in e
                            for e in errs_for(sm('oasis_term = "zzz-absent"\nlean = "LeanVirtio.SplitDesc.addr"\n'))))
        self.assertTrue(any("is not an exported declaration" in e
                            for e in errs_for(sm('oasis_term = "d.addr"\nlean = "LeanVirtio.Nope"\n'))))
        self.assertTrue(any("neither one of the flow's `declarations`" in e
                            for e in errs_for(sm('oasis_term = "d.addr"\nlean = "LeanVirtio.PackedQueueLayoutOk"\n'))))
        self.assertTrue(any("unknown state_map field(s)" in e
                            for e in errs_for(sm('oasis_term = "d.addr"\nlean = "LeanVirtio.SplitDesc.addr"\nkind = "x"\n'))))

    def test_r11_related_flows_validation_and_passthrough(self) -> None:
        def flow_with_rel(rel_line: str) -> str:
            head = self.SAMPLE_FLOW + rel_line
            return self.base_req + head + self.ALIGN_NEXT + self.ALIGN_ADDR + "all_usages = 2\n" + self.UNALIGNED_BARRIER

        # Omitting `related_flows` defaults to an empty list.
        errs_default, p_default = self._payload_with(flow_with_rel(""))
        self.assertEqual(errs_default, [], errs_default)
        fl_default = next(f for f in p_default["flows"] if f["id"] == "split.flow.sample_ext")
        self.assertEqual(fl_default["related_flows"], [])

        # Valid targets pass and preserve exact authored order.
        errs_ok, p_ok = self._payload_with(
            flow_with_rel('related_flows = ["packed.flow.lifecycle", "split.flow.lifecycle"]\n')
        )
        self.assertEqual(errs_ok, [], errs_ok)
        fl_ok = next(f for f in p_ok["flows"] if f["id"] == "split.flow.sample_ext")
        self.assertEqual(fl_ok["related_flows"], ["packed.flow.lifecycle", "split.flow.lifecycle"])

        # Self-loops, unknown IDs, duplicates, and malformed values fail closed.
        errs_self = self._run_with(flow_with_rel('related_flows = ["split.flow.sample_ext"]\n'))
        self.assertTrue(any("R11 (Flows)" in e and "cannot reference itself" in e for e in errs_self), errs_self)

        errs_unknown = self._run_with(flow_with_rel('related_flows = ["split.flow.does_not_exist"]\n'))
        self.assertTrue(any("R11 (Flows)" in e and "unknown flow `split.flow.does_not_exist`" in e for e in errs_unknown), errs_unknown)

        errs_dup = self._run_with(flow_with_rel('related_flows = ["split.flow.lifecycle", "split.flow.lifecycle"]\n'))
        self.assertTrue(any("R11 (Flows)" in e and "duplicate entries" in e for e in errs_dup), errs_dup)

        for bad in ('"split.flow.lifecycle"', '[""]', "[123]"):
            errs_bad = self._run_with(flow_with_rel(f"related_flows = {bad}\n"))
            self.assertTrue(any("R11 (Flows)" in e and "`related_flows` must be a list of flow IDs" in e for e in errs_bad), errs_bad)

    # --- Multi-domain Transport flow & requirement validation ------------------------

    def test_r11_multi_domain_transport_flows_and_requirements(self) -> None:
        # All 5 canonical Transport domains are accepted for `<domain>.flow.<slug>` and
        # classify cleanly into `layer = "transport"` (never misfiled into `"packed"`).
        domain_decls = {
            "lifecycle": ("LeanVirtio.Transport.stepLifecycle", "LeanVirtio.Transport.stepLifecycle_iff_rel"),
            "config": ("LeanVirtio.Transport.ConfigSpaceState.accessValid", "LeanVirtio.Transport.configAccessValid_iff"),
            "bridge": ("LeanVirtio.Transport.canStepBridgedQueue", "LeanVirtio.Transport.canStepBridgedQueue_iff"),
            "pci": ("LeanVirtio.Transport.stepPci", "LeanVirtio.Transport.stepPci_queueEnable_ok_iff"),
            "mmio": ("LeanVirtio.Transport.stepMmio", "LeanVirtio.Transport.stepMmio_queueReady_ok_iff"),
        }
        self.assertEqual(tuple(domain_decls.keys()), check_trace.TRANSPORT_DOMAINS)
        transport_blocks = ['schema_version = 1\n']
        for dom, (decl_nm, thm_nm) in domain_decls.items():
            transport_blocks.append(
                f'\n[[requirements]]\n'
                f'id = "{dom}.probe.sample"\n'
                f'title = "Sample {dom} requirement (§4.1.5.1.2.1)"\n'
                f'actor = "device"\n'
                f'modality = "may"\n'
                f'disposition = "out-of-scope"\n'
                f'sentence_ids = ["split-ring.tex:split-virtqueues#3013f244"]\n'
                f'rationale = "Synthetic multi-domain probe citing §4.1.4.3 and §4.2.2."\n'
                f'\n[[flows]]\n'
                f'id = "{dom}.flow.probe"\n'
                f'title = "Sample {dom} walkthrough (§4.1.5.1.2.1)"\n'
                f'actor = "coupled"\n'
                f'kind = "protocol"\n'
                f'sentence_ids = ["split-ring.tex:split-virtqueues#30728006"]\n'
                f'summary = "Synthetic multi-domain flow probe (§4.1.5.1.2.2)."\n'
                f'declarations = ["{decl_nm}"]\n'
                f'theorems = ["{thm_nm}"]\n'
                f'related_requirements = ["{dom}.probe.sample"]\n'
                f'[[flows.alignments]]\n'
                f'sentence_id = "split-ring.tex:split-virtqueues#30728006"\n'
                f'lean_target = "{decl_nm}"\n'
                f'perspective = "coupled-step"\n'
            )
        errs, payload = self._payload_with(
            self.base_req,
            extra_files={"transport_probe.toml": "".join(transport_blocks)},
        )
        self.assertEqual(errs, [], f"Expected zero errors for canonical Transport domains, got {errs}")
        req_by_id = {r["id"]: r for r in payload["requirements"]}
        flow_by_id = {f["id"]: f for f in payload["flows"]}
        for dom, (decl_nm, _thm_nm) in domain_decls.items():
            self.assertEqual(req_by_id[f"{dom}.probe.sample"]["domain"], dom)
            self.assertEqual(req_by_id[f"{dom}.probe.sample"]["layer"], "transport")
            self.assertEqual(flow_by_id[f"{dom}.flow.probe"]["domain"], dom)
            self.assertEqual(flow_by_id[f"{dom}.flow.probe"]["layer"], "transport")
            self.assertTrue(flow_by_id[f"{dom}.flow.probe"]["has_iff"])
            self.assertIn(decl_nm, payload["symbol_index"])
        baseline_transport_reqs = self.payload["counts"]["requirements_by_layer"].get("transport", 0)
        baseline_transport_flows = self.payload["counts"]["flows_by_layer"].get("transport", 0)
        self.assertEqual(
            payload["counts"]["requirements_by_layer"]["transport"],
            baseline_transport_reqs + len(check_trace.TRANSPORT_DOMAINS),
        )
        self.assertEqual(
            payload["counts"]["flows_by_layer"]["transport"],
            baseline_transport_flows + len(check_trace.TRANSPORT_DOMAINS),
        )

        # Unknown flow domain or empty slug after `.flow.` MUST fail R11.
        for bad_fid in ("bogus.flow.sample", "pci.flow."):
            bad_toml = (
                'schema_version = 1\n'
                f'[[flows]]\nid = "{bad_fid}"\ntitle = "Bad"\nactor = "driver"\nkind = "protocol"\n'
                'sentence_ids = ["split-ring.tex:split-virtqueues#30728006"]\nsummary = "s"\n'
                'declarations = ["LeanVirtio.Transport.stepPci"]\n'
                'theorems = ["LeanVirtio.Transport.stepPci_queueEnable_ok_iff"]\n'
                'related_requirements = ["split.avail.monotonic_idx"]\n'
                '[[flows.alignments]]\nsentence_id = "split-ring.tex:split-virtqueues#30728006"\n'
                'lean_target = "LeanVirtio.Transport.stepPci"\nperspective = "coupled-step"\n'
            )
            bad_errs = self._run_with(self.base_req, extra_files={"bad_flow.toml": bad_toml})
            self.assertTrue(
                any("R11 (Flows)" in e and bad_fid in e for e in bad_errs),
                f"Expected R11 flow prefix error for {bad_fid!r}, got {bad_errs}",
            )

    # --- R9 -------------------------------------------------------------------------

    def test_r9_parity_detects_tampering(self) -> None:
        import oasis_tex  # noqa: PLC0415

        sentences = {s["id"]: s for s in __import__("json").loads(self.sentences_path.read_text(encoding="utf-8"))["sentences"]}
        errs: list[str] = []
        display = check_trace._check_rich_display(self.oasis_dir, sentences, errs)
        self.assertEqual(errs, [])
        sid, html_text = next(iter(sorted(display.items())))
        self.assertEqual(oasis_tex.plain_text(html_text), sentences[sid]["text"])
        tampered = {**sentences, sid: {**sentences[sid], "text": sentences[sid]["text"] + " X"}}
        errs2: list[str] = []
        check_trace._check_rich_display(self.oasis_dir, tampered, errs2)
        self.assertTrue(any("R9 (Display)" in e and sid in e for e in errs2), errs2)

    def test_orphan_and_inactive_ilean_files_are_ignored(self) -> None:
        """Stale `.ilean` artifacts from moved/deleted modules must not double usage counts."""
        real_ilean_root = LEAN_VIRTIO_DIR / ".lake" / "build" / "lib" / "lean"
        split_ilean = real_ilean_root / "LeanVirtio" / "Spec" / "Virtqueue" / "Split.ilean"
        self.assertTrue(split_ilean.is_file(), f"missing {split_ilean}")

        with tempfile.TemporaryDirectory(prefix="test-orphan-ilean-") as tmp:
            fake_root = Path(tmp) / "pkg"
            fake_root.mkdir()
            shutil.copy2(LEAN_VIRTIO_DIR / "LeanVirtio.lean", fake_root / "LeanVirtio.lean")
            shutil.copy2(LEAN_VIRTIO_DIR / "README.md", fake_root / "README.md")
            src_lv = fake_root / "LeanVirtio"
            shutil.copytree(LEAN_VIRTIO_DIR / "LeanVirtio", src_lv)

            fake_ilean_root = fake_root / ".lake" / "build" / "lib" / "lean"
            for p in real_ilean_root.rglob("*.ilean"):
                dst = fake_ilean_root / p.relative_to(real_ilean_root)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.symlink_to(p)

            # 1. Orphan `.ilean` from a moved/deleted module sharing the same declaration names.
            split_data = json.loads(split_ilean.read_text(encoding="utf-8"))
            orphan_data = {**split_data, "module": "LeanVirtio.Legacy.MovedSplit"}
            orphan_path = fake_ilean_root / "LeanVirtio" / "Legacy" / "MovedSplit.ilean"
            orphan_path.parent.mkdir(parents=True, exist_ok=True)
            orphan_path.write_text(json.dumps(orphan_data), encoding="utf-8")

            # 2. Orphan `.ilean` with an incompatible version number (no `.lean` file).
            bad_ver_path = fake_ilean_root / "LeanVirtio" / "Legacy" / "OldVersion.ilean"
            bad_ver_path.write_text(json.dumps({"version": 999, "module": "LeanVirtio.Legacy.OldVersion"}), encoding="utf-8")

            # 3. Inactive `.ilean` whose `.lean` exists on disk, but is not exported in export.json.
            (src_lv / "InactiveScratch.lean").write_text("-- inactive scratch\n", encoding="utf-8")
            inactive_data = {**split_data, "module": "LeanVirtio.InactiveScratch"}
            (fake_ilean_root / "LeanVirtio" / "InactiveScratch.ilean").write_text(
                json.dumps(inactive_data), encoding="utf-8"
            )

            # Full verify_all passes with zero errors despite all three stale `.ilean` files.
            errs, payload = check_trace.verify_all(
                lean_root=fake_root,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=self.export_path,
            )
            self.assertEqual(errs, [], f"Expected zero errors with stale .ilean artifacts, got: {errs[:10]}")
            req = next(r for r in payload["requirements"] if r["id"] == "split.desc.indirect_negotiated")
            hit = next(a for a in req["alignment"] if a["decl"] == "LeanVirtio.SplitIndirectError.unnegotiatedIndirect")
            self.assertEqual(hit["file_rel"], "LeanVirtio/Spec/Virtqueue/Split.lean")

            # Even without active_modules, `_load_ilean_refs` skips orphan `.ilean` files missing `.lean`.
            (src_lv / "InactiveScratch.lean").unlink()
            (fake_ilean_root / "LeanVirtio" / "InactiveScratch.ilean").unlink()
            ilean_errs, usages = check_trace._load_ilean_refs(fake_root)
            self.assertEqual(ilean_errs, [])
            hits = [
                u for u in usages.get("LeanVirtio.SplitIndirectError.unnegotiatedIndirect", [])
                if u["parent"] == "LeanVirtio.walkSplitChainWithIndirect"
            ]
            self.assertEqual(len(hits), 1)
            self.assertEqual(hits[0]["module"], "LeanVirtio.Spec.Virtqueue.Split")


if __name__ == "__main__":
    unittest.main()
