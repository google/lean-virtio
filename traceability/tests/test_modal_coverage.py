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

"""Unit and fail-closed tests for per-span modal classification (R2 Modal)."""

from __future__ import annotations

import copy, json, sys, tempfile, unittest
from pathlib import Path

TRACEABILITY_DIR = Path(__file__).resolve().parent.parent
OASIS_DIR = TRACEABILITY_DIR.parent / "third_party" / "virtio-spec"
if str(TRACEABILITY_DIR) not in sys.path:
    sys.path.insert(0, str(TRACEABILITY_DIR))

import check_trace  # noqa: E402
import oasis_tex  # noqa: E402


def _req(rid: str, sid: str, actor: str, modality: str, disp: str = "formalized", **kw) -> dict:
    key = "rationale" if disp in {"gap", "out-of-scope"} else "summary"
    return {"id": rid, "title": rid, "actor": actor, "modality": modality, "disposition": disp, "sentence_ids": [sid], key: f"Text for {rid}.", **kw}


def _decl(name: str, kind: str = "defn", pp_type: str = "Prop", deps: list[str] | None = None) -> dict:
    return {
        "name": name, "userName": name.rsplit(".", 1)[-1], "module": "LeanVirtio.Spec.Synthetic",
        "kind": kind, "lineStart": 1, "lineEnd": 1, "ppType": pp_type, "docString": name,
        "axioms": [], "usesNativeDecide": False, "isPartial": False, "isUnsafe": False,
        "isExtern": False, "implementedBy": None, "isInternal": False,
        "typeDeps": list(deps or []), "valueDeps": [], "shape": "non_iff",
    }


def _run_verify(sdoc: dict, reqs: dict[str, dict], decls: list[dict]) -> tuple[list[str], dict]:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        (t / "oasis").mkdir()
        (t / "ledgers").mkdir()
        sp, ep = t / "sentences.json", t / "export.json"
        sp.write_text(json.dumps(sdoc), encoding="utf-8")
        ep.write_text(json.dumps({"modules": [], "declarations": decls, "oasisTags": [], "oasisConditionTags": []}), encoding="utf-8")
        lines = ["schema_version = 1", ""]
        for r in reqs.values():
            lines.append("[[requirements]]")
            lines.extend(f"{k} = {json.dumps(v)}" for k, v in r.items() if k != "alignments")
            lines.append("")
        (t / "ledgers" / "syn.toml").write_text("\n".join(lines), encoding="utf-8")
        orig_ex, orig_il = check_trace._extract_sentences, check_trace._load_ilean_refs
        check_trace._extract_sentences, check_trace._load_ilean_refs = (lambda _d: sdoc), (lambda _r, active_modules=None: ([], {}))
        try:
            return check_trace.verify_all(lean_root=t, oasis_dir=t / "oasis", sentences_path=sp, requirements_path=t / "ledgers", export_path=ep)
        finally:
            check_trace._extract_sentences, check_trace._load_ilean_refs = orig_ex, orig_il


class TestModalSpanCoverage(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.payload = oasis_tex.extract_sentences_payload(OASIS_DIR)
        cls.by_id = {s["id"]: s for s in cls.payload["sentences"]}
        cls.by_sid: dict[str, list[dict]] = {}
        for r in check_trace.load_requirements_doc(TRACEABILITY_DIR / "ledgers")["requirements"]:
            for sid in r.get("sentence_ids", []):
                cls.by_sid.setdefault(sid, []).append(r)

    def _fixture(self) -> tuple[dict, dict[str, dict], list[dict]]:
        ids = [
            "content.tex:drv-device-configuration-space#23e66168",  # §2.5.1 MUST NOT + SHOULD
            "content.tex:dev-device-suspend#072ab70e",              # §3.4.2 inherited SHOULD
            "split-ring.tex:dev-the-virtqueue-descriptor-table#24faf1d1",  # §2.7.5.1 MUST NOT + SHOULD NOT + diagnostic MAY
            "content.tex:drv-feature-bits#14338c17",                # §2.2.1 inherited MUST + MUST NOT
            "content.tex:exporting-objects#8629b4b0",               # §2.11 OOS RECOMMENDED
            "packed-ring.tex:next-flag-descriptor-chaining#a27435dd",  # §2.8.6 lowercase should
        ]
        sents = [self.by_id[i] for i in ids]
        sdoc = {
            "schema_version": 1, "oasis": self.payload["oasis"], "sentences": sents,
            "sections": [{"label": s["section_label"], "number": s["section"], "title": s["section_title"], "file": s["file"], "tex_label": "syn", "line": 1, "section_kind": s["section_kind"]} for s in sents],
            "counts": {"total_units": len(sents), "required_total": len(sents), "required_normative": 5, "required_descriptive": 1},
        }
        decls = [_decl("LeanVirtio.CfgS"), _decl("LeanVirtio.CfgP", "thm", "LeanVirtio.CfgS = true", ["LeanVirtio.CfgS"]), _decl("LeanVirtio.CfgN", "thm", "LeanVirtio.CfgS = false", ["LeanVirtio.CfgS"])]
        reqs = {
            "cfg.must": _req("cfg.must", ids[0], "driver", "must_not", alignments=[{"sentence_id": ids[0], "oasis_span": "MUST NOT assume"}]),
            "cfg.should": _req("cfg.should", ids[0], "driver", "should", positive_witnesses=["LeanVirtio.CfgP"], negative_witnesses=["LeanVirtio.CfgN"], alignments=[{"sentence_id": ids[0], "oasis_span": "read device configuration space fields like so"}]),
            "susp.wait": _req("susp.wait", ids[1], "device", "should", "gap"),
            "diag.must": _req("diag.must", ids[2], "device", "must_not"),
            "diag.should_not": _req("diag.should_not", ids[2], "device", "should_not"),
            "feat.pair": _req("feat.pair", ids[3], "driver", "must_not"),
            "oos.uuid": _req("oos.uuid", ids[4], "device", "should", "out-of-scope"),
            "packed.next": _req("packed.next", ids[5], "driver", "should", "interpretation"),
        }
        return sdoc, reqs, decls

    def _modal(self, sdoc: dict, reqs: dict[str, dict]) -> tuple[list[str], dict]:
        errs: list[str] = []
        cov = check_trace._check_modal_span_coverage({s["id"]: s for s in sdoc["sentences"]}, {s["id"] for s in sdoc["sentences"]}, reqs, errs)
        return errs, cov

    def test_extraction_modal_spans_and_baseline_counts(self) -> None:
        cases = [
            ("content.tex:drv-device-configuration-space#23e66168", [("MUST NOT", "must_not", "explicit", "duty"), ("SHOULD", "should", "explicit", "duty")]),
            ("content.tex:dev-device-suspend#cb88d961", [("SHOULD", "should", "inherited", "duty")]),
            ("content.tex:dev-device-suspend#072ab70e", [("SHOULD", "should", "inherited", "duty")]),
            ("content.tex:dev-device-suspend#90094f11", [("SHOULD", "should", "inherited", "duty")]),
            ("split-ring.tex:dev-the-virtqueue-descriptor-table#24faf1d1", [("MUST NOT", "must_not", "explicit", "duty"), ("SHOULD NOT", "should_not", "explicit", "duty"), ("MAY", "may", "explicit", "qualifying_may")]),
            ("content.tex:drv-feature-bits#14338c17", [("MUST", "must", "inherited", "duty"), ("MUST NOT", "must_not", "inherited", "duty")]),
            ("split-ring.tex:receiving-used-buffers-from-the-device#6ef5340b", [("MAY", "may", "explicit", "permission")]),
        ]
        for sid, expected in cases:
            with self.subTest(sid=sid):
                spans = oasis_tex.extract_sentence_modal_spans(self.by_id[sid])
                self.assertEqual([(sp["keyword"], sp["direction"], sp["source"], sp["role"]) for sp in spans], expected)
        for sid in ("packed-ring.tex:next-flag-descriptor-chaining#a27435dd", "packed-ring.tex:driver-and-device-event-suppression#049caacd", "transport-mmio.tex:legacy-interface#dae4ed0e"):
            self.assertTrue(oasis_tex.is_lowercase_should_unit(self.by_id[sid]), sid)
            self.assertEqual(oasis_tex.extract_sentence_modal_spans(self.by_id[sid]), [])
        self.assertFalse(oasis_tex.is_lowercase_should_unit(self.by_id["content.tex:dev-feature-bits#10d252c8"]))
        req_sents = [s for s in self.payload["sentences"] if s["required"]]
        should_u = [s for s in req_sents if any(sp["strength"] == "should" for sp in oasis_tex.extract_sentence_modal_spans(s))]
        mixed_u = [s for s in should_u if any(sp["strength"] == "must" for sp in oasis_tex.extract_sentence_modal_spans(s))]
        oos_u = [s for s in should_u if self.by_sid.get(s["id"]) and all(r["disposition"] == "out-of-scope" for r in self.by_sid[s["id"]])]
        self.assertEqual((len(req_sents), len(should_u), len(oos_u), len(mixed_u)), (386, 51, 21, 9))

    def test_valid_split_and_invariant_mandatory_pass(self) -> None:
        sdoc, reqs, _ = self._fixture()
        reqs["diag.must"]["actor"] = "invariant"  # allowed on mixed mandatory owner
        errs, cov = self._modal(sdoc, reqs)
        self.assertEqual(errs, [])
        self.assertEqual(cov["recommendation_units"], {"total": 4, "in_scope": 3, "out_of_scope": 1})
        self.assertEqual(cov["shared_sentences_count"], 2)
        self.assertEqual(cov["qualifying_may_sentence_ids"], ["split-ring.tex:dev-the-virtqueue-descriptor-table#24faf1d1"])
        self.assertEqual(cov["lowercase_should_sentence_ids"], ["packed-ring.tex:next-flag-descriptor-chaining#a27435dd"])
        self.assertEqual(sum(cov["by_direction_disposition"]["may"].values()), 0)
        self.assertEqual(cov["by_direction_disposition"]["qualifying_may"]["formalized"], 1)

    def test_modal_failures(self) -> None:
        s_cfg = "content.tex:drv-device-configuration-space#23e66168"
        neg_cases = [
            ("missing_should", lambda r: r.pop("cfg.should"), "no in-scope `should` owner"),
            ("missing_must", lambda r: r.pop("cfg.must"), "no in-scope `must`/`must_not` owner"),
            ("wrong_dir", lambda r: r["diag.should_not"].__setitem__("modality", "should"), "no in-scope `should_not` owner"),
            ("inh_under_must", lambda r: r["susp.wait"].__setitem__("modality", "must"), "must not remain under mandatory row"),
            ("wrong_rec_actor", lambda r: r["cfg.should"].__setitem__("actor", "invariant"), "expected `driver`"),
            ("wrong_mix_actor", lambda r: r["diag.must"].__setitem__("actor", "driver"), "conflicts with `device`"),
            ("dup_should", lambda r: r.__setitem__("cfg.dup", copy.deepcopy(r["cfg.should"]) | {"id": "cfg.dup"}), "duplicate `should` owners"),
            ("bad_should_span", lambda r: r["cfg.should"]["alignments"][0].__setitem__("oasis_span", "MUST NOT assume"), "wrong modal direction"),
            ("bad_must_span", lambda r: r["cfg.must"]["alignments"][0].__setitem__("oasis_span", "SHOULD read"), "points only to recommendation span"),
            ("must_downgraded_should_not", lambda r: r["feat.pair"].__setitem__("modality", "should_not"), "does not match sentence recommendation direction"),
            ("must_downgraded_may", lambda r: r["feat.pair"].__setitem__("modality", "may"), "no in-scope `must`/`must_not` owner"),
            ("mixed_stray_should_not", lambda r: r.__setitem__("cfg.stray", _req("cfg.stray", s_cfg, "device", "should_not", "gap")), "does not match sentence recommendation direction"),
        ]
        for name, mutate, needle in neg_cases:
            with self.subTest(case=name):
                sdoc, reqs, _ = self._fixture()
                mutate(reqs)
                errs, _ = self._modal(sdoc, reqs)
                self.assertTrue(any(needle in e for e in errs), (name, errs))

    def test_verify_all_dedup_witnesses_and_invalid_disposition(self) -> None:
        sdoc, reqs, decls = self._fixture()
        reqs["cfg.should"] = _req("cfg.should", reqs["cfg.should"]["sentence_ids"][0], "driver", "should", "gap")
        _, payload = _run_verify(sdoc, reqs, decls)
        self.assertEqual(
            payload["counts"]["required_sentences_by_disposition"],
            {"formalized": 2, "gap": 2, "implied": 0, "interpretation": 1, "out-of-scope": 1},
        )
        self.assertEqual(payload["modal_coverage"]["by_direction_disposition"]["should"]["gap"], 2)
        md = check_trace.render_clause_traceability_markdown(payload)
        for token in ("Per-Span Modal Coverage", "shared sentences counted once: **2**", "**1** qualifying `MAY`", "**1** lowercase `should`", "**2** gap spans"):
            self.assertIn(token, md)

        sdoc, reqs, decls = self._fixture()
        reqs["cfg.should"].pop("negative_witnesses")
        errs, _ = _run_verify(sdoc, reqs, decls)
        self.assertTrue(any("cfg.should" in e and "negative_witnesses" in e for e in errs), errs)

        sdoc, reqs, decls = self._fixture()
        reqs["susp.wait"]["disposition"] = "bogus"
        errs, _ = _run_verify(sdoc, reqs, decls)
        self.assertTrue(any("invalid disposition 'bogus'" in e for e in errs), errs)


if __name__ == "__main__":
    unittest.main()
