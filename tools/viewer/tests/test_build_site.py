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

"""Unit and full-build tests for the LeanVirtio Specification Audit Viewer."""

from __future__ import annotations

import html
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path

VIEWER_DIR = Path(__file__).resolve().parent.parent
if str(VIEWER_DIR) not in sys.path:
    sys.path.insert(0, str(VIEWER_DIR))

import build_site  # noqa: E402

TAG_RE = re.compile(r"<[^>]+>")
SCRIPT_RE = re.compile(r"<script\b[^>]*>.*?</script>", re.S)
EXPECTED_WALKTHROUGH_DEFECTS = (
    "LeanVirtio.Strong.oasis_defect_12_split_sec_2_7_14_inverted_loop",
    "LeanVirtio.Strong.oasis_defect_13a_packed_sec_2_8_21_1_wrap_cursor_stuck",
    "LeanVirtio.Strong.oasis_defect_13b_packed_duplicate_buffer_id_ooo_desync",
    "LeanVirtio.Strong.oasis_defect_15_packed_desc_event_multislot_skip_loses_wakeup",
    "LeanVirtio.Strong.oasis_defect_16_split_in_order_batch_skips_point_used_event",
)


def strip_tags(rendered: str) -> str:
    return html.unescape(TAG_RE.sub("", rendered))


def without_scripts(page: str) -> str:
    return SCRIPT_RE.sub("", page)


SAMPLE_SRC = (
    "/-- Sample `x` bound.\n    continued -/\n"
    "@[oasis \"r\" definition]\n"
    "structure Foo where\n"
    "  size_pow2 : ∃ k, cfg.size = 2 ^ k  -- \"not a string\"\n"
    "  desc_aligned : cfg.descTableAddr % 16 = 0\n"
)


def sample_decl(**over):
    d = {
        "name": "LeanVirtio.Foo",
        "user_name": "LeanVirtio.Foo",
        "kind": "induct",
        "file_rel": "LeanVirtio/Sample.lean",
        "line_start": 10,
        "line_end": 15,
        "doc_string": "Sample `x` bound.\ncontinued",
        "pp_type": "LeanVirtio.VqConfig → Prop",
        "source_snippet": SAMPLE_SRC,
    }
    d.update(over)
    return d


class TestViewerBuild(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory()
        out_dir = Path(cls.tmp.name) / "dist"
        cls.rc = build_site.main(["--output-dir", str(out_dir)])
        cls.html_file = out_dir / "index.html"
        cls.text = cls.html_file.read_text(encoding="utf-8") if cls.html_file.is_file() else ""
        cls.trace = json.loads((build_site.BUILD_DIR / "trace.json").read_text(encoding="utf-8"))

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def test_full_build_emits_self_contained_html(self) -> None:
        self.assertEqual(self.rc, 0)
        self.assertTrue(self.html_file.is_file())
        text = self.text

        # Verify core content & views rendered (pure Spec-Book reader: no Atlas/Audit branding or banners)
        c = self.trace["counts"]
        self.assertEqual(c["oasis_required_covered"], c["oasis_required_total"])
        self.assertGreaterEqual(c["oasis_required_total"], 92)
        self.assertIn("<title>LeanVirtio Specification Viewer</title>", text)
        self.assertNotIn("Specification Audit Viewer", text)
        self.assertIn("split.layout.alignment_and_contiguity", text)
        self.assertIn("packed.notify.event_suppression_protocol", text)
        self.assertIn("LeanVirtio.SplitQueueLayoutOk", text)
        self.assertIn("LeanVirtio.ValidUsedElem", text)
        self.assertIn("AMB-01", text)
        self.assertIn("AMB-03", text)
        self.assertIn("AMB-07", text)
        self.assertNotIn("semantic lock active", text)

        # Verify no unreplaced HTML placeholders
        for marker in (
            "<!-- HEADER_SUBTITLE -->",
            "<!-- BOOK_NAV -->",
            "<!-- OVERVIEW_CONTENT -->",
            "<!-- BANNER -->",
            "<!-- REQS_CONTENT -->",
            "<!-- FLOWS_CONTENT -->",
            "<!-- OASIS_CONTENT -->",
            "<!-- AMBS_CONTENT -->",
            "<!-- GLOSSARY -->",
            "<!-- FOOTER_NOTICES -->",
            "<!-- SYMBOL_INDEX -->",
            "<!-- BOOK_INDEX -->",
        ):
            self.assertNotIn(marker, text)
        self.assertIn("OASIS Open 2023", text)
        self.assertIn("Apache License, Version 2.0", text)

        # Verify zero external CDN scripts/stylesheets and no other remote assets
        self.assertIsNone(re.search(r'<script[^>]+src=["\']https?://', text))
        self.assertIsNone(re.search(r'<link[^>]+href=["\']https?://', text))
        self.assertIsNone(re.search(r'<(img|iframe|source)\b[^>]+src=["\']https?://', text))
        self.assertNotIn("@import", text)

        # Verify no relative parent-directory links leak into the self-contained HTML
        self.assertNotIn(".." + "/", text)

    def test_page_structure_clean_reader_sentences_and_views(self) -> None:
        text = self.text
        body = without_scripts(text)
        # Zero Atlas / Overview / Global Audit Index / Audit banner / disposition triage / administrative stamps.
        for forbidden in (
            'id="density-switch"',
            "data-density",
            "lean-virtio-density",
            "<textarea",
            'id="view-overview"',
            'class="stack-atlas"',
            'class="atlas-card',
            'class="atlas-audit-row"',
            'class="book-nav-global"',
            "Global Audit Index",
            "Overview &amp; Stack Atlas",
            "Needs attention",
            "data-attention=",
            'id="spec-banner"',
            'id="filter-bar"',
            'id="flow-filter-bar"',
            'id="oasis-filter-bar"',
            'id="amb-filter-bar"',
            'id="filter-actor"',
            'id="filter-domain"',
            'id="filter-gate"',
            'id="filter-oasis-section"',
            'id="filter-oasis-domain"',
            'id="filter-amb-domain"',
            'id="filter-amb-section"',
            "anchored claim",
            'class="prov-badge p1"',
            'class="prov-badge p3"',
            "kernel-reduced",
            "kernel-checked",
            'class="ev-pill partial"',
            'class="ev-pill coarse"',
            'class="unit-coarse-badge"',
            "Declaration-level (coarse)",
            "🔒 locked",
        ):
            self.assertNotIn(forbidden, body, forbidden)
        # Every OASIS unit has a stable #sent-<sha8> (or #sent-<sha8>-<n> on collision) anchor in Verbatim OASIS.
        sentences = json.loads((build_site.BUILD_DIR / "sentences.json").read_text(encoding="utf-8"))["sentences"]
        ids = set(re.findall(r'<div class="sent-row[^"]*" id="(sent-[0-9a-f]{8}(?:-\d+)?)"', body))
        self.assertEqual(len(ids), len(sentences))
        for s in sentences:
            self.assertIn(build_site._sent_anchor(s["id"]), ids)
        # Requirement chips in Verbatim OASIS are inline toggles, not view-switching links.
        self.assertIn('<button class="req-chip badge disp-', body)
        self.assertIn('<details class="sent-expand">', body)
        self.assertIn("Open full card ↗", body)
        # Structured header + assurance strip + in-section search status bar.
        self.assertIn('class="req-struct"', body)
        self.assertIn('class="assurance"', body)
        self.assertIn('id="filter-banner"', body)
        # Stable section-based OASIS anchors (not positional #oasis-sec-0).
        self.assertIn('id="oasis-sec-2-7"', body)
        self.assertIn('id="oasis-sec-2-8"', body)
        self.assertIn('id="oasis-sec-appendix-a"', body)
        self.assertNotIn('id="oasis-sec-0"', body)
        # OASIS pane precedes the Lean pane in every card.
        for card in re.findall(r'<article class="req-card".*?</article>', body, re.S):
            self.assertLess(card.find('class="pane oasis-pane"'), card.find('class="pane lean-pane"'))

    def test_data_sym_only_for_symbol_index_keys(self) -> None:
        body = without_scripts(self.text)
        self.assertEqual(self.text.count('getElementById("symbol-index")'), 1)
        m = re.search(r'<script id="symbol-index" type="application/json">(.*?)</script>', self.text, re.S)
        self.assertIsNotNone(m)
        raw = m.group(1)
        self.assertNotIn("</", raw)  # JSON-escaped as <\/
        raw_obj = json.loads(raw.replace("<\\/", "</"))
        trace_index = self.trace.get("symbol_index") or {}
        if trace_index:
            self.assertEqual(raw_obj.get("_v"), 2)
            self.assertIsInstance(raw_obj.get("_s"), list)
            self.assertIsInstance(raw_obj.get("d"), dict)
        index = build_site.decode_symbol_index(raw_obj)
        syms = {html.unescape(s) for s in re.findall(r'data-sym="([^"]+)"', body)}
        self.assertEqual(set(index), set(trace_index))
        self.assertTrue(syms <= set(index), sorted(syms - set(index))[:5])
        # Compaction savings: v2 interned payload must be significantly smaller than plain decoded v1 JSON.
        if trace_index:
            v1_bytes = len(json.dumps(index, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
            v2_bytes = len(raw.encode("utf-8"))
            self.assertLess(v2_bytes, v1_bytes * 0.75, (v2_bytes, v1_bytes))
        # Non-static .lk-sym spans must never appear without a valid data-sym attribute (no dead links).
        dead_lk = re.findall(r'<span class="lk-sym"(?![^>]*\bdata-sym=)[^>]*>', body)
        self.assertEqual(dead_lk, [])
        if trace_index:
            self.assertTrue(syms)
            # Standard-library constants never carry a link.
            self.assertNotIn("Bool.true", syms)
            self.assertNotIn("And", syms)

    def test_alignment_markers_both_sides_when_present(self) -> None:
        text = without_scripts(self.text)
        n_align = sum(len(r.get("alignment") or []) for r in self.trace["requirements"])
        if not n_align:
            self.assertNotIn('<mark class="align"', text)
            self.assertNotIn('class="align-badge"', text)
            return
        display = self.trace.get("sentences_display") or {}
        for r in self.trace["requirements"]:
            if not r.get("alignment"):
                continue
            card = re.search(
                rf'<article class="req-card" id="{build_site._anchor_id(r["id"])}".*?</article>', text, re.S
            ).group(0)
            oasis, lean = card.split('class="pane lean-pane"', 1)
            for a in r["alignment"]:
                m = a["marker"]
                self.assertIn(f'data-align-id="{m}"', oasis, (r["id"], m))
                # Right pane: a <mark> (or, when two markers share a range, the gutter line attr).
                self.assertTrue(
                    f'<mark class="align" data-align-id="{m}">' in lean
                    or re.search(rf'data-align-ids="(?:[^"]* )?{m}(?: [^"]*)?"', lean),
                    (r["id"], m),
                )
                if a.get("oasis_span") and a["sentence_id"] not in display:
                    self.assertIn(f'<mark class="align" data-align-id="{m}" title="alignment', oasis)
        # Every aligned formalized card carries data-align-ids and zero coarse audit pills.
        for r in self.trace["requirements"]:
            if r["disposition"] not in build_site.FORMAL_DISPOSITIONS:
                continue
            card = re.search(
                rf'<article class="req-card" id="{build_site._anchor_id(r["id"])}".*?</article>', text, re.S
            ).group(0)
            self.assertNotIn("ev-pill coarse", card, r["id"])
            if r.get("alignment"):
                self.assertIn("data-align-ids=", card, r["id"])

    def test_schema_v1_payload_renders_without_markers_or_hovers(self) -> None:
        """Graceful degradation: strip every schema-2 field and render the page."""
        v2_top = (
            "symbol_index", "sentences_display", "sentences_ordinals", "glossary",
            "policy_matrix", "policy_matrices", "vectors", "diagnostics", "flows",
        )
        v2_req = (
            "alignment", "evidence", "positive_witnesses", "negative_witnesses",
            "write_confinement_theorems", "write_confinement_obligation",
        )
        v2_decl = (
            "pp_type_short", "params", "conclusion", "shape", "iff_heads", "pp_type_tokens", "literal",
            "literal_fields", "instances", "have_bindings", "eq_rows", "trace_steps", "refs",
        )
        v2_counts = tuple(
            k for k in self.trace["counts"]
            if k.startswith(("alignment_", "symbol_index", "missing_", "refinement_", "flows_", "flow_", "oasis_any_"))
        )
        v1 = json.loads(json.dumps(self.trace))
        for k in v2_top:
            v1.pop(k, None)
        for k in v2_counts:
            v1["counts"].pop(k, None)
        for r in v1["requirements"]:
            for k in v2_req:
                r.pop(k, None)
            for decls in r["roles"].values():
                for d in decls:
                    for k in v2_decl:
                        d.pop(k, None)
        v1["schema_version"] = 1
        sentences = json.loads((build_site.BUILD_DIR / "sentences.json").read_text(encoding="utf-8"))
        page = build_site.build_page(sentences, v1)
        body = without_scripts(page.split("<body>", 1)[1])
        self.assertNotIn("<mark", body)
        self.assertNotIn("data-sym=", body)
        self.assertNotIn('<table class="sig-table"', body)
        self.assertNotIn('<table class="policy-matrix"', body)
        self.assertNotIn('class="oasis-rich"', body)
        self.assertNotIn('id="glossary"', body)
        self.assertNotIn("sentence alignment coverage", body)
        self.assertIn('<script id="symbol-index" type="application/json">{}</script>', page)
        self.assertNotIn('id="density-switch"', page)
        self.assertNotIn('id="view-overview"', page)
        self.assertNotIn("data-attention=", page)
        self.assertIn('class="assurance"', page)
        self.assertIn('class="code-line" data-ln=', page)
        self.assertIn("LeanVirtio.SplitQueueLayoutOk", page)
        self.assertNotIn(".." + "/", page)

    def test_v2_tables_rendered_when_present(self) -> None:
        text = without_scripts(self.text)
        if self.trace.get("policy_matrix"):
            self.assertIn('<table class="policy-matrix">', text)
        if self.trace.get("glossary"):
            self.assertIn('id="glossary"', text)
            self.assertIn('class="gloss-item"', text)
        if self.trace.get("sentences_display"):
            self.assertIn('class="oasis-rich"', text)
        if self.trace.get("vectors"):
            self.assertIn('<details class="vec-fold">', text)
        self.assertNotIn('class="prov-badge p1"', text)

    def test_aligned_clauses_phrase_headers_and_unfolded_primary_code(self) -> None:
        text = without_scripts(self.text)
        self.assertIn("function revealAlignedDrawers(scope, id)", self.text)
        # Alignment clicks never scroll the clicked element away (pair-reveal), and far navigation is explicit.
        self.assertIn("function revealPair(el, cp)", self.text)
        self.assertNotIn('counterpart.scrollIntoView', self.text)
        self.assertIn('data-goto-align="', text)
        self.assertIn('el.closest(".req-card, .flow-card, .sent-row")', self.text)
        # Signatures are rendered inside default-folded <details class="sig-fold"> when v2 params exist.
        if any(
            d.get("params") is not None and d.get("conclusion") is not None
            for r in self.trace["requirements"]
            for decls in r["roles"].values()
            for d in decls
        ):
            self.assertIn('<details class="sig-fold"><summary>Signature', text)
            self.assertNotIn('<details class="sig-fold" open', text)
        self.assertNotIn('<details class="author-note" open', text)

        for r in self.trace["requirements"]:
            if not r.get("alignment"):
                continue
            aid = build_site._anchor_id(r["id"])
            card = re.search(rf'<article class="req-card" id="{aid}".*?</article>', text, re.S).group(0)
            oasis, lean = card.split('class="pane lean-pane"', 1)
            self.assertIn('class="aligned-clauses"', lean, r["id"])
            self.assertLess(lean.find('class="aligned-clauses"'), lean.find('class="role-primary"'), r["id"])
            # Verbatim OASIS unit precedes editorial req-summary (anti-anchoring / P-2).
            if 'class="req-summary"' in oasis:
                self.assertLess(oasis.find('class="oasis-unit"'), oasis.find('class="req-summary"'), r["id"])
            clauses_only = lean.split('class="role-primary"', 1)[0]
            seen_spans: set[tuple[str, str]] = set()
            for a in r["alignment"]:
                raw_span = str(a.get("oasis_span") or "").strip()
                if raw_span:
                    self.assertIn(
                        f'<span class="clause-phrase">&quot;{build_site.esc(raw_span)}&quot;</span>'
                        '<span class="clause-sep">&harr;</span>',
                        clauses_only,
                        (r["id"], a["marker"]),
                    )
                else:
                    self.assertIn(
                        '<span class="clause-phrase whole">whole sentence</span>'
                        '<span class="clause-sep">&harr;</span>',
                        clauses_only,
                        (r["id"], a["marker"]),
                    )
                self.assertNotIn('class="pol-badge', clauses_only, (r["id"], a["marker"]))
                if a.get("note"):
                    self.assertIn('class="align-note"', clauses_only, (r["id"], a["marker"]))
                sp_key = (str(a.get("sentence_id")), str(a.get("oasis_span")))
                if a.get("oasis_span") and sp_key not in seen_spans:
                    seen_spans.add(sp_key)
                    self.assertIn(f'<mark class="align" data-align-id="{a["marker"]}"', oasis, (r["id"], a["marker"]))

        # Primary non-theorem declarations always render unfolded full code without @[oasis ...] noise,
        # self-card chips are suppressed under "Also formalizes", and declarations never repeat on one card.
        for card_m in re.finditer(r'<article class="req-card" id="(req-[^"]+)"[^>]*data-req="([^"]+)".*?</article>', text, re.S):
            aid, rid = card_m.group(1), card_m.group(2)
            card = card_m.group(0)
            for fm in re.findall(r'<div class="decl-formalizes">.*?</div>', card, re.S):
                self.assertNotIn(f'href="#{aid}"', fm, rid)
            decls = re.findall(r'<div class="decl-box" data-decl="([^"]+)"', card)
            self.assertEqual(len(decls), len(set(decls)), rid)
            if 'class="role-primary"' in card:
                role_primary = card.split('class="role-primary"', 1)[1].split('class="assurance"', 1)[0]
                # Non-theorem primary declarations must never fold source into <details class="src-fold">.
                for box_m in re.finditer(
                    r'<div class="decl-box" data-decl="([^"]+)" data-kind="([^"]+)">(.*?)(?=<div class="decl-box"|<table class="policy-matrix"|$)',
                    role_primary,
                    re.S,
                ):
                    dname, dkind, inner = box_m.group(1), box_m.group(2), box_m.group(3)
                    if dkind != "thm":
                        self.assertIn('class="lean-code gutter decl-primary"', inner, (rid, dname))
                        self.assertNotIn('<details class="src-fold">', inner, (rid, dname))
                    for code_m in re.findall(r'<pre class="lean-code gutter[^"]*"><code>(.*?)</code></pre>', inner, re.S):
                        plain = strip_tags(code_m)
                        self.assertFalse(plain.lstrip().startswith("@["), (rid, dname, plain[:60]))
                        self.assertFalse(plain.lstrip().startswith("/--"), (rid, dname, plain[:60]))

        # Check SplitQueueLayoutOk specifically: unfolded in role-primary, starts with `structure`, keeps gutter ① & <mark>.
        qpow_card = re.search(
            r'<article class="req-card" id="req-split-layout-queue_size_power_of_two".*?</article>', text, re.S
        )
        self.assertIsNotNone(qpow_card)
        qpow_primary = qpow_card.group(0).split('class="role-primary"', 1)[1].split('class="assurance"', 1)[0]
        self.assertIn("SplitQueueLayoutOk", qpow_primary)
        self.assertNotIn("Full Lean source", qpow_primary)
        qpow_code = re.search(r'<pre class="lean-code gutter decl-primary"><code>(.*?)</code></pre>', qpow_primary, re.S).group(1)
        self.assertTrue(strip_tags(qpow_code).startswith("structure SplitQueueLayoutOk"))
        self.assertIn('data-marks="①"', qpow_code)
        self.assertIn('<mark class="align" data-align-id="1">', qpow_code)

    def test_walkthrough_flows_perspectives_trace_steps_and_full_oasis_links(self) -> None:
        text = without_scripts(self.text)
        flows = self.trace.get("flows") or []
        self.assertGreaterEqual(len(flows), 10)
        self.assertIn('data-local-tab="flows"', text)
        self.assertIn('id="book-local-tabs"', text)
        self.assertNotIn('id="flow-filter-bar"', text)
        self.assertNotIn('id="oasis-filter-bar"', text)

        display = self.trace.get("sentences_display") or {}
        for f in flows:
            aid = build_site._flow_anchor_id(f["id"])
            card_m = re.search(rf'<article class="flow-card" id="{aid}".*?</article>', text, re.S)
            self.assertIsNotNone(card_m, f["id"])
            card = card_m.group(0)
            # Step rows come first, evidence and complete declarations after them.
            self.assertLess(card.find('class="flow-rows"'), card.find('class="flow-evidence lean-pane"'), f["id"])
            rows_html, evidence = card.split('class="flow-evidence lean-pane"', 1)
            self.assertIn('class="assurance flow-assurance"', card, f["id"])
            self.assertIn('class="persp-badge persp-', rows_html, f["id"])
            self.assertIn("Normative clauses", evidence, f["id"])
            self.assertIn('class="role-primary flow-primary"', evidence, f["id"])

            rows = re.split(r'<div class="flow-row(?: no-lean)?"[^>]*>', rows_html)[1:]
            # Every OASIS unit of the walkthrough sits in exactly one row, in OASIS order.
            row_sids = [re.findall(r'<div class="oasis-unit flow-unit"[^>]*data-sid="([^"]+)"', r) for r in rows]
            self.assertEqual([sid for sids in row_sids for sid in sids], [u["id"] for u in f["sentences"]], f["id"])
            row_of = {sid: i for i, sids in enumerate(row_sids) for sid in sids}

            first_seen: list[int] = []
            for a in f.get("alignment") or []:
                m = a["marker"]
                row = rows[row_of[a["sentence_id"]]]
                oasis_cell, lean_cell = row.split('<div class="flow-row-lean', 1)
                # The OASIS phrase and its Lean excerpt are in the same row.
                self.assertIn(f'data-align-id="{m}"', oasis_cell, (f["id"], m))
                self.assertIn(f'<div class="clause-head" data-align-id="{m}">', lean_cell, (f["id"], m))
                self.assertTrue(
                    f'<mark class="align" data-align-id="{m}">' in lean_cell
                    or re.search(rf'data-align-ids="(?:[^"]* )?{m}(?: [^"]*)?"', lean_cell),
                    (f["id"], m),
                )
                # ... and when the target lies inside a declaration bound to the card, the complete
                # declaration below carries the same marker (namespace members such as
                # `PackedDesc.isWrite` are shown in the row only).
                on_card = any(
                    d["file_rel"] == a["file_rel"] and d["line_start"] <= a["line_start"] and a["line_end"] <= d["line_end"]
                    for decls in f["roles"].values()
                    for d in decls
                )
                if on_card:
                    self.assertTrue(
                        f'data-align-id="{m}"' in evidence
                        or re.search(rf'data-align-ids="(?:[^"]* )?{m}(?: [^"]*)?"', evidence),
                        (f["id"], m),
                    )
                if a.get("oasis_span"):
                    self.assertIn(f'<mark class="align" data-align-id="{m}"', oasis_cell, (f["id"], m))
                first_seen.append(m)
            # Markers are numbered in OASIS reading order.
            self.assertEqual(first_seen, sorted(first_seen), f["id"])
            self.assertEqual(sorted(first_seen), list(range(1, len(first_seen) + 1)), f["id"])

            # No Lean line is printed twice inside one row.
            for row in rows:
                for item in re.findall(r'<div class="clause-item sent-stmt[^"]*".*?</pre>', row, re.S):
                    lns = re.findall(r'data-ln="(\d+)"', item)
                    self.assertEqual(len(lns), len(set(lns)), f["id"])

            # Unit coverage (R12): every unaligned unit states why, and the chips match the payload.
            cov = f["coverage"]
            self.assertEqual(set(cov), {"units", "aligned", "requirement", "declared"}, f["id"])
            self.assertEqual(cov["aligned"] + cov["requirement"] + cov["declared"], cov["units"], f["id"])
            self.assertIn(f'<span class="cov-total">{cov["units"]} OASIS units</span>', card, f["id"])
            self.assertIn('<button type="button" class="cov-chip cov-aligned"', card, f["id"])
            for sid, st in f["unit_status"].items():
                unit_m = re.search(
                    rf'<div class="oasis-unit flow-unit"[^>]*data-sid="{re.escape(sid)}">.*?(?=<div class="oasis-unit flow-unit"|<div class="flow-row-lean)',
                    rows_html,
                    re.S,
                )
                self.assertIsNotNone(unit_m, (f["id"], sid))
                unit_html = unit_m.group(0)
                self.assertIn(f'data-state="{st["state"]}"', unit_html, (f["id"], sid))
                # A status line appears exactly when there is a stated reason or an owning requirement.
                self.assertEqual(
                    'class="unit-status"' in unit_html, bool(st.get("unaligned") or st.get("requirements")), (f["id"], sid)
                )
                self.assertEqual('class="st-badge st-' in unit_html, bool(st.get("unaligned")), (f["id"], sid))
                for rid in st.get("requirements") or []:
                    disp = next(r["disposition"] for r in self.trace["requirements"] if r["id"] == rid)
                    self.assertIn(f'>{rid}</a><span class="st-disp">{disp}</span>', unit_html, (f["id"], sid))

            # Alignments that point at a defect counterexample are labelled as such.
            defect_names = {d["name"] for d in (f.get("roles") or {}).get("ambiguity", [])}
            n_defect_aligns = sum(1 for a in f.get("alignment") or [] if a["decl"] in defect_names)
            self.assertEqual(rows_html.count('class="st-badge st-defect"'), n_defect_aligns, f["id"])
            n_abstracted = sum(1 for a in f.get("alignment") or [] if a.get("status") == "abstracted")
            self.assertEqual(rows_html.count('class="st-badge st-abstracted"'), n_abstracted, f["id"])

            # Every source-location jump button has lines to jump to in a complete declaration.
            for m in re.findall(r'data-goto-align="(\d+)"', rows_html):
                self.assertTrue(
                    f'data-align-id="{m}"' in evidence or re.search(rf'data-align-ids="(?:[^"]* )?{m}(?: [^"]*)?"', evidence),
                    (f["id"], m),
                )
            # Witness and defect theorems: kernel-derived table first, closed statement folded below it.
            for role in ("witness", "ambiguity"):
                for d in (f.get("roles") or {}).get(role, []):
                    box = re.search(
                        rf'<div class="decl-box" data-decl="{re.escape(d["name"])}"[^>]*>.*?<details class="stmt-fold">',
                        evidence,
                        re.S,
                    )
                    self.assertIsNotNone(box, d["name"])
                    self.assertIn('<table class="example-table', box.group(0), d["name"])
                    self.assertNotIn('<pre class="lean-code stmt"', box.group(0), d["name"])

        # Steps that share the same Lean lines share one row: the has-next case of
        # `splitDrvBuildDirectChainAux` is printed once for the five steps aligned with it.
        supply = re.search(r'<article class="flow-card" id="flow-split-flow-supply_buffers".*?</article>', text, re.S).group(0)
        supply_rows = supply.split('class="flow-evidence lean-pane"', 1)[0]
        aux_rows = [
            r for r in re.split(r'<div class="flow-row(?: no-lean)?"[^>]*>', supply_rows)[1:]
            if "splitDrvBuildDirectChainAux</span></code><span class=\"clause-arrow\">" in r
        ]
        self.assertEqual(len(aux_rows), 1)
        self.assertGreaterEqual(len(re.findall(r'<div class="oasis-unit flow-unit"', aux_rows[0])), 5)
        self.assertGreaterEqual(len(re.findall(r'<div class="clause-head" data-align-id="\d+">', aux_rows[0])), 5)
        # Enumerate labels of the OASIS list are shown (display-only, outside the pinned inventory).
        self.assertTrue(self.trace.get("sentences_ordinals"))
        self.assertIn('<span class="oasis-ord">1.</span>', supply_rows)
        self.assertIn('<span class="oasis-ord">(b)</span>', supply_rows)
        self.assertIn('<table class="example-table state-map-table">', supply)
        # The complete declaration names the OASIS phrase next to every aligned line.
        self.assertRegex(supply.split('class="flow-evidence lean-pane"', 1)[1], r'data-note="[^"]*“Set d\.addr to the physical address”')

        # Requirement cards keep primary definitions and refinement theorems unfolded; closed witness/ambiguity
        # boxes with kernel-derived tables fold their long statement below the table; jump buttons have targets.
        reqs_section = text.split('id="view-reqs"', 1)[1].split('id="view-flows"', 1)[0]
        for card_m in re.finditer(r'<article class="req-card".*?</article>', reqs_section, re.S):
            card_html = card_m.group(0)
            clauses, _, decls = card_html.partition('class="role-primary"')
            if decls:
                primary_part = decls.split('class="assurance"', 1)[0]
                self.assertNotIn('<details class="stmt-fold">', primary_part)
            ref_m = re.search(r'<details class="role-fold role-refinement"[^>]*>.*?</details>\s*(?=<details class="role-fold|</div>\s*</div>\s*</article>)', card_html, re.S)
            if ref_m:
                self.assertNotIn('<details class="stmt-fold">', ref_m.group(0))
            for m in re.findall(r'data-goto-align="(\d+)"', clauses):
                self.assertTrue(
                    f'data-align-id="{m}"' in decls or re.search(rf'data-align-ids="(?:[^"]* )?{m}(?: [^"]*)?"', decls), m
                )

        # Full OASIS Text: a walkthrough entry shows what is specific to the unit (its aligned lines
        # or its status), never the walkthrough's first definitions; aligned rows are filterable.
        oasis_view = text.split('id="view-oasis"', 1)[1].split('id="view-ambs"', 1)[0]
        flow_items = re.findall(r'<div class="sent-expand-item flow-expand-item".*?(?=<div class="sent-expand-item|</details>)', oasis_view, re.S)
        self.assertGreaterEqual(len(flow_items), self.trace["counts"]["flow_units_total"])
        for item in flow_items:
            self.assertNotIn('<div class="sent-stmt"><span class="decl-kind">', item)
            self.assertNotIn('data-goto-align=', item)
            self.assertTrue('class="aligned-clauses"' in item or 'class="unit-status"' in item, item[:200])
        aligned_ids = {
            a["sentence_id"] for o in [*self.trace["requirements"], *flows] for a in (o.get("alignment") or [])
        }
        self.assertEqual(oasis_view.count(' data-aligned="1"'), len(aligned_ids))
        n_declared_rows = len(re.findall(r'data-flow-state="[^"]*declared[^"]*"', oasis_view))
        self.assertEqual(n_declared_rows, self.trace["counts"]["flow_units_declared_unaligned"])

        # Trace unit-coverage partition stays exact (no audit banner chrome rendered).
        c = self.trace["counts"]
        self.assertEqual(
            c["flow_units_aligned"] + c["flow_units_by_requirement"] + c["flow_units_declared_unaligned"],
            c["flow_units_total"],
        )
        self.assertNotIn("data-olink=", text)

        # Kernel-reduced closed-loop execution trace tables appear on coupled lifecycle walkthroughs.
        self.assertIn('<table class="example-table trace-steps"><caption>Execution trace', text)
        self.assertIn("15 steps", text)
        self.assertIn("18 steps", text)

        # OASIS walkthrough defect counterexamples appear with kernel-checked tables for all defects.
        defect_decls = [d for f in flows for d in (f.get("roles") or {}).get("ambiguity", [])]
        self.assertEqual(tuple(sorted(d["name"] for d in defect_decls)), EXPECTED_WALKTHROUGH_DEFECTS)
        supply_bufs = next(f for f in flows if f["id"] == "packed.flow.supply_buffers")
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
        self.assertNotIn("oasis_defect_14_packed_sec_2_8_21_3_last_slot_violates_ownership", text)
        flows_section = text.split('id="view-flows"', 1)[1].split('id="view-oasis"', 1)[0]
        for d in defect_decls:
            box_m = re.search(
                rf'<div class="decl-box" data-decl="{re.escape(d["name"])}"[^>]*>.*?(?=<div class="decl-box"|</details>)',
                flows_section,
                re.S,
            )
            self.assertIsNotNone(box_m, d["name"])
            self.assertIn('<table class="example-table counterexample">', box_m.group(0), d["name"])

        # Every marker inside Full OASIS Text `.sent-expand` has a counterpart inside `.sent-main`.
        oasis_section = text.split('id="view-oasis"', 1)[1].split('id="view-ambs"', 1)[0]
        checked_expand_rows = 0
        for row_m in re.finditer(
            r'<div class="sent-row linked" id="(sent-[0-9a-f]{8}(?:-\d+)?)"[^>]*>(.*?)(?=<div class="sent-row |\Z)',
            oasis_section,
            re.S,
        ):
            sent_id, row_html = row_m.group(1), row_m.group(2)
            if '<details class="sent-expand">' not in row_html:
                continue
            checked_expand_rows += 1
            sent_main, sent_expand = row_html.split('<details class="sent-expand">', 1)
            main_ids = set(re.findall(r'data-align-id="(\d+)"', sent_main))
            for multi in re.findall(r'data-align-ids="([^"]+)"', sent_main):
                main_ids.update(multi.split())
            expand_ids = set(re.findall(r'data-align-id="(\d+)"', sent_expand))
            self.assertTrue(expand_ids <= main_ids, (sent_id, sorted(expand_ids - main_ids)))
        self.assertGreater(checked_expand_rows, 300)

        # Reverse requirement -> walkthrough chips appear on linked normative requirement cards.
        ring_space_card = re.search(
            r'<article class="req-card" id="req-packed-sg-ring_space_before_publish".*?</article>', text, re.S
        )
        self.assertIsNotNone(ring_space_card)
        self.assertIn('href="#flow-packed-flow-lifecycle"', ring_space_card.group(0))
        self.assertIn('href="#flow-packed-flow-supply_buffers"', ring_space_card.group(0))

        # Descriptive sentence #319a43d5 in Full OASIS Text is now linked, phrase-highlighted, and inline-expandable.
        sent_319a = re.search(
            r'<div class="sent-row linked" id="sent-319a43d5"[^>]*>.*?</div>\s*(?=<div class="sent-row|</div>)',
            text,
            re.S,
        )
        self.assertIsNotNone(sent_319a)
        row_319a = text[text.find('id="sent-319a43d5"') : text.find('id="sent-9614e7ff"')]
        self.assertIn('data-disp="walkthrough"', row_319a)
        self.assertIn('data-req="packed.flow.lifecycle"', row_319a)
        self.assertIn("writes at least one available descriptor", row_319a)
        self.assertIn("packedDrvWriteTailThenHead", row_319a)
        self.assertIn("driver step", row_319a)
        self.assertIn("Open walkthrough ↗", row_319a)

    def test_full_build_readability_tier0_and_tier1_features(self) -> None:
        text = without_scripts(self.text)
        # Zero overview guides, triage banners, layer pills, or partial/coarse audit stamps.
        for absent in (
            'class="overview-guides"',
            'class="legend legend-metrics"',
            'class="legend legend-guide"',
            'class="stack-strip"',
            'class="pill-btn layer-pill',
            'id="filter-layer"',
            'id="filter-flow-layer"',
            'id="filter-oasis-layer"',
            'id="filter-amb-layer"',
            'class="ev-pill partial"',
            'class="unit-coarse-badge"',
        ):
            self.assertNotIn(absent, text, absent)
        # R3b paired positive/negative witnesses & write confinement proofs.
        self.assertGreaterEqual(text.count('class="witness-group wit-pos"'), 50)
        self.assertGreaterEqual(text.count('class="witness-group wit-neg"'), 50)
        self.assertIn('class="witness-group-title accept"', text)
        self.assertIn('class="witness-group-title reject"', text)
        self.assertEqual(text.count('class="ev-pill wc"'), 3)
        self.assertEqual(text.count('class="role-fold role-write_confinement"'), 3)
        # Role-aware shape_badge: never display "→ soundness lemma" on witness/ambiguity boxes.
        for m in re.finditer(
            r'<details class="role-fold role-(?:witness|ambiguity)"[^>]*>.*?</details>',
            text,
            re.S,
        ):
            self.assertNotIn("soundness lemma", m.group(0))
        # iff_heads bar & refinement scope badges.
        self.assertIn('class="decl-iff-heads"', text)
        self.assertIn('class="ref-scope-badge bridges"', text)
        self.assertIn('class="ref-scope-badge decision-only"', text)
        # Primary declaration dedup & walkthrough >20-line excerpt collapse.
        self.assertIn("clause-compact clause-ref-only", text)
        self.assertIn('class="clause-anchor-cue"', text)
        self.assertIn('class="excerpt-more"', text)
        # Wall-of-yellow cure & multi-marker preservation.
        self.assertIn('<mark class="align align-block"', text)
        self.assertIn('data-align-ids="', text)
        # Interactive empty gutter buttons on walkthrough primary decls preserve clean source text.
        self.assertGreater(text.count('<button type="button" class="ln-gutter"'), 100)
        self.assertEqual(re.findall(r'<button[^>]*class="ln-gutter"[^>]*>([^<]+)</button>', text), [])
        # Sticky OASIS panes, scrollable tables, wrap toggle, flow jumps, state-map preview, glossary filter, amb chips.
        self.assertIn('class="oasis-sticky"', text)
        self.assertIn('class="flow-sticky"', text)
        self.assertIn('class="table-scroll trace-scroll"', text)
        self.assertIn('class="wrap-toggle"', text)
        self.assertIn('class="flow-jumps"', text)
        self.assertIn('class="state-map-preview"', text)
        self.assertIn('class="glossary-panel"', text)
        self.assertIn('class="glossary-filter"', text)
        self.assertIn('class="amb-meta"', text)
        self.assertIn('class="sec-chip"', text)
        # Expanded symbol_index metadata (parent, is_projection, in_trust_surface, axioms).
        sym_m = re.search(r'<script id="symbol-index" type="application/json">(.*?)</script>', self.text, re.S)
        raw_sym = json.loads(sym_m.group(1).replace("<\\/", "</"))
        self.assertEqual(raw_sym.get("_v"), 2)
        sym = build_site.decode_symbol_index(raw_sym)
        self.assertGreater(sum(1 for v in sym.values() if "parent" in v), 100)
        self.assertGreater(sum(1 for v in sym.values() if v.get("is_projection")), 50)
        self.assertGreater(sum(1 for v in sym.values() if v.get("in_trust_surface")), 100)
        # Responsive CSS ordering: .side-by-side 2-col rule must precede @media (max-width: 960px).
        style_block = self.text.split("<style>", 1)[1].split("</style>", 1)[0]
        self.assertLess(style_block.find(".side-by-side {"), style_block.find("@media (max-width: 960px)"))
        self.assertLess(style_block.find(".flow-cols, .flow-row {"), style_block.find("@media (max-width: 960px)"))

    def test_full_build_tier2_features(self) -> None:
        text = without_scripts(self.text)
        # 1. Axiom provenance: zero locked/unlocked/p1/p3 stamps; Classical.choice + clean Author note intact.
        self.assertEqual(text.count('class="prov-badge locked"'), 0)
        self.assertEqual(text.count('class="prov-badge unlocked"'), 0)
        self.assertEqual(text.count('class="prov-badge p1"'), 0)
        self.assertEqual(text.count('class="prov-badge p3"'), 0)
        self.assertNotIn("🔒 locked", text)
        self.assertNotIn("data-lock-surface=", text)
        self.assertGreater(text.count('class="prov-badge axiom-choice"'), 50)
        self.assertIn('<details class="author-note"><summary>Author note</summary>', text)
        sym_m = re.search(r'<script id="symbol-index" type="application/json">(.*?)</script>', self.text, re.S)
        raw_sym = json.loads(sym_m.group(1).replace("<\\/", "</"))
        sym = build_site.decode_symbol_index(raw_sym)
        self.assertEqual(len(sym), len(self.trace["symbol_index"]))
        self.assertGreater(sum(1 for v in sym.values() if "Classical.choice" in (v.get("axioms") or [])), 100)

        # 2. Structured P1 state_fields delta dimming & multi-run trace_runs.
        self.assertGreater(text.count('class="sf-item sf-changed"'), 100)
        self.assertGreater(text.count('class="sf-item sf-same"'), 50)
        self.assertIn("0x01 (ACK)", text)
        self.assertIn("0x0f (ACK|DRIVER|FEATURES_OK|DRIVER_OK)", text)
        self.assertIn("2 runs &middot; 29 steps", text)
        self.assertIn('class="trace-run-head"', text)
        self.assertIn("Run 1/2", text)
        self.assertIn("runPciBridgedTrace", text)
        self.assertIn("(14 steps)", text)
        self.assertIn("Run 2/2", text)
        self.assertIn("runMmioBridgedTrace", text)
        self.assertIn("(15 steps)", text)

        # 3. Counterexample have_bindings + eq_rows upgrade (highlighting, .lk-sym, ≠ op, zero __src).
        self.assertIn('class="ce-op ce-ne"', text)
        self.assertIn('class="ce-row-ne"', text)
        self.assertNotIn("__src", text)
        ambs_section = text.split('id="view-ambs"', 1)[1].split("<footer", 1)[0]
        amb02_block = re.search(r'<div class="sec-block" id="amb-amb-02".*?(?=<div class="sec-block" id="amb-)', ambs_section, re.S)
        self.assertIsNotNone(amb02_block)
        self.assertIn('data-sym="LeanVirtio.Ambiguities.freeRunningMod16"', amb02_block.group(0))
        self.assertIn('class="ce-op ce-ne"', amb02_block.group(0))

        # 4. Tokenized _sig_table with clickable .lk-sym spans.
        sig_tables = re.findall(r'<table class="sig-table">.*?</table>', text, re.S)
        self.assertGreater(len(sig_tables), 100)
        sig_links = sum(t.count('class="lk-sym"') for t in sig_tables)
        self.assertGreater(sig_links, 1000)

        # 5. Public obligations and model refinements show shapes, never witnesses or ambiguities.
        self.assertIn('class="role-fold role-obligation"', text)
        for badge_txt in (
            "⇔ equivalence",
            "→ implication",
            "= equality",
            "∃ existence",
            "¬ negation",
            "∧ conjunction",
            "assertion",
        ):
            self.assertIn(badge_txt, text, badge_txt)
        for m in re.finditer(r'<details class="role-fold role-(?:witness|ambiguity)"[^>]*>.*?</details>', text, re.S):
            self.assertNotIn('class="shape-badge', m.group(0))

        # 5b. Refinement pills/folds stay present with exact unique counts even when shared with obligations.
        reqs_section = text.split('id="view-reqs"', 1)[1].split('id="view-flows"', 1)[0]
        all_ids = set(re.findall(r'\bid="([^"]+)"', text))
        for pill_href in re.findall(r'<a class="ev-pill[^"]*" href="#([^"]+)"', text):
            self.assertIn(pill_href, all_ids, f"dangling ev-pill href: #{pill_href}")
        saw_transmit_lower_byte = False
        for r in self.trace["requirements"]:
            if r["disposition"] not in build_site.FORMAL_DISPOSITIONS:
                continue
            ref_names = list(dict.fromkeys(d["name"] for d in (r.get("roles") or {}).get("refinement", [])))
            if not ref_names:
                continue
            aid = build_site._anchor_id(r["id"])
            card_m = re.search(rf'<article class="req-card" id="{re.escape(aid)}".*?</article>', reqs_section, re.S)
            self.assertIsNotNone(card_m, r["id"])
            card = card_m.group(0)
            decls = re.findall(r'<div class="decl-box" data-decl="([^"]+)"', card)
            self.assertEqual(len(decls), len(set(decls)), f"duplicate decl-box on {r['id']}")
            assur_m = re.search(r'<div class="assurance"[^>]*>(.*?)</div>', card, re.S)
            self.assertIsNotNone(assur_m, r["id"])
            pill_m = re.search(
                rf'<a class="ev-pill (?:iff|non-iff|ref)" href="#{re.escape(aid)}-role-refinement"[^>]*>(.*?)</a>',
                assur_m.group(1),
            )
            self.assertIsNotNone(pill_m, r["id"])
            pill_cnt = re.search(r'<span class="count">(\d+)</span>', pill_m.group(1))
            if pill_cnt:
                self.assertEqual(int(pill_cnt.group(1)), len(ref_names), r["id"])
            fold_m = re.search(
                rf'<details class="role-fold role-refinement" id="{re.escape(aid)}-role-refinement">'
                rf'<summary>Refinement &amp; equivalence theorems <span class="count">(\d+)</span></summary>',
                card,
            )
            self.assertIsNotNone(fold_m, r["id"])
            self.assertEqual(int(fold_m.group(1)), len(ref_names), r["id"])
            if r["id"] == "console.emerg.transmit_lower_byte":
                saw_transmit_lower_byte = True
                self.assertIn(f'href="#{aid}-role-obligation"', assur_m.group(1))
                self.assertIn('→ soundness <span class="count">2</span>', assur_m.group(1))
                self.assertIn(f'id="{aid}-role-obligation"', card)
                self.assertEqual(card.count('class="wit-xref-role">(shown in Obligation)<'), 2)
        self.assertTrue(saw_transmit_lower_byte)

        # 6. Polarity badges omitted & zero coarse formal cards.
        self.assertEqual(reqs_section.count('class="pol-badge'), 0)
        self.assertNotIn("¬ negated", text)
        self.assertNotIn("¬ violation", text)
        self.assertNotIn("✗ rejected", text)
        self.assertNotIn("✓ requires", text)
        self.assertEqual(text.count('class="ev-pill coarse"'), 0)

        # 7. Ambiguities overhaul: explicit declarations, oasis_issue_slug, linked_flows, 5 walkthrough defects, related_flows.
        for amb_id, amb in sorted(self.trace["ambiguities"].items()):
            block_m = re.search(
                rf'<div class="sec-block" id="amb-{amb_id.lower()}"[^>]*>(.*?)(?=<div class="sec-block\b|\Z)',
                ambs_section,
                re.S,
            )
            self.assertIsNotNone(block_m, amb_id)
            blk = block_m.group(1)
            decls_rendered = re.findall(r'<div class="decl-box" data-decl="([^"]+)"', blk)
            self.assertEqual(decls_rendered, amb["declarations"], amb_id)
            if amb["declarations"]:
                # All Lean declarations on AMB cards are collapsed by default inside `.amb-lean-fold`.
                fold_m = re.search(
                    rf'<details class="role-fold amb-lean-fold" id="amb-{amb_id.lower()}-lean">(.*?)</details>\s*</div>\s*$',
                    blk,
                    re.S,
                )
                self.assertIsNotNone(fold_m, f"{amb_id}: expected collapsed amb-lean-fold")
                before_fold = blk[: fold_m.start()]
                self.assertNotIn('<div class="decl-box"', before_fold, amb_id)
                self.assertEqual(
                    re.findall(r'<div class="decl-box" data-decl="([^"]+)"', fold_m.group(1)),
                    amb["declarations"],
                    amb_id,
                )
            # Structured explanation rows render for all AMBs.
            self.assertIn('<dl class="amb-details">', blk, amb_id)
            self.assertIn("<dt>Spec Gap / Contradiction</dt>", blk, amb_id)
            self.assertIn("<dt>Practical Impact</dt>", blk, amb_id)
            self.assertIn("<dt>Formalization &amp; Policy</dt>", blk, amb_id)
            if amb.get("oasis_issue_slug"):
                self.assertIn(f'class="issue-slug-badge"', blk, amb_id)
                self.assertIn(amb["oasis_issue_slug"], blk, amb_id)
            for fid in amb.get("linked_flows") or []:
                self.assertIn(f'href="#{build_site._flow_anchor_id(fid)}"', blk, (amb_id, fid))

        # Dedicated Walkthrough Specification Defects section & TOC group.
        self.assertIn("Walkthrough Specification Defects", ambs_section)
        wt_cards = re.findall(r'<div class="sec-block amb-defect-card" id="(amb-defect-[^"]+)"[^>]*data-amb-defect="([^"]+)"', ambs_section)
        self.assertEqual(tuple(sorted(dname for _, dname in wt_cards)), EXPECTED_WALKTHROUGH_DEFECTS)
        for daid, dname in wt_cards:
            card_m = re.search(rf'<div class="sec-block amb-defect-card" id="{re.escape(daid)}"[^>]*>(.*?)(?=<div class="sec-block\b|\Z)', ambs_section, re.S)
            self.assertIsNotNone(card_m, dname)
            card_html = card_m.group(1)
            fold_m = re.search(
                rf'<details class="role-fold amb-lean-fold" id="{re.escape(daid)}-lean">(.*)</details>\s*</div>',
                card_html,
                re.S,
            )
            self.assertIsNotNone(fold_m, f"{dname}: expected collapsed amb-lean-fold")
            self.assertNotIn('<div class="decl-box"', card_html[: fold_m.start()], dname)
            self.assertIn('<table class="example-table counterexample">', fold_m.group(1), dname)
            self.assertIn('<details class="stmt-fold">', fold_m.group(1), dname)
            self.assertIn('class="flow-chip badge kind-', card_html, dname)
        # Walkthrough Specification Defects are indexed in #book-index Cmd+K items pointing to real section nodes.
        book_m = re.search(r'<script id="book-index" type="application/json">(.*?)</script>', self.text, re.S)
        self.assertIsNotNone(book_m)
        book_data = json.loads(book_m.group(1).replace("<\\/", "</"))
        self.assertNotIn("globals", book_data)
        defect_cmdk = [it for it in book_data["cmdk_items"] if it.get("k") == "defect"]
        self.assertEqual(len(defect_cmdk), len(wt_cards))
        cmdk_hashes = {it["hash"] for it in defect_cmdk}
        for daid, _ in wt_cards:
            self.assertIn(f"#{daid}", cmdk_hashes)
        for it in defect_cmdk:
            self.assertIn(it["node"], book_data["nodes"])

        # Walkthrough related_flows ("Coupled walkthroughs") chips on every walkthrough card.
        flows_section = text.split('id="view-flows"', 1)[1].split('id="view-oasis"', 1)[0]
        self.assertEqual(flows_section.count('<span class="lbl">Coupled walkthroughs</span>'), len(self.trace["flows"]))
        expected_rel = sum(len(f.get("related_flows") or []) for f in self.trace["flows"])
        actual_rel = sum(
            len(re.findall(r'class="flow-chip badge kind-', m.group(1)))
            for m in re.finditer(r'<span class="lbl">Coupled walkthroughs</span>(.*?)</div>', flows_section, re.S)
        )
        self.assertEqual(actual_rel, expected_rel)

    def test_full_build_specbook_navigation_and_index(self) -> None:
        body = without_scripts(self.text)
        # 1. Pure Spec-Book Reader shell: zero Overview/Atlas/Global Audit/Banner; lands directly on first OASIS section.
        self.assertNotIn('id="view-switch"', body)
        self.assertNotIn('id="view-overview"', body)
        self.assertNotIn('id="spec-banner"', body)
        self.assertNotIn('class="book-nav-global"', body)
        self.assertNotIn('class="stack-atlas"', body)
        self.assertNotIn('class="atlas-audit-row"', body)
        for absent_nav in ("overview", "attention", "all-ambs", "all-flows", "all-reqs", "all-oasis"):
            self.assertNotIn(f'data-book-nav="{absent_nav}"', body)
        # Single top-of-sidebar "All Sections" entry maps to __search__ and sits before Chapter 2.
        self.assertRegex(
            body,
            r'<nav class="book-tree" id="book-tree"[^>]*>\s*'
            r'<button type="button" class="book-nav-btn book-nav-all" data-book-nav="__search__"[^>]*>'
            r'<span class="nav-sec">All</span><span class="nav-title">All Sections</span></button>',
        )
        self.assertIn('id="cmdk-trigger"', body)
        self.assertIn('id="cmdk-modal"', body)
        self.assertIn('id="book-section-header"', body)
        self.assertIn('id="book-breadcrumb"', body)
        self.assertIn('id="book-local-tabs"', body)
        self.assertIn('id="book-pager"', body)
        self.assertRegex(body, r'<section id="view-oasis" class="view-panel"(?![^>]*\bhidden\b)[^>]*>')
        for v in ("flows", "reqs", "ambs"):
            self.assertRegex(body, rf'<section id="view-{v}" class="view-panel"[^>]*\bhidden\b')
        # Local 4-tab bar follows Spec-Book reading order: Verbatim OASIS -> Walkthroughs -> Requirements -> Ambiguities.
        tab_ids = re.findall(r'data-local-tab="([a-z]+)"', body)
        self.assertEqual(tab_ids, ["oasis", "flows", "reqs", "ambs"])
        self.assertRegex(body, r'<button[^>]*id="tab-oasis"[^>]*aria-selected="true"')
        # Scroll-spy & dynamic in-page TOC CSS/JS hooks are present.
        for hook in (".book-page-toc", ".book-page-toc-btn", ".scroll-current", ".scope-parent", "rebuildPageToc", "syncScrollSpy"):
            self.assertIn(hook, self.text)

        # 2. Clean sidebar starts directly with OASIS VIRTIO 1.4 + Collapse/Expand + #book-toc-filter + Chapter Tree.
        self.assertIn('<span class="book-nav-heading">OASIS VIRTIO 1.4</span>', body)
        self.assertIn('id="book-toc-filter"', body)
        self.assertIn('id="toc-collapse-all"', body)
        self.assertIn('id="toc-expand-all"', body)

        # 3. Parse #book-index JSON and verify default_node, exact DOM-to-BOOK parity & zero orphans across all views.
        bm = re.search(r'<script id="book-index" type="application/json">(.*?)</script>', self.text, re.S)
        self.assertIsNotNone(bm)
        raw_book = bm.group(1)
        self.assertNotIn("</", raw_book)
        book = json.loads(raw_book.replace("<\\/", "</"))
        self.assertNotIn("globals", book)
        self.assertEqual(book["chapters"], ["ch-2", "ch-3", "ch-4", "ch-5", "ch-6", "ch-7", "ch-app"])
        self.assertIn("ch-5", book["nodes"])
        self.assertIn("sec-5-3", book["nodes"])
        self.assertIn("sec-5-4", book["nodes"])
        self.assertIn("sec-5-3", book["nodes"]["ch-5"]["children"])
        self.assertIn("sec-5-4", book["nodes"]["ch-5"]["children"])
        self.assertIn("ch-7", book["nodes"])
        # Viewer domain registry must stay in strict 1-to-1 parity with check_trace.CANONICAL_DOMAINS
        self.assertEqual(set(build_site.DOMAIN_ORDER), set(build_site.check_trace.CANONICAL_DOMAINS))
        self.assertEqual(set(build_site.DOMAIN_META.keys()), set(build_site.check_trace.CANONICAL_DOMAINS))
        # Every pinned Chapter 5 OASIS device description must appear in Spec-Book ch-5 navigation
        for fname, meta in build_site.oasis_tex.OASIS_PIN["files"].items():
            if fname.startswith("device-types/") and fname.endswith("/description.tex"):
                dev_node = "sec-" + meta["section"].replace(".", "-")
                self.assertIn(dev_node, book["nodes"], f"Pinned {fname} missing from book nodes")
                self.assertIn(dev_node, book["nodes"]["ch-5"]["children"], f"Pinned {fname} missing from ch-5")
        # §5.4 Entropy viewer section carries non-zero reqs, flows, OASIS sentences, and ambiguities
        ent_counts = book["nodes"]["sec-5-4"]["counts"]
        self.assertGreaterEqual(ent_counts["reqs"], 5)
        self.assertGreaterEqual(ent_counts["flows"], 2)
        self.assertGreaterEqual(ent_counts["oasis"], 10)
        self.assertEqual(ent_counts["ambs"], 6)
        self.assertEqual(book["default_node"], book["order"][0])
        self.assertEqual(book["default_node"], "sec-2-1-4")
        self.assertEqual(book["nodes"]["sec-2-1-4"]["default_tab"], "oasis")
        self.assertEqual(build_site._node_default_tab({"oasis": 5, "flows": 2, "reqs": 3, "ambs": 1}), "oasis")
        self.assertEqual(build_site._node_default_tab({"oasis": 0, "flows": 2, "reqs": 3, "ambs": 1}), "flows")
        self.assertEqual(build_site._node_default_tab({"oasis": 0, "flows": 0, "reqs": 3, "ambs": 1}), "reqs")
        self.assertEqual(build_site._node_default_tab({"oasis": 0, "flows": 0, "reqs": 0, "ambs": 1}), "ambs")
        self.assertEqual(build_site._node_default_tab({"oasis": 0, "flows": 0, "reqs": 0, "ambs": 0}), "oasis")
        self.assertRegex(body, r'data-book-nav="sec-2-1-4"[^>]*aria-current="page"')

        # Doubly-linked leaf reading order covers every leaf node.
        order = book["order"]
        leaves = [nid for nid, nd in book["nodes"].items() if nd["is_leaf"]]
        self.assertEqual(set(order), set(leaves))
        for i, nid in enumerate(order):
            nd = book["nodes"][nid]
            self.assertEqual(nd["prev"], order[i - 1] if i > 0 else None, nid)
            self.assertEqual(nd["next"], order[i + 1] if i + 1 < len(order) else None, nid)

        req_tags = re.findall(r'<article class="req-card"[^>]*>', body)
        flow_tags = re.findall(r'<article class="flow-card"[^>]*>', body)
        oasis_view = body.split('id="view-oasis"', 1)[1].split('id="view-ambs"', 1)[0]
        oasis_blocks = re.findall(r'(<div class="sec-block"[^>]*>.*?)(?=<div class="sec-block"|\Z)', oasis_view, re.S)
        ambs_view = body.split('id="view-ambs"', 1)[1].split("<footer", 1)[0]
        amb_tags = re.findall(r'<div class="sec-block(?: amb-defect-card)?" id="amb-[^"]+"[^>]*>', ambs_view)

        def attr(tag: str, name: str) -> str:
            mm = re.search(rf'{name}="([^"]*)"', tag)
            return mm.group(1) if mm else ""

        # Zero orphans across all cards/sections.
        for label, tags in (
            ("req", req_tags),
            ("flow", flow_tags),
            ("oasis", [blk.split(">", 1)[0] for blk in oasis_blocks]),
            ("amb", amb_tags),
        ):
            for t in tags:
                bn = attr(t, "data-book-node")
                bns = attr(t, "data-book-nodes").split()
                self.assertIn(bn, book["nodes"], (label, bn))
                self.assertTrue(bns and all(x in book["nodes"] for x in bns), (label, bns))

        # Exact counts per node match DOM elements tagged with that node (zero `attention` key).
        for nid, nd in book["nodes"].items():
            self.assertNotIn("attention", nd["counts"], nid)
            dom_reqs = sum(1 for t in req_tags if nid in attr(t, "data-book-nodes").split())
            dom_flows = sum(1 for t in flow_tags if nid in attr(t, "data-book-nodes").split())
            dom_oasis = sum(
                blk.count('class="sent-row')
                for blk in oasis_blocks
                if nid in attr(blk.split(">", 1)[0], "data-book-nodes").split()
            )
            dom_ambs = sum(1 for t in amb_tags if nid in attr(t, "data-book-nodes").split())
            self.assertEqual(
                {"reqs": dom_reqs, "flows": dom_flows, "oasis": dom_oasis, "ambs": dom_ambs},
                nd["counts"],
                nid,
            )

        # Cmd+K items cover all kinds (`sec`, `req`, `flow`, `amb`, `defect`) and target real nodes only.
        by_k: dict[str, list[dict]] = {}
        for it in book["cmdk_items"]:
            self.assertIn(it["node"], book["nodes"], it)
            by_k.setdefault(it["k"], []).append(it)
        self.assertEqual(len(by_k.get("req", [])), len(self.trace["requirements"]))
        self.assertEqual(len(by_k.get("flow", [])), len(self.trace["flows"]))
        self.assertEqual(len(by_k.get("amb", [])), len(self.trace["ambiguities"]))
        self.assertEqual(len(by_k.get("defect", [])), len(EXPECTED_WALKTHROUGH_DEFECTS))
        self.assertEqual(
            tuple(sorted(it["id"] for it in by_k.get("defect", []))),
            tuple(sorted(d.rsplit(".", 1)[-1] for d in EXPECTED_WALKTHROUGH_DEFECTS)),
        )
        self.assertGreaterEqual(len(by_k.get("sec", [])), len(book["nodes"]))

    def test_domain_registry_and_ch5_coverage_guards_fail_closed(self) -> None:
        """Fail-closed viewer parity guards catch domain drift and missing Ch.5 device sections."""
        build_site._assert_domain_registry_parity()
        orig_order = build_site.DOMAIN_ORDER
        try:
            build_site.DOMAIN_ORDER = tuple(d for d in orig_order if d != "entropy")
            with self.assertRaisesRegex(build_site.BuildError, "Viewer domain registry drift"):
                build_site._assert_domain_registry_parity()
        finally:
            build_site.DOMAIN_ORDER = orig_order

        fake_sents = {"sections": [{"number": "5.4", "label": "§5.4"}]}
        fake_book = build_site.BookModel(
            default_node="sec-5-3",
            chapters=["ch-5"],
            nodes={"ch-5": {"children": ["sec-5-3"]}, "sec-5-3": {"children": []}},
            order=["sec-5-3"],
            cmdk_items=[],
            req_nodes={},
            flow_nodes={},
            oasis_sec_nodes={},
            amb_nodes={},
            defect_nodes={},
            pm_nodes=[],
            wt_defects=[],
            wt_defects_all_nodes=[],
        )
        with self.assertRaisesRegex(build_site.BuildError, "sec-5-4"):
            build_site._assert_chapter5_book_coverage(fake_sents, fake_book)


class TestRenderLeanSource(unittest.TestCase):
    def test_round_trip_with_overlapping_spans(self) -> None:
        src = "theorem foo (x : Nat) : x ≤ x := by\n  -- cm \"str\" <b>&\n  let isW := d.isWrite\n  exact Nat.le_refl x\n"
        spans = [
            {"line": 13, "col": 15, "end_line": 13, "end_col": 22, "kind": "sym", "data": {"sym": "A.isWrite"}},
            {"line": 13, "col": None, "end_line": 14, "end_col": None, "kind": "align", "data": {"marker": 1}},
            {"line": 12, "col": 2, "end_line": 13, "end_col": 10, "kind": "align", "data": {"marker": 2}},
            {"line": 12, "col": 5, "end_line": 12, "end_col": 7, "kind": "sym", "data": {"sym": "In.Comment"}},
            {"line": 11, "col": 0, "end_line": 11, "end_col": 7, "kind": "sym", "data": {"sym": "kw.theorem"}},
            {"line": 99, "col": 0, "end_line": 99, "end_col": 3, "kind": "sym", "data": {"sym": "Out.OfRange"}},
            {"line": 14, "col": 2, "end_line": 14, "end_col": 999, "kind": "sym", "data": {"sym": "Clamped"}},
        ]
        out = build_site.render_lean_source(src, 11, spans)
        self.assertEqual(strip_tags(out), src)
        # sym inside a comment: comment wins, no link emitted.
        self.assertNotIn('data-sym="In.Comment"', out)
        self.assertNotIn("Out.OfRange", out)
        self.assertIn('<span class="lk-sym" data-sym="A.isWrite">isWrite</span>', out)
        # Lowest marker wins where two marks overlap; both appear in the gutter.
        self.assertIn('data-align-ids="1 2"', out)
        self.assertIn('data-marks="①②"', out)
        self.assertIn('<mark class="align" data-align-id="1">', out)
        self.assertIn('<mark class="align" data-align-id="2">', out)
        # Real file line numbers in the gutter; marks never cross a line boundary.
        self.assertEqual(re.findall(r'data-ln="(\d+)"', out), ["11", "12", "13", "14"])
        for line in out.split("\n"):
            self.assertEqual(line.count("<mark"), line.count("</mark>"), line)
            self.assertEqual(line.count("<span"), line.count("</span>"), line)
        self.assertEqual(strip_tags(build_site.render_lean_source("", 3, [])), "")

    def test_round_trip_random_spans(self) -> None:
        import random

        rnd = random.Random(7)
        src = "def f (a : Nat) : Bool :=\n  if a < 3 then true else -- note\n  \"s\" == \"s\" && a % 2 == 0\n"
        lines = src.split("\n")
        for _ in range(200):
            spans = []
            for _k in range(rnd.randint(0, 6)):
                l0 = rnd.randint(1, len(lines))
                l1 = rnd.randint(l0, len(lines))
                spans.append(
                    {
                        "line": l0,
                        "col": rnd.choice([None, rnd.randint(0, 30)]),
                        "end_line": l1,
                        "end_col": rnd.choice([None, rnd.randint(0, 30)]),
                        "kind": rnd.choice(["sym", "align"]),
                        "data": {"sym": "X.y", "marker": rnd.randint(1, 3)},
                    }
                )
            out = build_site.render_lean_source(src, 1, spans)
            self.assertEqual(strip_tags(out), src, spans)

    def test_decl_box_marker_placement_after_docstring_and_attr_strip(self) -> None:
        # Docstring occupies file lines 10-11 and `@[oasis ...]` occupies line 12; `structure Foo`
        # starts at file line 13 and the alignment targets `size_pow2` at exact file line 14.
        ctx = build_site.RenderCtx({"symbol_index": {"LeanVirtio.VqConfig.size": {"user_name": "VqConfig.size"}}})
        d = sample_decl(
            refs=[
                {"c": "LeanVirtio.VqConfig.size", "line": 14, "col": 23, "end_line": 14, "end_col": 27},
                {"c": "Not.In.Index", "line": 15, "col": 2, "end_line": 15, "end_col": 14},
            ]
        )
        alignments = [
            {"sentence_id": "s#1", "oasis_span": "power of 2", "decl": "LeanVirtio.Foo.size_pow2", "in_decl": None,
             "mode": "projection", "file_rel": "LeanVirtio/Sample.lean", "line_start": 14, "line_end": 14,
             "col_start": None, "col_end": None, "polarity": "direct", "note": None, "marker": 1},
            {"sentence_id": "s#1", "oasis_span": None, "decl": "Other", "in_decl": None, "mode": "projection",
             "file_rel": "LeanVirtio/Other.lean", "line_start": 14, "line_end": 14, "col_start": None,
             "col_end": None, "polarity": None, "note": None, "marker": 2},
        ]
        box = build_site._render_decl_box(d, ctx, alignments, role="definition", show_formalizes=True)
        self.assertNotIn("/--", box)
        self.assertNotIn("@[oasis", box)
        self.assertNotIn('data-ln="12"', box)
        self.assertIn('data-ln="13"', box)  # first rendered line is `structure Foo where` (file line 13)
        self.assertIn(
            '<span class="code-line" data-ln="14" data-align-ids="1"><span class="ln-gutter" data-marks="①"></span>'
            '<mark class="align" data-align-id="1">  size_pow2 : ∃ k, cfg.<span class="lk-sym" data-sym="LeanVirtio.VqConfig.size">size</span> = 2 ^ k',
            box,
        )
        self.assertNotIn('data-align-id="2"', box)  # different file: not placed in this box
        self.assertNotIn('data-sym="Not.In.Index"', box)  # not in symbol_index: no link
        code = re.search(r'<pre class="lean-code gutter decl-primary"><code>(.*?)</code></pre>', box, re.S).group(1)
        self.assertEqual(strip_tags(code), SAMPLE_SRC.split("definition]\n", 1)[1])
        # Multi-line @[oasis ...] with brackets inside string literals and line comments strips cleanly.
        multi_src = (
            '@[oasis "r[1]" definition, -- bracket ] in comment\n'
            '  oasis "r2" definition]\n'
            "def bar : Nat := 1\n"
        )
        clean_multi, nl_multi = build_site._strip_decl_header(multi_src, "")
        self.assertEqual(clean_multi, "def bar : Nat := 1\n")
        self.assertEqual(nl_multi, 2)
        # Author note is rendered cleanly below the formal statement without unlocked audit stamps.
        self.assertLess(box.find("decl-primary"), box.find('class="author-note"'))
        self.assertIn('<details class="author-note"><summary>Author note</summary>', box)
        self.assertNotIn("prov-badge p3", box)
        self.assertIn('<p>Sample <code>x</code> bound. continued</p>', box)

    def test_pp_tokens_link_only_indexed_constants_and_shape_badge(self) -> None:
        ctx = build_site.RenderCtx({"symbol_index": {"LeanVirtio.isPowerOfTwo": {"user_name": "isPowerOfTwo"}}})
        d = sample_decl(
            kind="thm",
            name="LeanVirtio.t",
            user_name="LeanVirtio.t",
            shape="iff",
            pp_type="∀ (n : Nat), LeanVirtio.isPowerOfTwo n = true ↔ ∃ k, n = 2 ^ k",
            pp_type_short="∀ (n : Nat), isPowerOfTwo n = true ↔ ∃ k, n = 2 ^ k",
            pp_type_tokens=[
                {"t": "∀ (n : ", "c": None}, {"t": "Nat", "c": "Nat"}, {"t": "), ", "c": None},
                {"t": "isPowerOfTwo", "c": "LeanVirtio.isPowerOfTwo"}, {"t": " n = ", "c": None},
                {"t": "true", "c": "Bool.true"}, {"t": " ↔ ∃ k, n = 2 ^ k", "c": None},
            ],
            source_snippet="theorem t : True := trivial",
        )
        box = build_site._render_decl_box(d, ctx, [], role="refinement")
        stmt = re.search(r'<pre class="lean-code stmt"><code>(.*?)</code></pre>', box, re.S).group(1)
        self.assertEqual(strip_tags(stmt), d["pp_type_short"])
        self.assertIn('<span class="lk-sym" data-sym="LeanVirtio.isPowerOfTwo">isPowerOfTwo</span>', stmt)
        self.assertNotIn('data-sym="Nat"', stmt)
        self.assertNotIn('data-sym="Bool.true"', stmt)
        self.assertIn('<span class="lk-ty">Nat</span>', stmt)
        self.assertIn("⇔ equivalence", box)
        self.assertIn('<details class="src-fold"><summary>Lean source &amp; proof (1 line)</summary>', box)
        non_iff = build_site._render_decl_box(dict(d, shape="non_iff"), ctx, [], role="refinement")
        self.assertNotIn("⇔ equivalence", non_iff)
        self.assertIn("→ soundness lemma", non_iff)

    def test_unindexed_clause_target_never_emits_dead_lk_sym(self) -> None:
        d = sample_decl()
        r = {"id": "r", "roles": {"definition": [d]}}
        a_proj = {
            "sentence_id": "s#1", "oasis_span": "power of 2", "decl": "LeanVirtio.Foo.size_pow2",
            "in_decl": None, "mode": "projection", "file_rel": "LeanVirtio/Sample.lean",
            "line_start": 13, "line_end": 13, "col_start": None, "col_end": None,
            "polarity": "violation-negated", "note": "negated rule", "marker": 1,
        }
        a_branch = dict(a_proj, in_decl="LeanVirtio.Foo", mode="branch", marker=2)
        empty_ctx = build_site.RenderCtx({})
        for a in (a_proj, a_branch):
            rows, hosts = build_site._render_clause_groups([a], r, empty_ctx)
            self.assertEqual(hosts, {"LeanVirtio.Foo"})
            self.assertEqual(len(rows), 1)
            self.assertNotIn("lk-sym", rows[0])
            self.assertNotIn("pol-badge", rows[0])
            self.assertIn("negated rule", rows[0])

    def test_v1_declaration_renders_without_v2_fields(self) -> None:
        box = build_site._render_decl_box(sample_decl())
        self.assertNotIn("data-sym", box)
        self.assertNotIn("<mark", box)
        self.assertNotIn("sig-table", box)
        self.assertNotIn("@[oasis", box)
        self.assertIn('class="lean-code gutter decl-primary"', box)
        self.assertIn('data-ln="13"', box)

    def test_theorem_box_shows_kernel_statement_and_folds_proof(self) -> None:
        box = build_site._render_decl_box(
            {
                "name": "LeanVirtio.sampleThm",
                "user_name": "LeanVirtio.sampleThm",
                "kind": "thm",
                "file_rel": "LeanVirtio/Sample.lean",
                "line_start": 1,
                "line_end": 3,
                "doc_string": "Sample `x` bound.",
                "pp_type": "∀ (x : Nat), x ≤ x",
                "source_snippet": "/-- Sample `x` bound. -/\ntheorem sampleThm (x : Nat) : x ≤ x := by\n  omega",
            }
        )
        self.assertIn('∀ (x : <span class="lk-ty">Nat</span>), x ≤ x', box)
        self.assertIn('<details class="src-fold">', box)
        self.assertIn("omega", box)
        self.assertIn('<div class="decl-doc"><p>Sample <code>x</code> bound.</p></div>', box)
        # Docstring is rendered once as prose, not duplicated inside the code block.
        self.assertNotIn("/--", box)


class TestOasisRendering(unittest.TestCase):
    def test_highlight_preserves_escaped_text(self) -> None:
        s = "The driver MUST set flags < 2 & handle 0."
        rendered = build_site.highlight_oasis_text(s)
        self.assertIn('<span class="rfc-kw">MUST</span>', rendered)
        self.assertIn("&lt;", rendered)
        self.assertIn("&amp;", rendered)

    def test_oasis_span_marks_exact_substring_once(self) -> None:
        unit = {"text": "Queue Size value is always a power of 2 & MUST be < 32768.", "unit_kind": "prose"}
        out = build_site.render_oasis_unit_text(unit, None, [("power of 2", 1), ("MUST", 3)])
        self.assertEqual(strip_tags(out), unit["text"])
        self.assertIn('<mark class="align" data-align-id="1" title="alignment ①">power of 2</mark>', out)
        self.assertIn('<mark class="align" data-align-id="3" title="alignment ③"><span class="rfc-kw">MUST</span></mark>', out)
        # Pre-verified display HTML wins; exact spans wrap inside text nodes without breaking plain-text parity.
        rich = build_site.render_oasis_unit_text(unit, '<table class="spec-table"><tr><td>x</td></tr></table>')
        self.assertEqual(rich, '<div class="oasis-rich"><table class="spec-table"><tr><td>x</td></tr></table></div>')
        rich_hit = build_site.render_oasis_unit_text(
            {"text": "Size 16 * (Queue Size) & < 32768", "unit_kind": "table"},
            '<table class="spec-table"><tr><td>Size</td><td>16 * (Queue Size) &amp; &lt; 32768</td></tr></table>',
            [("16 * (Queue Size)", 2), ("< 32768", 4)],
        )
        self.assertIn('<mark class="align" data-align-id="2" title="alignment ②">16 * (Queue Size)</mark>', rich_hit)
        self.assertIn('<mark class="align" data-align-id="4" title="alignment ④">&lt; 32768</mark>', rich_hit)
        self.assertEqual(strip_tags(rich_hit), "Size16 * (Queue Size) & < 32768")
        # Inline tags (<span class="math">) inside a single cell split cleanly into balanced <mark> nodes,
        # whereas block boundaries (<td>...</td>, <br>) are never crossed.
        inline_split = build_site.render_oasis_unit_text(
            {"text": "16 * (Queue Size)", "unit_kind": "table"},
            '<table class="spec-table"><tr><td><span class="math">16 * </span>(Queue Size)</td></tr></table>',
            [("16 * (Queue Size)", 7)],
        )
        self.assertEqual(inline_split.count("<mark"), inline_split.count("</mark>"))
        self.assertEqual(inline_split.count("<span"), inline_split.count("</span>"))
        self.assertIn('data-align-id="7"', inline_split)
        self.assertEqual(strip_tags(inline_split), "16 * (Queue Size)")
        with self.assertRaises(build_site.BuildError):
            build_site.render_oasis_unit_text(
                {"text": "foo bar", "unit_kind": "prose"}, "<div>foo <br>bar</div>", [("foo bar", 1)]
            )

    def test_span_over_line_break_in_code_listing_is_marked_per_line(self) -> None:
        # The pinned sentence text has collapsed whitespace; the displayed listing keeps line
        # breaks and indentation. A span that continues over a line break must still be marked.
        listing = (
            '<pre class="oasis-code-block"><code>for (;;) {\n'
            "        if (a != b)\n"
            "                break;\n"
            "        next();\n"
            "}</code></pre>"
        )
        unit = {"id": "u#1", "text": "for (;;) { if (a != b) break; next(); }", "unit_kind": "code"}
        out = build_site.render_oasis_unit_text(unit, listing, [("if (a != b) break;", 5), ("next();", 6)])
        self.assertEqual(strip_tags(out), strip_tags(listing))  # layout and text untouched
        marks = re.findall(r'<mark class="align" data-align-id="5"[^>]*>(.*?)</mark>', out, re.S)
        self.assertEqual([html.unescape(m) for m in marks], ["if (a != b)", "break;"])  # no indentation highlighted
        self.assertIn('<mark class="align" data-align-id="6" title="alignment ⑥">next();</mark>', out)

    def test_unplaceable_span_fails_the_build(self) -> None:
        # A marker with no highlighted phrase must not ship: a span crossing table cells is an error.
        unit = {"id": "u#2", "text": "foo bar", "unit_kind": "table"}
        cells = '<table class="spec-table"><tr><td>foo </td><td>bar</td></tr></table>'
        with self.assertRaises(build_site.BuildError) as cm:
            build_site.render_oasis_unit_text(unit, cells, [("foo bar", 1)])
        self.assertIn("u#2", str(cm.exception))
        self.assertIn("foo bar", str(cm.exception))
        with self.assertRaises(build_site.BuildError):
            build_site.render_oasis_unit_text({"id": "u#3", "text": "plain text", "unit_kind": "prose"}, None, [("absent", 2)])
        ok = build_site.render_oasis_unit_text(unit, cells, [("foo", 1), ("bar", 2)])
        self.assertEqual(ok.count("<mark"), 2)

    def test_render_prose_escapes_before_inline_code(self) -> None:
        rendered = build_site.render_prose("Use `a < b` & <script>")
        self.assertEqual(rendered, "Use <code>a &lt; b</code> &amp; &lt;script&gt;")

    def test_render_docstring_reflows_paragraphs_and_lists(self) -> None:
        doc = "Intro line\ncontinued.\n- first `x`\n  wrapped tail\n- second\n\n1. one\n2. two"
        self.assertEqual(
            build_site.render_docstring(doc),
            "<p>Intro line continued.</p>"
            "<ul><li>first <code>x</code> wrapped tail</li><li>second</li></ul>"
            "<ol><li>one</li><li>two</li></ol>",
        )
        # Markdown emphasis as Lean docstrings use it; code spans are shielded and may sit inside emphasis.
        self.assertEqual(
            build_site.render_docstring(
                "**AMB-01 Theorem**: the *exact same* chain.\n"
                "- **Driver `publish` step** keeps `a * b` and `x ** y`\n"
                "- sizes 2 * n and 4 * m, a lone ** marker, snake_case_name"
            ),
            "<p><strong>AMB-01 Theorem</strong>: the <em>exact same</em> chain.</p>"
            "<ul><li><strong>Driver <code>publish</code> step</strong> keeps <code>a * b</code> and <code>x ** y</code></li>"
            "<li>sizes 2 * n and 4 * m, a lone ** marker, snake_case_name</li></ul>",
        )
        self.assertEqual(build_site.render_docstring("*a < b* & **<script>**"), "<p><em>a &lt; b</em> &amp; <strong>&lt;script&gt;</strong></p>")

    def test_formal_dispositions(self) -> None:
        self.assertEqual(build_site.FORMAL_DISPOSITIONS, {"formalized", "implied", "interpretation"})

    def test_symbol_index_json_is_script_safe(self) -> None:
        ctx = build_site.RenderCtx(
            {
                "symbol_index": {
                    "A.b": {
                        "user_name": "A.b", "kind": "defn", "file_rel": "A.lean", "line_start": 1, "line_end": 2,
                        "pp_type_short": "Nat → Nat", "literal": "32768", "doc_string": "First para.\n\nSecond </script> para.",
                        "source_snippet": "def b := </script>",
                        "bound_requirements": [{"req": "r.x", "role": "decision"}],
                        "refs": [{"c": "A.b", "line": 1, "col": 4, "end_line": 1, "end_col": 5}, {"c": "Nat", "line": 1, "col": 0, "end_line": 1, "end_col": 1}],
                    }
                }
            }
        )
        out = build_site.render_symbol_index_json(ctx)
        self.assertNotIn("</script>", out[len('<script id="symbol-index" type="application/json">') : -len("</script>")])
        raw_payload = json.loads(re.search(r">(.*)</script>$", out, re.S).group(1).replace("<\\/", "</"))
        self.assertEqual(raw_payload["_v"], 2)
        self.assertEqual(len(raw_payload["d"]["A.b"]["refs"][0]), 4)  # same-line end_line omitted
        payload = build_site.decode_symbol_index(raw_payload)
        self.assertEqual(payload["A.b"]["doc"], "First para.")
        self.assertEqual(payload["A.b"]["literal"], "32768")
        self.assertEqual(payload["A.b"]["reqs"], ["r.x"])
        self.assertEqual(payload["A.b"]["refs"], [["A.b", 1, 4, 1, 5]])


FLOW_SRC = (
    "def build : List Nat → List Nat\n"   # line 20
    "  | [] => []\n"                       # 21
    "  | [s] =>\n"                         # 22
    "    [mk s 0]\n"                       # 23
    "  | s :: rest =>\n"                   # 24
    "    let flags := NEXT\n"              # 25
    "    mk s flags :: build rest\n"       # 26
    "  | _ => []"                          # 27
)


def flow_decl(name: str = "LeanVirtio.build", line_start: int = 20, src: str = FLOW_SRC) -> dict:
    return {
        "name": name,
        "user_name": name,
        "kind": "defn",
        "file_rel": "LeanVirtio/Spec/Sample.lean",
        "line_start": line_start,
        "line_end": line_start + src.count("\n"),
        "doc_string": "",
        "pp_type": "List Nat → List Nat",
        "source_snippet": src,
    }


def branch_align(marker: int, sid: str, line: int, *, span: str | None = None, **over) -> dict:
    a = {
        "sentence_id": sid, "oasis_span": span, "decl": "LeanVirtio.mk", "in_decl": "LeanVirtio.build",
        "mode": "branch", "file_rel": "LeanVirtio/Spec/Sample.lean", "line_start": line, "line_end": line,
        "col_start": 4, "col_end": 6, "polarity": None, "perspective": "driver-step", "note": None,
        "status": "direct", "marker": marker, "toml_index": marker,
    }
    a.update(over)
    return a


def unit(sid: str, text: str, section: str = "§9.1") -> dict:
    return {
        "id": sid, "text": text, "unit_kind": "prose", "context": "", "required": False,
        "section_label": section, "section_title": "Sample",
    }


class TestFlowRows(unittest.TestCase):
    """Step-row layout of walkthrough cards and excerpt merging (pure functions, synthetic data)."""

    def setUp(self) -> None:
        self.ctx = build_site.RenderCtx({"sentences_ordinals": {"s#2": ["1."], "s#5": ["2.", "(a)"]}})
        self.decl = flow_decl()
        self.other = flow_decl("LeanVirtio.other", 60, "def other : Nat :=\n  mk 1 2")

    def flow(self, units: list[dict], aligns: list[dict], **over) -> dict:
        f = {
            "id": "split.flow.sample", "kind": "algorithm", "actor": "driver", "domain": "split",
            "primary_section": "§9.1", "sections": ["§9.1"], "title": "Sample", "summary": "s",
            "sentences": units, "alignment": aligns, "related_requirements": [],
            "roles": {"definition": [self.decl, self.other]},
        }
        f.update(over)
        return f

    def test_merge_blocks_same_declaration_close_lines_only(self) -> None:
        mk = lambda host, lo, hi, m: {  # noqa: E731
            "kind": "code", "host": host, "lo": lo, "hi": hi, "ctx": 1, "aligns": [{"marker": m}]
        }
        merged = build_site._merge_blocks([mk(self.decl, 26, 26, 3), mk(self.decl, 26, 26, 1), mk(self.decl, 25, 25, 2)])
        self.assertEqual(len(merged), 1)
        self.assertEqual((merged[0]["lo"], merged[0]["hi"]), (25, 26))
        self.assertEqual([a["marker"] for a in merged[0]["aligns"]], [1, 2, 3])
        # One unclaimed line in between still merges (its context lines would touch) ...
        self.assertEqual(len(build_site._merge_blocks([mk(self.decl, 23, 23, 1), mk(self.decl, 25, 25, 2)])), 1)
        # ... three do not, and neither do two declarations.
        self.assertEqual(len(build_site._merge_blocks([mk(self.decl, 21, 21, 1), mk(self.decl, 25, 25, 2)])), 2)
        self.assertEqual(len(build_site._merge_blocks([mk(self.decl, 26, 26, 1), mk(self.other, 61, 61, 2)])), 2)
        # A bridging block joins two groups that were separate before it arrived.
        bridged = build_site._merge_blocks([mk(self.decl, 21, 21, 1), mk(self.decl, 26, 26, 3), mk(self.decl, 23, 24, 2)])
        self.assertEqual(len(bridged), 1)
        self.assertEqual((bridged[0]["lo"], bridged[0]["hi"]), (21, 26))

    def test_flow_rows_group_steps_that_share_lean_lines(self) -> None:
        units = [unit(f"s#{i}", f"step {i}") for i in range(1, 8)]
        units[6]["section_label"] = "§9.2"
        aligns = [
            branch_align(1, "s#1", 61, in_decl="LeanVirtio.other"),  # other declaration
            branch_align(2, "s#2", 26, span="step"),
            branch_align(3, "s#4", 25),                               # s#3 is unaligned, between two sharers
            branch_align(4, "s#5", 26),
            # s#6 unaligned and followed by nothing mergeable in its section
            branch_align(5, "s#7", 26),                               # same lines, but next OASIS section
        ]
        rows = build_site._flow_rows(self.flow(units, aligns), self.ctx)
        self.assertEqual(
            [[u["id"] for u, _aligns in r["units"]] for r in rows], [["s#1"], ["s#2", "s#3", "s#4", "s#5"], ["s#6"], ["s#7"]]
        )
        self.assertEqual([[a["marker"] for a in al] for _u, al in rows[1]["units"]], [[2], [], [3], [4]])
        self.assertEqual([len(r["groups"]) for r in rows], [1, 1, 0, 1])
        self.assertEqual([a["marker"] for a in rows[1]["groups"][0]["aligns"]], [2, 3, 4])
        # Every unit exactly once, in order.
        self.assertEqual([u["id"] for r in rows for u, _aligns in r["units"]], [u["id"] for u in units])

    def test_flow_card_rows_status_and_single_excerpt(self) -> None:
        units = [unit("s#1", "intro text"), unit("s#2", "set the flag now"), unit("s#5", "then chain it"), unit("s#6", "barrier")]
        aligns = [
            branch_align(1, "s#2", 25, span="set the flag", status="abstracted", note="always `NEXT`"),
            branch_align(2, "s#5", 26, all_usages=None,
                         segments=[{"line": 23, "col_start": 5, "end_line": 23, "col_end": 7},
                                   {"line": 26, "col_start": 4, "end_line": 26, "col_end": 6}],
                         line_start=23, line_end=26, col_start=None, col_end=None),
        ]
        f = self.flow(
            units, aligns,
            unit_status={
                "s#1": {"state": "declared", "unaligned": {"status": "narrative", "by": None, "note": None}},
                "s#2": {"state": "aligned"},
                "s#5": {"state": "aligned"},
                "s#6": {"state": "declared", "unaligned": {"status": "subsumed", "by": "s#2", "note": "same `step`"}},
            },
            coverage={"units": 4, "aligned": 2, "requirement": 0, "declared": 2},
            state_map=[{"oasis_term": "flag", "lean": "LeanVirtio.build", "note": None}],
        )
        card = build_site.render_flow_card(f, self.ctx)
        rows_html, evidence = card.split('class="flow-evidence lean-pane"', 1)
        rows = re.split(r'<div class="flow-row(?: no-lean)?"[^>]*>', rows_html)[1:]
        self.assertEqual(len(rows), 3)                      # [s#1] [s#2, s#5] [s#6]
        self.assertEqual(len(re.findall(r'<div class="flow-row no-lean"[^>]*>', card)), 2)
        shared = rows[1]
        self.assertEqual(shared.count('<div class="oasis-unit flow-unit"'), 2)
        self.assertEqual(shared.count('<pre class="lean-code gutter clause-code"'), 1)   # the lines are printed once
        self.assertEqual(shared.count('data-ln="26"'), 1)
        # ±1 context line around the claimed lines 23..26, dedented by the common indentation.
        self.assertEqual(re.findall(r'data-ln="(\d+)"', shared), ["22", "23", "24", "25", "26", "27"])
        code = re.search(r'<pre class="lean-code gutter clause-code"[^>]*><code>(.*?)</code></pre>', shared, re.S).group(1)
        self.assertEqual(strip_tags(code), "\n".join(ln[2:] for ln in FLOW_SRC.split("\n")[2:8]))
        # `all_usages` marks both usage sites (lines 23 and 26) and nothing in between.
        self.assertIn('data-ln="23" data-align-ids="2"', shared)
        self.assertIn('data-ln="26" data-align-ids="2"', shared)
        self.assertIn('data-ln="25" data-align-ids="1"', shared)
        self.assertNotIn('data-ln="24" data-align-ids', shared)
        self.assertIn("LeanVirtio/Spec/Sample.lean:23, 26", shared)
        self.assertIn(">Sample.lean:23, 26<", shared)
        self.assertIn('<span class="st-badge st-abstracted"', shared)
        self.assertIn('<span class="align-note">always <code>NEXT</code></span>', shared)
        self.assertIn('<span class="oasis-ord">1.</span>', shared)          # s#2
        self.assertIn('<span class="oasis-ord">2. (a)</span>', shared)      # s#5 (no lead-in shown: label kept whole)
        # Unaligned units say why, beside nothing.
        self.assertIn('<span class="st-badge st-narrative"', rows[0])
        self.assertIn('<span class="st-badge st-subsumed"', rows[2])
        self.assertIn('<span class="st-by">by <button class="align-badge" type="button" data-align-id="1"', rows[2])
        self.assertIn("flow-nolean", rows[2])
        self.assertIn('<button type="button" class="cov-chip cov-declared"', card)
        self.assertIn('<code class="oasis-term">flag</code>', card)
        # The complete declaration below labels each aligned line with its OASIS phrase.
        self.assertIn('data-ln="25" data-align-ids="1" data-note="① “set the flag”"', evidence)
        self.assertIn('data-ln="23" data-align-ids="2" data-note="② whole sentence"', evidence)
        self.assertIn('data-ln="26" data-align-ids="2" data-note="② whole sentence"', evidence)

    def test_render_lean_source_col_shift_and_gutter_width(self) -> None:
        src = "let x := foo\nbar x"
        spans = [
            {"line": 5, "col": 13, "end_line": 5, "end_col": 16, "kind": "align", "data": {"marker": 1, "label": "① “a”"}},
            {"line": 5, "col": 4, "end_line": 5, "end_col": 16, "kind": "align", "data": {"marker": 2}},
            {"line": 6, "col": 4, "end_line": 6, "end_col": 7, "kind": "sym", "data": {"sym": "X.bar"}},
        ]
        out = build_site.render_lean_source(src, 5, spans, col_shift=4)   # 4 columns were dedented
        self.assertEqual(strip_tags(out), src)
        self.assertIn('<mark class="align" data-align-id="1" data-align-ids="1 2">foo</mark>', out)
        self.assertIn('<span class="lk-sym" data-sym="X.bar">bar</span>', out)
        self.assertIn('data-ln="5" data-align-ids="1 2" data-note="① “a”"', out)
        block = build_site._code_block(out, "clause-code")
        self.assertIn('style="--gutter-marks:2"', block)                   # two markers on line 5
        self.assertNotIn("--gutter-marks", build_site._code_block(build_site.render_lean_source(src, 5, []), "x"))


class TestMultiLayerTransportViewer(unittest.TestCase):
    """Multi-layer Virtqueue + Transport viewer tests using synthetic payloads."""

    def _synthetic_multi_layer(self) -> tuple[dict, dict]:
        oasis_meta = {
            "repository": "https://github.com/oasis-tcs/virtio-spec.git",
            "commit": "abcdef1234567890abcdef1234567890abcdef12",
            "tag": "v1.4-cs02",
            "title": "Virtual I/O Device (VIRTIO) Version 1.4",
            "files": {
                "content.tex": {"section": "2.1-2.6, 2.9, 3, 6", "sha256": "0" * 64},
                "split-ring.tex": {"section": "2.7", "sha256": "1" * 64},
                "packed-ring.tex": {"section": "2.8", "sha256": "2" * 64},
                "transport-pci.tex": {"section": "4.1", "sha256": "3" * 64},
                "transport-mmio.tex": {"section": "4.2", "sha256": "4" * 64},
                "virtio-queue.h": {"section": "Appendix A", "sha256": "5" * 64},
                "notifications-le.c": {"section": "4.2.2", "sha256": "6" * 64},
                "notifications-data-le.c": {"section": "4.1.4.4", "sha256": "7" * 64},
            },
        }
        sections = [
            {"file": "content.tex", "number": "2.1", "label": "§2.1", "tex_label": "device-status", "title": "Device Status Field", "line": 1, "section_kind": "descriptive"},
            {"file": "content.tex", "number": "2.5", "label": "§2.5", "tex_label": "config-space", "title": "Device Configuration Space", "line": 40, "section_kind": "descriptive"},
            {"file": "content.tex", "number": "2.6", "label": "§2.6", "tex_label": "virtqueues", "title": "Virtqueues", "line": 80, "section_kind": "descriptive"},
            {"file": "split-ring.tex", "number": "2.7", "label": "§2.7", "tex_label": "split-virtqueues", "title": "Split Virtqueues", "line": 1, "section_kind": "descriptive"},
            {"file": "packed-ring.tex", "number": "2.8", "label": "§2.8", "tex_label": "packed-virtqueues", "title": "Packed Virtqueues", "line": 1, "section_kind": "descriptive"},
            {"file": "content.tex", "number": "3.1", "label": "§3.1", "tex_label": "device-init", "title": "Device Initialization", "line": 120, "section_kind": "driver_normative"},
            {"file": "transport-pci.tex", "number": "4.1.4.3", "label": "§4.1.4.3", "tex_label": "pci-common-cfg", "title": "Common configuration structure layout", "line": 100, "section_kind": "device_normative"},
            {"file": "transport-mmio.tex", "number": "4.2.2", "label": "§4.2.2", "tex_label": "mmio-regs", "title": "MMIO Device Register Layout", "line": 50, "section_kind": "driver_normative"},
            {"file": "content.tex", "number": "6.1", "label": "§6.1", "tex_label": "reserved-features", "title": "Driver Requirements: Reserved Feature Bits", "line": 300, "section_kind": "driver_normative"},
            {"file": "virtio-queue.h", "number": "Appendix A", "label": "Appendix A", "tex_label": "virtio-queue-h", "title": "virtio-queue.h", "line": 1, "section_kind": "c_header"},
        ]
        mk_s = lambda sid, fn, sec, title, text, req=True: {  # noqa: E731
            "id": sid, "file": fn, "section_label": sec, "section_title": title,
            "text": text, "unit_kind": "prose", "context": "", "required": req,
        }
        sents = [
            mk_s("content.tex#2.1#11111111", "content.tex", "§2.1", "Device Status Field", "The driver MUST NOT clear a device status bit."),
            mk_s("content.tex#2.5#22222222", "content.tex", "§2.5", "Device Configuration Space", "The driver MUST read config_generation before and after multi-byte reads."),
            mk_s("content.tex#2.6#33333333", "content.tex", "§2.6", "Virtqueues", "The device MUST NOT process descriptors before queue_enable."),
            mk_s("split-ring.tex#2.7#44444444", "split-ring.tex", "§2.7", "Split Virtqueues", "Queue Size MUST be a power of 2."),
            mk_s("packed-ring.tex#2.8#55555555", "packed-ring.tex", "§2.8", "Packed Virtqueues", "The driver MUST write flags last."),
            mk_s("transport-pci.tex#4.1.4.3#66666666", "transport-pci.tex", "§4.1.4.3", "Common configuration structure layout", "The device MUST reset when 0 is written to device_status."),
            mk_s("transport-mmio.tex#4.2.2#77777777", "transport-mmio.tex", "§4.2.2", "MMIO Device Register Layout", "The driver MUST verify MagicValue equals 0x74726976."),
            mk_s("content.tex#6.1#88888888", "content.tex", "§6.1", "Driver Requirements: Reserved Feature Bits", "The driver MUST accept VIRTIO_F_VERSION_1."),
        ]
        sentences_doc = {
            "schema_version": 1,
            "oasis": oasis_meta,
            "sections": sections,
            "sentences": sents,
            "counts": {"total_units": len(sents), "required_total": len(sents), "required_normative": 6, "required_descriptive": 2},
        }

        pci_decl = sample_decl(
            name="LeanVirtio.Transport.PciResetPolicy",
            user_name="LeanVirtio.Transport.PciResetPolicy",
            file_rel="LeanVirtio/Transport/Pci.lean",
            source_snippet="structure PciResetPolicy where\n  zeroStatusResets : Bool\n",
        )
        pci_trace_wit = sample_decl(
            name="LeanVirtio.Transport.pciTraceWitness",
            user_name="LeanVirtio.Transport.pciTraceWitness",
            kind="thm",
            file_rel="LeanVirtio/Transport/Proofs/Pci.lean",
            pp_type_short="runPciTrace init acts = ok",
            source_snippet="theorem pciTraceWitness : True := trivial",
            trace_steps=[
                {"step": 1, "side": "lifecycle", "action": "writeStatus ACKNOWLEDGE", "outcome": "ok"},
                {"step": 2, "side": "pci", "action": "selectQueue 0", "outcome": "ok"},
                {"step": 3, "side": "mmio", "action": "writeQueueReady 1", "outcome": "ok"},
                {"step": 4, "side": "bridge", "action": "activateQueue 0", "outcome": "ok"},
                {"step": 5, "side": "config", "action": "readConfigGen", "outcome": "0"},
            ],
        )
        amb15_decl = sample_decl(
            name="LeanVirtio.Transport.amb15Counterexample",
            user_name="LeanVirtio.Transport.amb15Counterexample",
            kind="thm",
            file_rel="LeanVirtio/Transport/Proofs/Pci.lean",
            pp_type_short="pciResetAck = true",
            source_snippet="theorem amb15Counterexample : True := trivial",
        )
        flow_amb_decl = sample_decl(
            name="LeanVirtio.Transport.amb16FlowWitness",
            user_name="LeanVirtio.Transport.amb16FlowWitness",
            kind="thm",
            file_rel="LeanVirtio/Transport/Proofs/Mmio.lean",
            pp_type_short="mmioInterruptAck = true",
            source_snippet="theorem amb16FlowWitness : True := trivial",
        )

        def mk_req(rid, domain, sec, title, sent, disp="formalized", decls=None, **extra):
            r = {
                "id": rid,
                "primary_section": sec,
                "title": title,
                "actor": "driver",
                "modality": "must",
                "disposition": disp,
                "feature_gate": "",
                "ambiguity_ids": [],
                "summary": "",
                "rationale": "",
                "sentences": [sent],
                "roles": {"definition": decls or [sample_decl(name=f"LeanVirtio.{rid.replace('.', '_')}", user_name=rid)]},
            }
            if domain is not None:
                r["domain"] = domain
            r.update(extra)
            return r

        reqs = [
            mk_req("split.layout.pow2", "split", "§2.7", "Split queue size power of two", sents[3]),
            mk_req("packed.flags.order", "packed", "§2.8", "Packed descriptor write order", sents[4]),
            mk_req("lifecycle.status.monotonic", "lifecycle", "§2.1", "Status bits never cleared", sents[0]),
            mk_req("config.gen.atomic", "config", "§2.5", "Config generation consistency", sents[1], disp="implied"),
            mk_req("bridge.enable.gate", "bridge", "§2.6", "Queue enable gates processing", sents[2]),
            mk_req(
                "pci.reset.zero_status", "pci", "§4.1.4.3", "PCI reset on status zero", sents[5],
                disp="interpretation", decls=[pci_decl], ambiguity_ids=["AMB-15"],
            ),
            mk_req("mmio.magic.check", "mmio", "§4.2.2", "MMIO magic header value", sents[6]),
            mk_req("custom_bus.ext.rule", "custom_bus", "§6.1", "Future custom bus rule", sents[7]),
            # Intentionally omit "domain" to ensure zero KeyError and no fallback into Packed.
            mk_req("nodomain.rule", None, "§6.1", "Missing domain fallback rule", sents[7]),
        ]

        flows = [
            {
                "id": "split.flow.sample", "domain": "split", "kind": "protocol", "actor": "coupled",
                "primary_section": "§2.7", "sections": ["§2.7"], "title": "Split ring overview",
                "sentences": [sents[3]], "alignment": [], "related_requirements": ["split.layout.pow2"],
                "roles": {"definition": [flow_decl()]},
                "unit_status": {sents[3]["id"]: {"state": "requirement", "requirements": ["split.layout.pow2"]}},
                "coverage": {"units": 1, "aligned": 0, "requirement": 1, "declared": 0},
            },
            {
                "id": "pci.flow.init_sequence", "domain": "pci", "kind": "state-machine", "actor": "driver",
                "primary_section": "§4.1.4.3", "sections": ["§4.1.4.3"], "title": "PCI initialization flow",
                "sentences": [sents[5]], "alignment": [],
                # Intentionally omit related_requirements to test safe `.get("related_requirements") or []`.
                "roles": {"definition": [pci_decl], "witness": [pci_trace_wit]},
                "unit_status": {sents[5]["id"]: {"state": "requirement", "requirements": ["pci.reset.zero_status"]}},
                "coverage": {"units": 1, "aligned": 0, "requirement": 1, "declared": 0},
            },
            {
                "id": "mmio.flow.irq_ack", "domain": "mmio", "kind": "algorithm", "actor": "device",
                "primary_section": "§4.2.2", "sections": ["§4.2.2"], "title": "MMIO interrupt ack flow",
                "sentences": [sents[6]], "alignment": [], "related_requirements": ["mmio.magic.check"],
                "ambiguity_ids": ["AMB-16"],
                "roles": {"definition": [flow_decl()], "ambiguity": [flow_amb_decl]},
                "unit_status": {sents[6]["id"]: {"state": "requirement", "requirements": ["mmio.magic.check"]}},
                "coverage": {"units": 1, "aligned": 0, "requirement": 1, "declared": 0},
            },
        ]

        trace_payload = {
            "schema_version": 2,
            "oasis": oasis_meta,
            "counts": {
                "oasis_total_units": len(sents),
                "oasis_required_total": len(sents),
                "oasis_required_normative": 6,
                "oasis_required_descriptive": 2,
                "oasis_required_covered": len(sents),
                "requirements_total": len(reqs),
                "requirements_by_disposition": {
                    "formalized": 7, "implied": 1, "interpretation": 1, "gap": 0, "out-of-scope": 0,
                },
                "required_sentences_by_disposition": {
                    "formalized": 6, "implied": 1, "interpretation": 1, "gap": 0, "out-of-scope": 0,
                },
                "exported_declarations_total": 100,
                "oasis_tag_bindings_total": 20,
                "flows_total": len(flows),
                "flow_sentences_covered": 3,
                "flow_units_total": 3,
                "flow_units_aligned": 0,
                "flow_units_by_requirement": 3,
                "flow_units_declared_unaligned": 0,
                "oasis_any_linked_units": len(sents),
                "symbol_index_total": 2,
            },
            "symbol_index": {
                "LeanVirtio.Transport.PciResetPolicy": {**pci_decl, "in_trust_surface": False},
                "LeanVirtio.Transport.amb15Counterexample": {**amb15_decl, "in_trust_surface": True},
            },
            "policy_matrices": [
                {
                    "title": "PCI Reset Policy modes",
                    "heading": "PCI Reset Policy matrix",
                    "summary": "Comparison of strict vs. lenient PCI reset handling (`AMB-15`).",
                    "trigger_decls": ["LeanVirtio.Transport.PciResetPolicy"],
                    "ambiguity_ids": ["AMB-15"],
                    "domains": ["pci"],
                    "sections": ["§4.1.4.3"],
                    "fields": ["zeroStatusResets"],
                    "columns": [
                        {"label": "Strict PCI", "values": {"zeroStatusResets": "true"}},
                        {"label": "Deferred", "values": {"zeroStatusResets": "false"}},
                    ],
                }
            ],
            "ambiguities": {
                "AMB-01": {
                    "title": "Zero-Length Read-Only Descriptors After Device-Writable Descriptors",
                    "summary": "Descriptor framing order ambiguity in §2.7.",
                    "sections": ["§2.7"],
                    "linked_requirements": ["split.layout.pow2"],
                },
                "AMB-15": {
                    "title": "PCI Reset Synchronization Timing",
                    "summary": "Driver waits for status readback of 0 after reset write.",
                    "sections": ["§4.1.4.3"],
                    "linked_requirements": ["pci.reset.zero_status"],
                    "declarations": ["LeanVirtio.Transport.amb15Counterexample"],
                },
                "AMB-16": {
                    "title": "MMIO Interrupt Status Bit Semantics",
                    "summary": "Clearing InterruptACK for reserved bits.",
                    "sections": ["§4.2.2"],
                    "linked_requirements": [],
                    "linked_flows": ["mmio.flow.irq_ack"],
                },
            },
            "requirements": reqs,
            "flows": flows,
        }
        return sentences_doc, trace_payload

    def test_multi_domain_toc_never_misfiles_transport_under_packed(self) -> None:
        sentences_doc, trace = self._synthetic_multi_layer()
        page = build_site.build_page(sentences_doc, trace)

        # Spec-Book B+ hierarchical OASIS Chapter Tree renders all active non-empty chapters & sections without misfiling,
        # and prunes empty chapters (`ch-3`, `ch-5`, `ch-app` have 0 sentences/reqs/flows/ambs in this fixture).
        book_m = re.search(r'<script id="book-index" type="application/json">(.*?)</script>', page, re.S)
        self.assertIsNotNone(book_m)
        book = json.loads(book_m.group(1).replace("<\\/", "</"))
        for expected_node in (
            "ch-2", "sec-2-1-4", "sec-2-5", "sec-2-6", "sec-2-7", "sec-2-8",
            "ch-4", "sec-4-1", "sec-4-2", "ch-6", "sec-6",
        ):
            self.assertIn(expected_node, book["nodes"])
            self.assertIn(f'data-book-nav="{expected_node}"', page)
        for empty_ch in ("ch-3", "ch-5", "ch-app"):
            self.assertNotIn(empty_ch, book["nodes"])

        # Packed section node (`sec-2-8`) must contain ONLY packed requirements (zero Transport or unknown domains!).
        packed_cards = re.findall(
            r'<article class="req-card"[^>]*data-req="([^"]+)"[^>]*data-book-nodes="([^"]+)"',
            page,
        )
        sec_2_8_reqs = [rid for rid, nodes in packed_cards if "sec-2-8" in nodes.split()]
        self.assertEqual(sec_2_8_reqs, ["packed.flags.order"])
        for forbidden_prefix in ("lifecycle.", "config.", "bridge.", "pci.", "mmio.", "custom_bus.", "nodomain."):
            self.assertFalse(any(rid.startswith(forbidden_prefix) for rid in sec_2_8_reqs), sec_2_8_reqs)

        # Standalone domain TOC helpers still cleanly partition multi-layer domains.
        toc_flows, _ = build_site.render_flows_view(trace)
        self.assertIn("Split Walkthroughs (§2.7)", toc_flows)
        self.assertIn("Virtio Over PCI Bus (§4.1)", toc_flows)
        self.assertIn("Virtio Over MMIO (§4.2)", toc_flows)
        self.assertNotIn("Packed Walkthroughs (§2.8)", toc_flows)

        toc_oasis, _ = build_site.render_full_oasis_view(sentences_doc, trace)
        for grp in ("§2", "§2.7", "§2.8", "§3", "§4.1", "§4.2", "§6", "Appendix A"):
            self.assertIn(f'data-sec-group="{grp}"', toc_oasis)

    def test_implied_disposition_honest_kpi_dynamic_subtitle_banner_and_footer(self) -> None:
        sentences_doc, trace = self._synthetic_multi_layer()
        page = build_site.build_page(sentences_doc, trace)

        # Concise header subtitle (without parenthetical domain list) with full active-domain tooltip, plus GitHub repo link.
        self.assertIn(
            '<span title="OASIS VIRTIO 1.4 (Virtqueues &amp; Transport: Lifecycle / Config / Bridge / PCI / MMIO &amp; Custom Bus) ↔ Lean 4">'
            "VIRTIO 1.4 &harr; Lean 4</span>",
            page,
        )
        self.assertIn(
            'class="repo-link" href="https://github.com/google/lean-virtio"',
            page,
        )
        # Pure Virtqueue+Transport subtitle (without custom_bus) and Virtqueue-only subtitle.
        std_trace = json.loads(json.dumps(trace))
        std_trace["requirements"] = [r for r in std_trace["requirements"] if r.get("domain") != "custom_bus"]
        self.assertEqual(
            build_site.render_header_subtitle(sentences_doc, std_trace),
            '<span title="OASIS VIRTIO 1.4 (Virtqueues &amp; Transport: Lifecycle / Config / Bridge / PCI / MMIO) ↔ Lean 4">'
            "VIRTIO 1.4 &harr; Lean 4</span>",
        )
        vq_only = json.loads(json.dumps(trace))
        vq_only["requirements"] = [r for r in vq_only["requirements"] if r.get("domain") in {"split", "packed"}]
        vq_only["flows"] = [f for f in vq_only["flows"] if f.get("domain") in {"split", "packed"}]
        self.assertEqual(
            build_site.render_header_subtitle(sentences_doc, vq_only),
            '<span title="OASIS VIRTIO 1.4 (§2.7 Split &amp; §2.8 Packed) ↔ Lean 4">'
            "VIRTIO 1.4 &harr; Lean 4</span>",
        )
        # Zero audit banner, zero disposition summary KPIs, zero layer-filter pills.
        self.assertNotIn('id="spec-banner"', page)
        self.assertNotIn('class="layer-breakdown"', page)
        self.assertNotIn("semantic lock active", page)
        # Dynamic scope & provenance in footer (not hardcoded to split-ring.tex/packed-ring.tex/v1.4-cs01).
        self.assertIn("transport-pci.tex", page)
        self.assertIn("transport-mmio.tex", page)
        self.assertIn("notifications-le.c", page)
        self.assertIn("notifications-data-le.c", page)
        self.assertIn("<code>v1.4-cs02</code>", page)
        self.assertNotIn("v1.4-cs01", page)

        # Footer notice extraction inspects all .h/.c files and skips non-license inline comments.
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / "virtio-queue.h").write_text("/* Example Header License Notice */\nstruct x;\n", encoding="utf-8")
            (d / "notifications-le.c").write_text("le32 { vq_index: 16; /* previously known as vqn */ };\n", encoding="utf-8")
            (d / "extra-hdr.h").write_text("/* SPDX-License-Identifier: BSD-3-Clause */\n", encoding="utf-8")
            meta = {
                "repository": "https://github.com/oasis-tcs/virtio-spec.git",
                "tag": "v1.4-test",
                "files": {
                    "transport-pci.tex": {"section": "4.1"},
                    "virtio-queue.h": {"section": "Appendix A"},
                    "notifications-le.c": {"section": "4.2.2"},
                    "extra-hdr.h": {"section": "Appendix B"},
                },
            }
            footer = build_site.render_footer_notices(oasis_dir=d, oasis_meta=meta)
            self.assertIn("<code>transport-pci.tex</code>", footer)
            self.assertIn("<code>notifications-le.c</code>", footer)
            self.assertIn("<code>extra-hdr.h</code>", footer)
            self.assertIn("<code>v1.4-test</code>", footer)
            self.assertIn("virtio-queue.h Notice", footer)
            self.assertIn("extra-hdr.h Notice", footer)
            self.assertNotIn("notifications-le.c Notice", footer)
            self.assertNotIn("previously known as vqn", footer)

    def test_stable_oasis_anchors_filters_policy_matrices_trace_steps_and_tokens(self) -> None:
        sentences_doc, trace = self._synthetic_multi_layer()
        page = build_site.build_page(sentences_doc, trace)

        # Deterministic section anchors stay stable even with §2.1-§2.6 inserted before §2.7.
        self.assertIn('id="oasis-sec-2-1"', page)
        self.assertIn('id="oasis-sec-2-7"', page)
        self.assertIn('id="oasis-sec-2-8"', page)
        self.assertIn('id="oasis-sec-4-1-4-3"', page)
        self.assertIn('id="oasis-sec-appendix-a"', page)
        self.assertNotIn('id="oasis-sec-0"', page)
        # Deduplication when two sections share the same number.
        seen: set[str] = set()
        a1 = build_site._oasis_sec_anchor({"number": "4.1", "tex_label": "pci-a"}, seen)
        a2 = build_site._oasis_sec_anchor({"number": "4.1", "tex_label": "pci-b"}, seen)
        self.assertEqual(a1, "oasis-sec-4-1")
        self.assertEqual(a2, "oasis-sec-4-1-pci-b")

        # Audit filter selects/bars removed; Spec-Book tree filter, navigation & search cache intact.
        for removed in (
            'id="filter-domain"',
            'id="filter-flow-domain"',
            'id="filter-oasis-section"',
            'id="filter-oasis-domain"',
            'id="filter-amb-domain"',
            'id="filter-amb-section"',
            'id="filter-layer"',
            'id="filter-ring"',
        ):
            self.assertNotIn(removed, page)
        self.assertIn("function navigateBook(nodeId, tab, opts)", page)
        self.assertIn("function filterTreeContainer(container, q)", page)
        self.assertIn("el._searchText", page)

        # Generalized policy matrix rendered both on triggering PCI req card and in Ambiguities view (no p1 badge).
        self.assertIn("PCI Reset Policy modes", page)
        self.assertIn("PCI Reset Policy matrix", page)
        self.assertIn("Strict PCI", page)
        self.assertNotIn('class="prov-badge p1"', page)
        # Direct ambiguity decl (AMB-15) and flow-sourced ambiguity decl (AMB-16) both render in Ambiguities view.
        ambs_view = page.split('id="view-ambs"', 1)[1].split("<footer", 1)[0]
        self.assertIn('data-decl="LeanVirtio.Transport.amb15Counterexample"', ambs_view)
        self.assertIn('data-decl="LeanVirtio.Transport.amb16FlowWitness"', ambs_view)
        self.assertIn("mmio.flow.irq_ack", ambs_view)

        # Transport traceSteps sides render with dedicated persp-*-step badges and CSS definitions.
        for side in ("lifecycle", "pci", "mmio", "bridge", "config"):
            self.assertIn(f'class="persp-badge persp-{side}-step">{side}</span>', page)
            self.assertIn(f".persp-{side}-step", page)

        # Expanded Lean 4 keywords & types highlight cleanly.
        hl = build_site.highlight_lean_code(
            "module\npublic section\nprivate class C where\n  f : BitVec 16 → Fin 4 → Array ByteArray → Prod Nat Bool\n"
            "instance : C := do\n  have h := true\n  show C\n  return ⟨⟩"
        )
        for kw in ("module", "public", "private", "section", "class", "instance", "do", "have", "show", "return"):
            self.assertIn(f'<span class="lk-kw">{kw}</span>', hl)
        for ty in ("BitVec", "Fin", "Array", "ByteArray", "Prod"):
            self.assertIn(f'<span class="lk-ty">{ty}</span>', hl)

    def test_multi_layer_schema_v1_and_refresh_flag(self) -> None:
        sentences_doc, trace = self._synthetic_multi_layer()
        for k in ("symbol_index", "policy_matrices", "flows"):
            trace.pop(k, None)
        trace["schema_version"] = 1
        page = build_site.build_page(sentences_doc, trace)
        self.assertIn("Virtio Over PCI Bus", page)
        self.assertIn("Virtio Over MMIO", page)
        self.assertIn('id="oasis-sec-4-1-4-3"', page)
        self.assertNotIn('<table class="policy-matrix">', page)

        # Verify --refresh flag propagates to ensure_trace_payload(..., refresh=True).
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            with mock.patch.object(build_site, "ensure_trace_payload", return_value=(sentences_doc, trace)) as m_ens:
                rc = build_site.main(["--output-dir", td, "--refresh"])
                self.assertEqual(rc, 0)
                m_ens.assert_called_once_with(build_site.PKG_DIR, refresh=True)
                self.assertTrue((Path(td) / "index.html").is_file())

    def test_summary_counts_header_subtitle_and_ch4_domains(self) -> None:
        _sentences_doc, trace = self._synthetic_multi_layer()
        # Summary-only counts with check_trace.py requirements_by_domain drive header subtitle across all 7 domains.
        t_summary = json.loads(json.dumps(trace))
        t_summary["requirements"] = []
        t_summary["flows"] = []
        t_summary["counts"]["requirements_by_domain"] = {
            "split": 35,
            "packed": 22,
            "lifecycle": 10,
            "config": 4,
            "bridge": 5,
            "pci": 12,
            "mmio": 9,
        }
        self.assertEqual(
            build_site.render_header_subtitle({"sections": []}, t_summary),
            '<span title="OASIS VIRTIO 1.4 (Virtqueues &amp; Transport: Lifecycle / Config / Bridge / PCI / MMIO) ↔ Lean 4">'
            "VIRTIO 1.4 &harr; Lean 4</span>",
        )
        # Chapter 4 intro (§4) maps to canonical transport domains instead of "other".
        self.assertEqual(build_site._section_label_to_domains("§4"), ["pci", "mmio"])

    def test_sent_anchor_preserves_collision_suffix(self) -> None:
        self.assertEqual(
            build_site._sent_anchor("transport-pci.tex:dev-notification-capability#bd275d73"),
            "sent-bd275d73",
        )
        self.assertEqual(
            build_site._sent_anchor("transport-pci.tex:dev-notification-capability#bd275d73-2"),
            "sent-bd275d73-2",
        )
        self.assertEqual(
            build_site._sent_anchor("transport-pci.tex:dev-notification-capability#bd275d73-12"),
            "sent-bd275d73-12",
        )

        sentences_doc, trace = self._synthetic_multi_layer()
        base_sent = dict(sentences_doc["sentences"][5])
        s1 = {**base_sent, "id": "transport-pci.tex:dev-notification-capability#bd275d73", "text": "First identical clause."}
        s2 = {**base_sent, "id": "transport-pci.tex:dev-notification-capability#bd275d73-2", "text": "First identical clause."}
        sentences_doc["sentences"].extend([s1, s2])
        pci_req = next(r for r in trace["requirements"] if r["id"] == "pci.reset.zero_status")
        pci_req["sentences"] = list(pci_req["sentences"]) + [s1, s2]

        page = build_site.build_page(sentences_doc, trace)
        self.assertIn('id="sent-bd275d73"', page)
        self.assertIn('id="sent-bd275d73-2"', page)
        self.assertIn('href="#sent-bd275d73-2"', page)
        self.assertNotIn("sent-275d73-2", page)

    def test_topbar_offset_and_sticky_layout(self) -> None:
        sentences_doc, trace = self._synthetic_multi_layer()
        page = build_site.build_page(sentences_doc, trace)

        # Dynamic sticky topbar height (--topbar-h) for sidebar, layout, sticky panes, and hash targets.
        self.assertRegex(page, r"--topbar-h:\s*\d+px;")
        self.assertIn("top: var(--topbar-h);", page)
        self.assertIn("height: calc(100vh - var(--topbar-h));", page)
        self.assertIn("min-height: calc(100vh - var(--topbar-h));", page)
        self.assertIn("scroll-margin-top: calc(var(--topbar-h) + 16px);", page)
        self.assertIn("--sticky-top: calc(var(--topbar-h) + 10px);", page)
        self.assertNotIn("top: 54px;", page)
        self.assertNotIn("scroll-margin-top: 70px;", page)
        self.assertIn("function syncTopbarHeight()", page)
        self.assertIn('setProperty("--topbar-h"', page)
        self.assertIn("new ResizeObserver(syncTopbarHeight)", page)


class TestReadabilityTier0AndTier1(unittest.TestCase):
    """Focused synthetic regression tests for Tier 0 + Tier 1 readability, semantic audit, and ARIA changes."""

    def test_shape_badge_role_aware_iff_heads_and_refinement_scope(self) -> None:
        ctx = build_site.RenderCtx(
            {
                "symbol_index": {
                    "LeanVirtio.checkRule": sample_decl(name="LeanVirtio.checkRule", user_name="checkRule", kind="defn"),
                    "LeanVirtio.RuleOk": sample_decl(name="LeanVirtio.RuleOk", user_name="RuleOk", kind="defn"),
                }
            }
        )
        thm_non_iff = sample_decl(name="LeanVirtio.t1", user_name="t1", kind="thm", shape="non_iff")
        # Witness and ambiguity theorems suppress misleading "→ soundness lemma".
        self.assertEqual(build_site.shape_badge(thm_non_iff, role="witness", ctx=ctx), "")
        self.assertEqual(build_site.shape_badge(thm_non_iff, role="ambiguity", ctx=ctx), "")
        # Refinement theorems retain "→ soundness lemma" and add scope badge.
        ref_dec = build_site.shape_badge(thm_non_iff, role="refinement", ctx=ctx, ref_info={"references": "decision_only"})
        self.assertIn("soundness lemma", ref_dec)
        self.assertIn('class="ref-scope-badge decision-only"', ref_dec)
        ref_prop = build_site.shape_badge(thm_non_iff, role="refinement", ctx=ctx, ref_info={"references": "prop"})
        self.assertIn('class="ref-scope-badge bridges"', ref_prop)
        # Iff theorem renders .decl-iff-heads bar with indexed .lk-sym links.
        thm_iff = sample_decl(
            name="LeanVirtio.tIff",
            user_name="tIff",
            kind="thm",
            shape="iff",
            iff_heads={"lhs": "LeanVirtio.checkRule", "rhs": "LeanVirtio.RuleOk"},
            pp_type_short="checkRule x = true ↔ RuleOk x",
        )
        box = build_site._render_decl_box(thm_iff, ctx, role="refinement", ref_info={"references": "prop"})
        self.assertIn('class="shape-badge iff"', box)
        self.assertIn('class="decl-iff-heads"', box)
        self.assertIn('data-sym="LeanVirtio.checkRule"', box)
        self.assertIn('data-sym="LeanVirtio.RuleOk"', box)
        self.assertIn('class="ref-scope-badge bridges"', box)

    def test_r3b_paired_witnesses_write_confinement_and_tables_first(self) -> None:
        spec_d = sample_decl(name="LeanVirtio.SpecP", user_name="SpecP", kind="defn")
        ref_d = sample_decl(
            name="LeanVirtio.refThm",
            user_name="refThm",
            kind="thm",
            shape="iff",
            pp_type_short="dec x = true ↔ SpecP x",
        )
        pos_d = sample_decl(
            name="LeanVirtio.posWit",
            user_name="posWit",
            kind="thm",
            shape="non_iff",
            pp_type_short="SpecP sampleOk",
            instances=[{"name": "sampleOk", "value": "true"}],
        )
        neg_d = sample_decl(
            name="LeanVirtio.negWit",
            user_name="negWit",
            kind="thm",
            shape="non_iff",
            pp_type_short="¬ SpecP sampleBad",
            literal_fields=[{"field": "flags", "value": "65535"}, {"field": "len", "value": "8"}],
        )
        wc_d = sample_decl(
            name="LeanVirtio.wcThm",
            user_name="wcThm",
            kind="thm",
            shape="non_iff",
            pp_type_short="DisjointWrites mem",
        )
        gate_d = sample_decl(name="LeanVirtio.Feat.F_RING_PACKED", user_name="F_RING_PACKED", kind="defn")
        sym_idx = {d["name"]: d for d in (spec_d, ref_d, pos_d, neg_d, wc_d, gate_d)}
        req = {
            "id": "split.desc.no_write_readable",
            "title": "Do not write readable descriptors",
            "domain": "split",
            "layer": "virtqueue",
            "primary_section": "§2.7.5",
            "actor": "device",
            "modality": "MUST NOT",
            "disposition": "formalized",
            "feature_gate": "VIRTIO_F_RING_PACKED",
            "summary": "",
            "rationale": "",
            "ambiguity_ids": [],
            "sentences": [
                {
                    "id": "split-ring.tex:sec#11111111",
                    "section_label": "§2.7.5",
                    "section_title": "Desc",
                    "text": "The device MUST NOT write to readable descriptors.",
                    "required": True,
                    "unit_kind": "prose",
                    "context": "",
                },
                {
                    "id": "split-ring.tex:sec#22222222",
                    "section_label": "§2.7.5",
                    "section_title": "Desc",
                    "text": "A second required clause without sentence alignment.",
                    "required": True,
                    "unit_kind": "prose",
                    "context": "",
                },
            ],
            "alignment": [
                {
                    "sentence_id": "split-ring.tex:sec#11111111",
                    "oasis_span": "MUST NOT write",
                    "decl": "LeanVirtio.SpecP",
                    "in_decl": None,
                    "mode": "declaration",
                    "file_rel": "LeanVirtio/Sample.lean",
                    "line_start": 10,
                    "line_end": 15,
                    "col_start": None,
                    "col_end": None,
                    "marker": 1,
                    "toml_index": 1,
                }
            ],
            "roles": {
                "spec": [spec_d],
                "refinement": [ref_d],
                "witness": [pos_d, neg_d],
            },
            "positive_witnesses": [pos_d],
            "negative_witnesses": [neg_d],
            "write_confinement_obligation": "device_writes_confined",
            # Deliberately include ref_d (already rendered in refinement) to test cross-ref dedup.
            "write_confinement_theorems": [ref_d, wc_d],
            "evidence": {
                "has_prop": True,
                "has_decision": False,
                "has_iff": True,
                "has_witness": True,
                "feature_paths": ["LeanVirtio.Feat.F_RING_PACKED"],
                "refinements": [{"name": "LeanVirtio.refThm", "shape": "iff", "references": "prop"}],
            },
        }
        ctx = build_site.RenderCtx(
            {
                "symbol_index": sym_idx,
                "requirements": [req],
                "sentences_ordinals": {"split-ring.tex:sec#11111111": ["1."]},
                "vectors": {
                    "LeanVirtio.SpecP": [
                        {
                            "suite": "split_wc_vec",
                            "vectors": [{"id": "c1", "expect": "reject", "input": "x"}],
                        }
                    ]
                },
            }
        )
        card = build_site.render_requirement_card(req, ctx)
        # Unique data-decl per card (ref_d must NOT duplicate inside write_confinement).
        decls = re.findall(r'<div class="decl-box" data-decl="([^"]+)"', card)
        self.assertEqual(len(decls), len(set(decls)))
        # R3b paired witness groups + tables_first + zero "soundness lemma" on witness boxes.
        self.assertIn('class="witness-group wit-pos"', card)
        self.assertIn('class="witness-group wit-neg"', card)
        self.assertIn('class="witness-group-title accept"', card)
        self.assertIn('class="witness-group-title reject"', card)
        self.assertIn('<details class="stmt-fold">', card)
        self.assertIn("65535 (0xffff)", card)  # P1 hex literal >= 16
        self.assertIn("<code>8</code>", card)  # < 16 stays plain decimal
        # Write confinement pill + fold + cross-ref for already-shown refThm.
        self.assertIn('class="ev-pill wc"', card)
        self.assertIn('class="role-fold role-write_confinement"', card)
        self.assertIn("device_writes_confined", card)
        self.assertIn('class="card-crosslinks inline wit-xrefs"', card)
        # Hybrid labels, test vectors pill, feature_path .lk-sym, ordinals, and ZERO partial/attention audit stamps.
        self.assertIn("Spec rule (Prop)", card)
        self.assertIn('class="ev-pill vec"', card)
        self.assertIn('data-jump-fold="vec"', card)
        self.assertIn('data-sym="LeanVirtio.Feat.F_RING_PACKED"', card)
        self.assertNotIn('class="ev-pill partial"', card)
        self.assertNotIn('class="unit-coarse-badge"', card)
        self.assertNotIn("data-attention=", card)
        self.assertIn('<span class="oasis-ord">1.</span>', card)
        self.assertIn('class="oasis-sticky"', card)

    def test_primary_decl_dedup_align_block_and_walkthrough_excerpt_more(self) -> None:
        long_src = "\n".join(f"  field_{i} : Nat" for i in range(1, 26))
        full_src = "structure BigStruct where\n" + long_src
        d = sample_decl(
            name="LeanVirtio.BigStruct",
            user_name="BigStruct",
            kind="induct",
            file_rel="LeanVirtio/Virtqueue/Big.lean",
            line_start=10,
            line_end=35,
            source_snippet=full_src,
            doc_string="",
        )
        ctx = build_site.RenderCtx({"symbol_index": {d["name"]: d}})
        align = {
            "sentence_id": "s#1",
            "oasis_span": "descriptor layout",
            "decl": d["name"],
            "in_decl": None,
            "mode": "declaration",
            "file_rel": d["file_rel"],
            "line_start": 10,
            "line_end": 35,
            "col_start": None,
            "col_end": None,
            "marker": 1,
            "toml_index": 1,
        }
        group = {"host": d, "aligns": [align], "kind": "code", "lo": 10, "hi": 35, "ctx": 0}
        # 1. Req card primary dedup: emits compact anchor-only head without duplicating 26 lines of code.
        dedup_html = build_site._render_clause_group(group, ctx, dedup_primary={d["name"]})
        self.assertIn("clause-compact clause-ref-only", dedup_html)
        self.assertIn('class="clause-anchor-cue"', dedup_html)
        self.assertIn('class="clause-main"', dedup_html)
        self.assertIn(">Big.lean:10<", dedup_html)
        self.assertIn("LeanVirtio/Virtqueue/Big.lean:10", dedup_html)
        self.assertNotIn("<pre", dedup_html)
        # 2. Walkthrough >20-line repeated declaration-mode excerpt collapses behind .excerpt-more with unique line numbers.
        collapsed_html = build_site._render_clause_group(group, ctx, collapse_long_decl=True)
        self.assertIn('class="lean-code gutter clause-code clause-preview"', collapsed_html)
        self.assertIn('<details class="excerpt-more"><summary>Expand remaining 22 lines (26 total)</summary>', collapsed_html)
        lns = re.findall(r'data-ln="(\d+)"', collapsed_html)
        self.assertEqual(len(lns), 26)
        self.assertEqual(len(lns), len(set(lns)))
        # 3. Whole-declaration / >6-line span emits .align-block + interactive empty <button class="ln-gutter">.
        spans = build_site.RenderCtx.align_spans(d, [align])
        out = build_site.render_lean_source(full_src, 10, spans, interactive_gutter=True)
        self.assertEqual(strip_tags(out), full_src)
        self.assertIn('<mark class="align align-block"', out)
        self.assertIn('<span class="code-line align-block"', out)
        self.assertIn('<button type="button" class="ln-gutter" data-marks="①"', out)
        self.assertEqual(re.findall(r'<button[^>]*class="ln-gutter"[^>]*>([^<]+)</button>', out), [])

    def test_sig_meta_keywords_symbol_index_and_aria_shell(self) -> None:
        # 1. Signature metadata pill + implicit row styling + table-scroll wrapper.
        d_sig = sample_decl(
            name="LeanVirtio.bigThm",
            kind="thm",
            params=[
                {"name": "α", "type": "Type", "explicit": False, "is_prop": False},
                {"name": "x", "type": "Nat", "explicit": True, "is_prop": False},
                {"name": "y", "type": "Nat", "explicit": True, "is_prop": False},
                {"name": "h1", "type": "x < y", "explicit": True, "is_prop": True},
                {"name": "h2", "type": "y < 10", "explicit": True, "is_prop": True},
            ],
            conclusion="x < 10",
        )
        sig_html = build_site._sig_table(d_sig)
        self.assertIn('class="count sig-meta">2 inputs · 2 hypotheses · 1 implicit</span>', sig_html)
        self.assertIn('<tr class="imp"><td class="sig-role">implicit</td>', sig_html)
        self.assertIn('<div class="table-scroll"><table class="sig-table">', sig_html)

        # 2. Expanded Lean 4 keywords & types.
        hl = build_site.highlight_lean_code(
            "noncomputable protected opaque axiom extends true false some none Type Sort Char USize ISize Int8 Int64"
        )
        for kw in ("noncomputable", "protected", "opaque", "axiom", "extends", "true", "false", "some", "none"):
            self.assertIn(f'<span class="lk-kw">{kw}</span>', hl)
        for ty in ("Type", "Sort", "Char", "USize", "ISize", "Int8", "Int64"):
            self.assertIn(f'<span class="lk-ty">{ty}</span>', hl)

        # 3. Symbol index exports parent, is_projection (omitted when False), and in_trust_surface.
        ctx = build_site.RenderCtx(
            {
                "symbol_index": {
                    "A.S.f": {
                        "user_name": "S.f",
                        "kind": "defn",
                        "file_rel": "A.lean",
                        "line_start": 1,
                        "line_end": 1,
                        "parent": "A.S",
                        "is_projection": True,
                        "in_trust_surface": True,
                    },
                    "A.helper": {
                        "user_name": "helper",
                        "kind": "defn",
                        "file_rel": "A.lean",
                        "line_start": 3,
                        "line_end": 3,
                        "is_projection": False,
                        "in_trust_surface": False,
                    },
                }
            }
        )
        sym_raw = build_site.render_symbol_index_json(ctx)
        raw_obj = json.loads(re.search(r">(.*)</script>$", sym_raw, re.S).group(1).replace("<\\/", "</"))
        self.assertEqual(raw_obj["_v"], 2)
        sym = build_site.decode_symbol_index(raw_obj)
        self.assertEqual(sym["A.S.f"]["parent"], "A.S")
        self.assertTrue(sym["A.S.f"]["is_projection"])
        self.assertTrue(sym["A.S.f"]["in_trust_surface"])
        self.assertNotIn("is_projection", sym["A.helper"])
        self.assertFalse(sym["A.helper"]["in_trust_surface"])

        # 4. Template HTML shell, CSS contract & clean Spec-Book JS/ARIA hooks.
        tpl = (Path(build_site.__file__).resolve().parent / "template.html").read_text(encoding="utf-8")
        for token in (
            "<title>LeanVirtio Specification Viewer</title>",
            'class="skip-link"',
            'id="main-content"',
            'id="sidebar-toggle"',
            'id="sidebar-nav"',
            'id="sidebar-backdrop"',
            "#toc-collapse-all",
            "#toc-expand-all",
            "#book-toc-filter",
            'id="book-section-header"',
            'id="book-breadcrumb"',
            'id="book-local-tabs"',
            'id="book-pager"',
            'id="cmdk-trigger"',
            'id="cmdk-modal"',
            'id="cmdk-input"',
            'id="cmdk-results"',
            "<!-- BOOK_NAV -->",
            "<!-- BOOK_INDEX -->",
            "BOOK.default_node",
            'role="tablist"',
            'role="tab"',
            'role="tabpanel"',
            'class="tab-count"',
            'id="filter-status"',
            'id="empty-state"',
            'id="sym-peek-host"',
            'id="back-to-top"',
            "::highlight(spec-search)",
            "content-visibility: auto",
            "prefers-reduced-motion: reduce",
            "@media print",
            "history.pushState",
            "popstate",
            "CSS.highlights",
            "syncSidebarActive",
            "navigateBook",
            "openCmdk",
            "data-flow-row-filter",
            "wrap-toggle",
            "fold-match-pill",
            "glossary-filter",
            "decodeSymbolIndex",
            "provBadgesHtml",
            "axiom-choice",
            "sf-changed",
            "sf-same",
            "issue-slug-badge",
        ):
            self.assertIn(token, tpl, token)
        for removed in (
            ".prov-badge.locked",
            ".prov-badge.unlocked",
            ".prov-badge.p1",
            ".prov-badge.p3",
            ".pol-badge",
            "🔒 locked",
            "data-lock-surface",
            'id="view-overview"',
            "<!-- OVERVIEW_CONTENT -->",
            "<!-- BANNER -->",
            "Specification Audit Viewer",
            "stack-atlas",
            "book-nav-global",
            "Needs attention",
        ):
            self.assertNotIn(removed, tpl, removed)


class TestTier2Features(unittest.TestCase):
    """Focused synthetic unit tests for all Spec Viewer Tier 2 rendering & compaction upgrades."""

    def test_provenance_badges_classical_choice_only_and_no_lock_badges(self) -> None:
        # 1. Even when lock_surface / in_trust_surface / type_hash are present, never emit locked/unlocked/p3 badges.
        for surf in ("trust", "theorem", "witness", None):
            d = sample_decl(
                name=f"LeanVirtio.decl_{surf}",
                lock_surface=surf,
                in_trust_surface=(surf == "trust"),
                type_hash="abcdef1234567890",
                axioms=["propext", "Quot.sound"],
            )
            box = build_site._render_decl_box(d)
            self.assertNotIn('class="prov-badge locked"', box)
            self.assertNotIn('class="prov-badge unlocked"', box)
            self.assertNotIn('class="prov-badge p3"', box)
            self.assertNotIn("🔒 locked", box)
            self.assertNotIn("axiom-choice", box)
            # Clean Author note without unlocked audit stamp.
            self.assertIn('<details class="author-note"><summary>Author note</summary>', box)

        # 2. Classical.choice micro-badge emitted ONLY when "Classical.choice" is in axioms.
        d_cc = sample_decl(
            name="LeanVirtio.helperChoice",
            lock_surface=None,
            type_hash="deadbeef",
            axioms=["Classical.choice", "Quot.sound", "propext"],
        )
        box_cc = build_site._render_decl_box(d_cc)
        self.assertNotIn('class="prov-badge locked"', box_cc)
        self.assertNotIn('class="prov-badge unlocked"', box_cc)
        self.assertIn('class="prov-badge axiom-choice"', box_cc)
        self.assertIn(">Classical.choice</span>", box_cc)
        self.assertIn("Classical.choice, Quot.sound, propext", box_cc)

        # 3. Axiom-free and schema-1 declarations emit no provenance badge in .decl-head.
        for d_clean in (
            sample_decl(name="LeanVirtio.pureDef", lock_surface="trust", axioms=[]),
            sample_decl(),
        ):
            box_clean = build_site._render_decl_box(d_clean)
            self.assertNotIn('class="prov-badge locked"', box_clean)
            self.assertNotIn('class="prov-badge unlocked"', box_clean)
            self.assertNotIn("axiom-choice", box_clean)

    def test_trace_steps_state_fields_delta_dimming_and_multi_run(self) -> None:
        ctx = build_site.RenderCtx(
            {
                "symbol_index": {
                    "LeanVirtio.Transport.runPciBridgedTrace": sample_decl(
                        name="LeanVirtio.Transport.runPciBridgedTrace",
                        user_name="runPciBridgedTrace",
                        kind="defn",
                    ),
                    "LeanVirtio.Transport.runMmioBridgedTrace": sample_decl(
                        name="LeanVirtio.Transport.runMmioBridgedTrace",
                        user_name="runMmioBridgedTrace",
                        kind="defn",
                    ),
                }
            }
        )
        d = sample_decl(
            name="LeanVirtio.Transport.multiRunWit",
            kind="thm",
            trace_runs=[
                {
                    "runner": "LeanVirtio.Transport.runPciBridgedTrace",
                    "steps": [
                        {
                            "step": 1,
                            "side": "pci",
                            "action": "writeStatus ACK",
                            "outcome": "PciStepOutcome.ok { status := 0x01 (ACK) }",
                            "outcome_head": "PciStepOutcome.ok",
                            "state_fields": [{"k": "status", "v": "0x01 (ACK)"}],
                        },
                        {
                            "step": 2,
                            "side": "pci",
                            "action": "writeFeatures 0x10",
                            "outcome": "PciStepOutcome.ok { status := 0x01 (ACK), feats := 0x10 }",
                            "outcome_head": "PciStepOutcome.ok",
                            "state_fields": [
                                {"k": "status", "v": "0x01 (ACK)"},
                                {"k": "feats", "v": "0x10"},
                            ],
                        },
                        {
                            "step": 3,
                            "side": "pci",
                            "action": "reset",
                            "outcome": "PciStepOutcome.resetDone",
                        },
                        {
                            "step": 4,
                            "side": "pci",
                            "action": "writeStatus ACK",
                            "outcome": "PciStepOutcome.ok { status := 0x01 (ACK) }",
                            "outcome_head": "PciStepOutcome.ok",
                            "state_fields": [{"k": "status", "v": "0x01 (ACK)"}],
                        },
                    ],
                },
                {
                    "runner": "LeanVirtio.Transport.runMmioBridgedTrace",
                    "steps": [
                        {
                            "step": 1,
                            "side": "mmio",
                            "action": "writeStatus ACK",
                            "outcome": "MmioStepOutcome.ok { status := 0x01 (ACK) }",
                            "outcome_head": "MmioStepOutcome.ok",
                            "state_fields": [{"k": "status", "v": "0x01 (ACK)"}],
                        },
                    ],
                },
            ],
        )
        tbl = build_site._trace_steps_table(d, ctx)
        self.assertIn("2 runs &middot; 5 steps", tbl)
        self.assertIn("Run 1/2 &middot;", tbl)
        self.assertIn('data-sym="LeanVirtio.Transport.runPciBridgedTrace">runPciBridgedTrace</span>', tbl)
        self.assertIn("(4 steps)", tbl)
        self.assertIn("Run 2/2 &middot;", tbl)
        self.assertIn('data-sym="LeanVirtio.Transport.runMmioBridgedTrace">runMmioBridgedTrace</span>', tbl)
        self.assertIn("(1 step)", tbl)

        # Row-by-row delta verification:
        # Step 1: status changed; Step 2: status SAME (.sf-same), feats CHANGED (.sf-changed);
        # Step 3: fallback to `outcome` resets delta state;
        # Step 4: status CHANGED again (not falsely dimmed against pre-reset step 2!);
        # Run 2 Step 1: status CHANGED (delta state resets between runs!).
        tbody = tbl.split("<tbody>", 1)[1]
        body_rows = re.findall(r"<tr>(.*?)</tr>", tbody, re.S)
        self.assertEqual(len(body_rows), 5)
        self.assertIn('class="sf-item sf-changed"><code class="sf-k">status</code>', body_rows[0])
        self.assertIn('class="sf-head">PciStepOutcome.ok</code>', body_rows[0])
        self.assertIn('class="sf-item sf-same"><code class="sf-k">status</code>', body_rows[1])
        self.assertIn('class="sf-item sf-changed"><code class="sf-k">feats</code>', body_rows[1])
        self.assertNotIn("sf-item", body_rows[2])
        self.assertIn("PciStepOutcome.resetDone", body_rows[2])
        self.assertIn('class="sf-item sf-changed"><code class="sf-k">status</code>', body_rows[3])
        self.assertIn('class="sf-item sf-changed"><code class="sf-k">status</code>', body_rows[4])

    def test_counterexample_eq_rows_highlight_sym_link_and_ne_op(self) -> None:
        ctx = build_site.RenderCtx(
            {
                "symbol_index": {
                    "LeanVirtio.Ambiguities.freeRunningMod16": sample_decl(
                        name="LeanVirtio.Ambiguities.freeRunningMod16",
                        user_name="freeRunningMod16",
                        kind="defn",
                    )
                }
            }
        )
        d = sample_decl(
            name="LeanVirtio.Ambiguities.neTest",
            kind="thm",
            have_bindings=[{"name": "cfg", "value": "{ size := 3, enabled := true }"}],
            eq_rows=[
                {
                    "fn": "LeanVirtio.Ambiguities.freeRunningMod16",
                    "fn_params": ["startIdx", "count", "size"],
                    "args": ["0", "65536", "3"],
                    "op": "≠",
                    "value": "some true",
                },
                {
                    "fn": "Unindexed.helperFn",
                    "fn_params": ["x"],
                    "args": ["false"],
                    "op": "=",
                    "value": "none",
                },
            ],
        )
        out = build_site._example_tables(d, role="ambiguity", ctx=ctx)
        # have_bindings syntax-highlighted + := op
        self.assertIn('<span class="ce-op ce-def">:=</span>', out)
        self.assertIn('<span class="lk-kw">true</span>', out)
        # Indexed fn is clickable .lk-sym; unindexed fn is plain text
        self.assertIn('<span class="lk-sym" data-sym="LeanVirtio.Ambiguities.freeRunningMod16">Ambiguities.freeRunningMod16</span>', out)
        self.assertNotIn('data-sym="Unindexed.helperFn"', out)
        self.assertIn("Unindexed.helperFn", out)
        # Ne row renders ≠ badge + ce-row-ne, args & values syntax-highlighted
        self.assertIn('<tr class="ce-row-ne">', out)
        self.assertIn('<span class="ce-op ce-ne" title="not equal (Ne)">≠</span>', out)
        self.assertIn('<span class="lk-kw">some</span> <span class="lk-kw">true</span>', out)
        self.assertIn('<span class="lk-kw">false</span>', out)
        self.assertIn('<span class="ce-op ce-eq">=</span>', out)

    def test_sig_table_tokenized_and_all_four_binder_infos(self) -> None:
        ctx = build_site.RenderCtx(
            {
                "symbol_index": {
                    "LeanVirtio.VqConfig": sample_decl(name="LeanVirtio.VqConfig", user_name="VqConfig"),
                    "LeanVirtio.ValidCfg": sample_decl(name="LeanVirtio.ValidCfg", user_name="ValidCfg"),
                }
            }
        )
        d = sample_decl(
            name="LeanVirtio.sigDemo",
            kind="thm",
            params=[
                {"name": "α", "type": "Type", "explicit": False, "binder_info": "implicit", "is_prop": False},
                {"name": "β", "type": "Type", "explicit": False, "binder_info": "strict_implicit", "is_prop": False},
                {
                    "name": "inst",
                    "type": "DecidableEq α",
                    "explicit": False,
                    "binder_info": "instance",
                    "is_prop": False,
                },
                {
                    "name": "cfg",
                    "type": "VqConfig",
                    "explicit": True,
                    "binder_info": "explicit",
                    "is_prop": False,
                    "type_tokens": [{"t": "VqConfig", "c": "LeanVirtio.VqConfig"}],
                },
                {
                    "name": "h",
                    "type": "ValidCfg cfg",
                    "explicit": True,
                    "binder_info": "explicit",
                    "is_prop": True,
                    "type_tokens": [
                        {"t": "ValidCfg", "c": "LeanVirtio.ValidCfg"},
                        {"t": " cfg", "c": None},
                    ],
                },
            ],
            conclusion="ValidCfg cfg",
            conclusion_tokens=[
                {"t": "ValidCfg", "c": "LeanVirtio.ValidCfg"},
                {"t": " cfg", "c": None},
            ],
        )
        sig_html = build_site._sig_table(d, ctx)
        self.assertIn('<tr class="imp"><td class="sig-role">implicit</td><td><code>{α}</code></td>', sig_html)
        self.assertIn('<tr class="imp strict-imp"><td class="sig-role">strict implicit</td><td><code>⦃β⦄</code></td>', sig_html)
        self.assertIn('<tr class="inst"><td class="sig-role">instance</td><td><code>[inst]</code></td>', sig_html)
        self.assertIn("1 inputs · 1 hypotheses · 2 implicit · 1 instance", sig_html)
        self.assertIn('<span class="lk-sym" data-sym="LeanVirtio.VqConfig">VqConfig</span>', sig_html)
        self.assertEqual(sig_html.count('data-sym="LeanVirtio.ValidCfg"'), 2)

    def test_shape_kind_obligations_and_refinements_strict_iff(self) -> None:
        expected = {
            "iff": ("iff", "⇔ equivalence"),
            "implication": ("sk-implication", "→ implication"),
            "equality": ("sk-equality", "= equality"),
            "existential": ("sk-existential", "∃ existence"),
            "negation": ("sk-negation", "¬ negation"),
            "conjunction": ("sk-conjunction", "∧ conjunction"),
            "atomic": ("sk-atomic", "assertion"),
        }
        for sk, (cls, lbl) in expected.items():
            d = sample_decl(
                name=f"LeanVirtio.t_{sk}",
                kind="thm",
                shape="iff" if sk == "iff" else "non_iff",
                shape_kind=sk,
            )
            for role in ("obligation", "refinement"):
                badge = build_site.shape_badge(d, role=role)
                self.assertIn(f'class="shape-badge {cls}"', badge, sk)
                self.assertIn(f">{lbl}</span>", badge, sk)
            # NEVER rendered on witness, ambiguity, definition, or decision roles.
            for forbidden_role in ("witness", "ambiguity", "definition", "decision"):
                self.assertEqual(build_site.shape_badge(d, role=forbidden_role), "", (sk, forbidden_role))

        # Strict Iff guard: even if shape_kind="iff" were paired with shape="non_iff", NEVER emit ⇔ equivalence.
        d_non_iff_forged = sample_decl(name="LeanVirtio.t_bad", kind="thm", shape="non_iff", shape_kind="iff")
        self.assertNotIn("⇔ equivalence", build_site.shape_badge(d_non_iff_forged, role="refinement"))

    def test_polarity_badges_omitted(self) -> None:
        d = sample_decl()
        ctx = build_site.RenderCtx({"symbol_index": {d["name"]: d}})
        for idx, pol in enumerate(
            ("violation-negated", "rejection-branch", "positive-guard", "direct"),
            1,
        ):
            a = {
                "sentence_id": "s#1",
                "oasis_span": "rule",
                "decl": d["name"],
                "in_decl": None,
                "mode": "projection",
                "file_rel": d["file_rel"],
                "line_start": 13,
                "line_end": 13,
                "col_start": None,
                "col_end": None,
                "polarity": pol,
                "note": "inversion explanation" if pol != "direct" else None,
                "marker": idx,
            }
            head = build_site._clause_head(a, d, ctx)
            self.assertNotIn("pol-badge", head)
            for lbl in ("¬ violation", "✗ rejected", "✓ requires"):
                self.assertNotIn(lbl, head)
            if pol != "direct":
                self.assertIn("inversion explanation", head)

    def test_ambiguities_explicit_declarations_slug_walkthrough_defects_and_related_flows(self) -> None:
        d_wanted = sample_decl(name="LeanVirtio.WantedAmb", user_name="WantedAmb", kind="thm", pp_type_short="True")
        d_unwanted = sample_decl(name="LeanVirtio.OtherReqNoise", user_name="OtherReqNoise", kind="thm", pp_type_short="True")
        d_defect = sample_decl(
            name="LeanVirtio.Strong.oasis_defect_demo",
            user_name="oasis_defect_demo",
            kind="thm",
            pp_type_short="f 0 ≠ 1",
            doc_string="Demonstrates a bug in walkthrough pseudocode.",
            eq_rows=[{"fn": "LeanVirtio.WantedAmb", "fn_params": ["x"], "args": ["0"], "op": "≠", "value": "1"}],
        )
        u_def = unit("s#def1", "buggy step in walkthrough", "§2.8.21")
        f1 = {
            "id": "packed.flow.one",
            "domain": "packed",
            "kind": "algorithm",
            "actor": "driver",
            "primary_section": "§2.8.21",
            "sections": ["§2.8.21"],
            "title": "Packed flow one",
            "sentences": [u_def],
            "alignment": [
                {
                    "sentence_id": "s#def1",
                    "oasis_span": "buggy step",
                    "decl": d_defect["name"],
                    "in_decl": None,
                    "mode": "declaration",
                    "file_rel": d_defect["file_rel"],
                    "line_start": 10,
                    "line_end": 15,
                    "col_start": None,
                    "col_end": None,
                    "perspective": "driver-step",
                    "marker": 1,
                }
            ],
            "related_requirements": [],
            "related_flows": ["packed.flow.two"],
            "roles": {"definition": [flow_decl()], "ambiguity": [d_defect]},
        }
        f2 = {
            "id": "packed.flow.two",
            "domain": "packed",
            "kind": "protocol",
            "actor": "coupled",
            "primary_section": "§2.8",
            "sections": ["§2.8"],
            "title": "Packed flow two",
            "sentences": [unit("s#two", "other step", "§2.8")],
            "alignment": [],
            "related_requirements": [],
            "related_flows": ["packed.flow.one"],
            "roles": {"definition": [flow_decl()]},
        }
        trace = {
            "symbol_index": {d_wanted["name"]: d_wanted, d_unwanted["name"]: d_unwanted, d_defect["name"]: d_defect},
            "requirements": [
                {
                    "id": "split.shared.req",
                    "domain": "split",
                    "disposition": "interpretation",
                    "roles": {"ambiguity": [d_wanted, d_unwanted]},
                }
            ],
            "flows": [f1, f2],
            "ambiguities": {
                "AMB-99": {
                    "title": "Explicit declaration test",
                    "summary": "Only explicit declarations render.",
                    "oasis_issue_slug": "99-explicit-test-slug",
                    "sections": ["§2.7"],
                    "linked_requirements": ["split.shared.req"],
                    "linked_flows": ["packed.flow.one"],
                    "declarations": [d_wanted["name"]],
                }
            },
        }
        ctx = build_site.RenderCtx(trace)
        toc_ambs, ambs_html = build_site.render_ambiguities_view(trace, ctx)
        # Explicit declarations prevent scraping d_unwanted from split.shared.req.
        self.assertIn('data-decl="LeanVirtio.WantedAmb"', ambs_html)
        self.assertNotIn('data-decl="LeanVirtio.OtherReqNoise"', ambs_html)
        self.assertIn('<span class="issue-slug-badge" title="Tracked specification ambiguity slug">99-explicit-test-slug</span>', ambs_html)
        self.assertIn('href="#flow-packed-flow-one"', ambs_html)
        # Walkthrough Specification Defects section & TOC group.
        self.assertIn("Walkthrough Specification Defects", ambs_html)
        self.assertIn('data-amb-defect="LeanVirtio.Strong.oasis_defect_demo"', ambs_html)
        self.assertIn('<table class="example-table counterexample">', ambs_html)
        self.assertIn('<details class="stmt-fold">', ambs_html)
        self.assertIn('href="#flow-packed-flow-one-sec-2-8-21"', ambs_html)
        self.assertIn('href="#flow-packed-flow-one-role-ambiguity"', ambs_html)
        self.assertIn('data-group="walkthrough-defects"', toc_ambs)
        self.assertIn('href="#amb-defect-oasis-defect-demo"', toc_ambs)
        # Walkthrough card renders `related_flows` as "Coupled walkthroughs" jump chips.
        f1_html = build_site.render_flow_card(f1, ctx)
        self.assertIn('<span class="lbl">Coupled walkthroughs</span>', f1_html)
        self.assertIn('href="#flow-packed-flow-two"', f1_html)

    def test_symbol_index_v2_compaction_roundtrip_and_js_parity(self) -> None:
        import shutil
        import subprocess

        # 1. Empty symbol_index -> `{}` (schema-1 compatible).
        self.assertEqual(
            build_site.render_symbol_index_json(build_site.RenderCtx({})),
            '<script id="symbol-index" type="application/json">{}</script>',
        )
        # 2. v2 compaction with same-line & cross-line refs, provenance, parent, reqs, flows.
        si = {
            "LeanVirtio.S": {
                "user_name": "LeanVirtio.S",
                "kind": "induct",
                "file_rel": "LeanVirtio/Core.lean",
                "line_start": 10,
                "line_end": 10,
                "source_snippet": "structure S",
                "lock_surface": "trust",
                "in_trust_surface": True,
                "type_hash": "12345678",
                "axioms": [],
                "pp_type_short": "Type",
                "doc_string": "Struct doc.",
                "bound_requirements": [{"req": "r.1", "role": "definition"}],
                "refs": [
                    {"c": "LeanVirtio.S", "line": 10, "col": 0, "end_line": 10, "end_col": 9},
                    {"c": "LeanVirtio.S.f", "line": 10, "col": 10, "end_line": 11, "end_col": 2},
                ],
            },
            "LeanVirtio.S.f": {
                "user_name": "S.f",
                "kind": "defn",
                "file_rel": "LeanVirtio/Core.lean",
                "line_start": 12,
                "line_end": 15,
                "source_snippet": "def f (s : S) :=\n  s.value.toNat +\n  s.value.toNat +\n  1\n",
                "parent": "LeanVirtio.S",
                "is_projection": True,
                "lock_surface": None,
                "in_trust_surface": False,
                "type_hash": "87654321",
                "axioms": ["Classical.choice", "propext"],
                "pp_type_short": "S → Nat",
                "doc_string": "",
                "refs": [{"c": "LeanVirtio.S", "line": 12, "col": 4, "end_line": 12, "end_col": 5}],
            },
        }
        ctx = build_site.RenderCtx({"symbol_index": si})
        raw_tag = build_site.render_symbol_index_json(ctx)
        raw_json = re.search(r">(.*)</script>$", raw_tag, re.S).group(1).replace("<\\/", "</")
        wire = json.loads(raw_json)
        self.assertEqual(wire["_v"], 2)
        self.assertIsInstance(wire["_s"], list)
        # Same-line ref is 4-tuple, cross-line ref stays 5-tuple; redundant user_name & line_end omitted;
        # unused lock_surface/type_hash are omitted from the compact wire payload.
        self.assertEqual(len(wire["d"]["LeanVirtio.S"]["refs"][0]), 4)
        self.assertEqual(len(wire["d"]["LeanVirtio.S"]["refs"][1]), 5)
        self.assertNotIn("user_name", wire["d"]["LeanVirtio.S"])
        self.assertNotIn("line_end", wire["d"]["LeanVirtio.S"])
        self.assertNotIn("lock_surface", wire["d"]["LeanVirtio.S"])
        self.assertNotIn("type_hash", wire["d"]["LeanVirtio.S"])
        self.assertEqual(wire["d"]["LeanVirtio.S.f"]["user_name"], "S.f")

        decoded = build_site.decode_symbol_index(wire)
        self.assertEqual(decoded["LeanVirtio.S"]["user_name"], "LeanVirtio.S")
        self.assertEqual(decoded["LeanVirtio.S"]["line_end"], 10)
        self.assertTrue(decoded["LeanVirtio.S"]["in_trust_surface"])
        self.assertEqual(
            decoded["LeanVirtio.S"]["refs"],
            [["LeanVirtio.S", 10, 0, 10, 9], ["LeanVirtio.S.f", 10, 10, 11, 2]],
        )
        self.assertEqual(decoded["LeanVirtio.S.f"]["parent"], "LeanVirtio.S")
        self.assertIsInstance(wire["d"]["LeanVirtio.S.f"]["source_snippet"][1], int)
        self.assertEqual(decoded["LeanVirtio.S.f"]["source_snippet"], si["LeanVirtio.S.f"]["source_snippet"])
        self.assertFalse(decoded["LeanVirtio.S.f"]["in_trust_surface"])
        self.assertEqual(decoded["LeanVirtio.S.f"]["axioms"], ["Classical.choice", "propext"])

        # 3. Legacy v1 plain dict passes through `decode_symbol_index` untouched.
        v1_plain = {"A.x": {"user_name": "A.x", "kind": "defn", "refs": [["A.x", 1, 0, 1, 3]]}}
        self.assertEqual(build_site.decode_symbol_index(v1_plain), v1_plain)

        # 4. Exact JS-Python parity of `decodeSymbolIndex` extracted from `template.html` (if `node` is installed).
        if shutil.which("node"):
            tpl = (Path(build_site.__file__).resolve().parent / "template.html").read_text(encoding="utf-8")
            m_fn = re.search(r"(function decodeSymbolIndex\(raw\)\s*\{.*?\n      \})", tpl, re.S)
            self.assertIsNotNone(m_fn)
            js_code = (
                m_fn.group(1)
                + "\nconst [v2, v1] = JSON.parse(process.argv[1]);\n"
                + "process.stdout.write(JSON.stringify([decodeSymbolIndex(v2), decodeSymbolIndex(v1)]));\n"
            )
            res = subprocess.run(
                ["node", "-e", js_code, json.dumps([wire, v1_plain])],
                capture_output=True,
                text=True,
                check=True,
            )
            js_v2, js_v1 = json.loads(res.stdout)
            self.assertEqual(js_v2, decoded)
            self.assertEqual(js_v1, v1_plain)


class TestSpecBookNavigation(unittest.TestCase):
    """Data-driven OASIS Spec-Book B+ tree, Chapter 5 multi-device scaling, and empty-chapter pruning tests."""

    def _base_sentences_and_trace(self) -> tuple[dict, dict]:
        oasis_meta = {
            "repository": "https://github.com/oasis-tcs/virtio-spec.git",
            "commit": "abcdef1234567890abcdef1234567890abcdef12",
            "tag": "v1.4-cs02",
            "title": "Virtual I/O Device (VIRTIO) Version 1.4",
            "files": {
                "split-ring.tex": {"section": "2.7", "sha256": "1" * 64},
                "packed-ring.tex": {"section": "2.8", "sha256": "2" * 64},
                "transport-pci.tex": {"section": "4.1", "sha256": "3" * 64},
            },
        }
        sections = [
            {"file": "split-ring.tex", "number": "2.7", "label": "§2.7", "tex_label": "split-vq", "title": "Split Virtqueues", "line": 1, "section_kind": "descriptive"},
            {"file": "packed-ring.tex", "number": "2.8", "label": "§2.8", "tex_label": "packed-vq", "title": "Packed Virtqueues", "line": 1, "section_kind": "descriptive"},
            {"file": "transport-pci.tex", "number": "4.1.4.3", "label": "§4.1.4.3", "tex_label": "pci-cfg", "title": "Common configuration structure layout", "line": 10, "section_kind": "device_normative"},
        ]
        sents = [
            {"id": "split-ring.tex#2.7#11111111", "file": "split-ring.tex", "section_label": "§2.7", "section_title": "Split Virtqueues", "text": "Queue Size MUST be a power of 2.", "unit_kind": "prose", "context": "", "required": True},
            {"id": "packed-ring.tex#2.8#22222222", "file": "packed-ring.tex", "section_label": "§2.8", "section_title": "Packed Virtqueues", "text": "Driver MUST write flags last.", "unit_kind": "prose", "context": "", "required": True},
            {"id": "transport-pci.tex#4.1.4.3#33333333", "file": "transport-pci.tex", "section_label": "§4.1.4.3", "section_title": "Common configuration structure layout", "text": "Device MUST reset on zero status.", "unit_kind": "prose", "context": "", "required": True},
        ]

        def mk_req(rid: str, domain: str, sec: str, title: str, sent: dict) -> dict:
            return {
                "id": rid,
                "domain": domain,
                "primary_section": sec,
                "title": title,
                "actor": "driver",
                "modality": "must",
                "disposition": "formalized",
                "feature_gate": "",
                "ambiguity_ids": [],
                "summary": "",
                "rationale": "",
                "sentences": [sent],
                "roles": {"definition": [sample_decl(name=f"LeanVirtio.{rid.replace('.', '_')}", user_name=rid)]},
            }

        reqs = [
            mk_req("split.layout.pow2", "split", "§2.7", "Split queue size power of two", sents[0]),
            mk_req("packed.flags.order", "packed", "§2.8", "Packed flags write order", sents[1]),
            mk_req("pci.common.reset", "pci", "§4.1.4.3", "PCI common config reset", sents[2]),
        ]
        sdoc = {
            "schema_version": 1,
            "oasis": oasis_meta,
            "sections": sections,
            "sentences": sents,
            "counts": {"total_units": len(sents), "required_total": len(sents), "required_normative": len(sents), "required_descriptive": 0},
        }
        tdoc = {
            "schema_version": 2,
            "oasis": oasis_meta,
            "counts": {
                "oasis_total_units": len(sents),
                "oasis_required_total": len(sents),
                "oasis_required_covered": len(sents),
                "oasis_required_normative": len(sents),
                "oasis_required_descriptive": 0,
                "requirements_total": len(reqs),
                "oasis_tag_bindings_total": len(reqs),
                "exported_declarations_total": 10,
                "requirements_by_disposition": {"formalized": len(reqs), "implied": 0, "interpretation": 0, "gap": 0, "out-of-scope": 0},
                "required_sentences_by_disposition": {"formalized": len(sents), "implied": 0, "interpretation": 0, "gap": 0, "out-of-scope": 0},
            },
            "requirements": reqs,
            "flows": [],
            "ambiguities": {},
        }
        return sdoc, tdoc

    def test_chapter5_entropy_and_block_multi_device_tree(self) -> None:
        """Dynamically adding Chapter 5 devices (§5.4 Entropy, §5.2 Block with >=10 reqs, §5.10 Socket)
        and an unknown Chapter 7 builds Ch. 5 tree nodes, auto-expands large devices, sorts numerically,
        and lands cleanly on the first OASIS section with zero hardcoding and zero Atlas/Audit chrome."""
        sdoc, tdoc = self._base_sentences_and_trace()
        # Intentionally insert §5.10 and §5.4 BEFORE §5.2 to verify numeric OASIS ordering.
        sdoc["sections"].extend(
            [
                {"file": "device-types/vsock/description.tex", "number": "5.10", "label": "§5.10", "tex_label": "vsock-dev", "title": "Socket Device", "line": 1, "section_kind": "descriptive"},
                {"file": "device-types/entropy/description.tex", "number": "5.4", "label": "§5.4", "tex_label": "entropy-dev", "title": "Entropy Device", "line": 1, "section_kind": "descriptive"},
                {"file": "device-types/entropy/description.tex", "number": "5.4.1", "label": "§5.4.1", "tex_label": "entropy-id", "title": "Device ID", "line": 10, "section_kind": "descriptive"},
                {"file": "device-types/entropy/description.tex", "number": "5.4.6", "label": "§5.4.6", "tex_label": "entropy-op", "title": "Device Operation", "line": 40, "section_kind": "driver_normative"},
                {"file": "device-types/block/description.tex", "number": "5.2", "label": "§5.2", "tex_label": "block-dev", "title": "Block Device", "line": 1, "section_kind": "descriptive"},
                {"file": "device-types/block/description.tex", "number": "5.2.1", "label": "§5.2.1", "tex_label": "block-id", "title": "Device ID", "line": 10, "section_kind": "descriptive"},
                {"file": "device-types/block/description.tex", "number": "5.2.6", "label": "§5.2.6", "tex_label": "block-op", "title": "Device Operation", "line": 80, "section_kind": "driver_normative"},
                {"file": "future.tex", "number": "7", "label": "§7", "tex_label": "ch7", "title": "Conformance", "line": 1, "section_kind": "descriptive"},
                {"file": "future.tex", "number": "7.1", "label": "§7.1", "tex_label": "ch7-1", "title": "Conformance Targets", "line": 10, "section_kind": "driver_normative"},
            ]
        )

        def add_sent_and_req(sid: str, fn: str, sec: str, stitle: str, rid: str, dom: str, rtitle: str) -> None:
            sent = {
                "id": sid, "file": fn, "section_label": sec, "section_title": stitle,
                "text": f"{rtitle} MUST hold.", "unit_kind": "prose", "context": "", "required": True,
            }
            sdoc["sentences"].append(sent)
            tdoc["requirements"].append(
                {
                    "id": rid, "domain": dom, "primary_section": sec, "title": rtitle,
                    "actor": "driver", "modality": "must", "disposition": "formalized",
                    "feature_gate": "", "ambiguity_ids": [], "summary": "", "rationale": "",
                    "sentences": [sent],
                    "roles": {"definition": [sample_decl(name=f"LeanVirtio.{rid.replace('.', '_')}", user_name=rid)]},
                }
            )

        # §5.4 Entropy: 2 reqs (<10 reqs & <25 units) -> compact single leaf `sec-5-4`.
        add_sent_and_req("entropy.tex#5.4.6#aaaaaaaa", "device-types/entropy/description.tex", "§5.4.6", "Device Operation", "entropy.op.writable", "entropy", "Entropy buffers are writable")
        add_sent_and_req("entropy.tex#5.4.1#aaaaaaab", "device-types/entropy/description.tex", "§5.4.1", "Device ID", "entropy.id.four", "entropy", "Entropy device ID is 4")
        # §5.10 Socket: 1 req -> leaf `sec-5-10` sorted AFTER `sec-5-4`.
        add_sent_and_req("vsock.tex#5.10#bbbbbbbb", "device-types/vsock/description.tex", "§5.10", "Socket Device", "vsock.id.nineteen", "vsock", "Socket device ID is 19")
        # §5.2 Block: 10 reqs across §5.2.1 & §5.2.6 -> auto-expands into `sec-5-2-1` and `sec-5-2-6`.
        for i in range(10):
            sec_l, sec_t = ("§5.2.1", "Device ID") if i < 3 else ("§5.2.6", "Device Operation")
            add_sent_and_req(
                f"block.tex#{sec_l}#{i:08x}", "device-types/block/description.tex", sec_l, sec_t,
                f"block.rule_{i}", "block", f"Block rule {i}",
            )
        # Future Chapter 7 -> dynamically creates `ch-7` / `sec-7`.
        add_sent_and_req("future.tex#7.1#cccccccc", "future.tex", "§7.1", "Conformance Targets", "conformance.target", "conformance", "Conformance target rule")

        n_s = len(sdoc["sentences"])
        n_r = len(tdoc["requirements"])
        tdoc["counts"]["oasis_total_units"] = n_s
        tdoc["counts"]["oasis_required_total"] = n_s
        tdoc["counts"]["oasis_required_covered"] = n_s
        tdoc["counts"]["oasis_required_normative"] = n_s
        tdoc["counts"]["requirements_total"] = n_r
        tdoc["counts"]["requirements_by_disposition"]["formalized"] = n_r
        tdoc["counts"]["required_sentences_by_disposition"]["formalized"] = n_s

        page = build_site.build_page(sdoc, tdoc)
        bm = re.search(r'<script id="book-index" type="application/json">(.*?)</script>', page, re.S)
        self.assertIsNotNone(bm)
        book = json.loads(bm.group(1).replace("<\\/", "</"))

        # Chapter order: ch-2, ch-4, ch-5, ch-7 (empty ch-3, ch-6, ch-app pruned!); direct default_node landing.
        self.assertEqual(book["chapters"], ["ch-2", "ch-4", "ch-5", "ch-7"])
        self.assertEqual(book["default_node"], book["order"][0])
        self.assertNotIn("globals", book)
        self.assertEqual(book["nodes"]["ch-5"]["title"], "Device Types")
        self.assertEqual(book["nodes"]["ch-5"]["children"], ["sec-5-2", "sec-5-4", "sec-5-10"])

        # §5.4 Entropy stays compact leaf with verbatim OASIS title from sentences.json.
        ent = book["nodes"]["sec-5-4"]
        self.assertEqual(ent["sec"], "§5.4")
        self.assertEqual(ent["title"], "Entropy Device")
        self.assertTrue(ent["is_leaf"])
        self.assertEqual(ent["ancestors"], ["ch-5"])
        self.assertEqual(ent["counts"]["reqs"], 2)
        self.assertNotIn("attention", ent["counts"])

        # §5.2 Block auto-expands because it has >= 10 reqs.
        blk = book["nodes"]["sec-5-2"]
        self.assertEqual(blk["title"], "Block Device")
        self.assertFalse(blk["is_leaf"])
        self.assertEqual(blk["children"], ["sec-5-2-1", "sec-5-2-6"])
        self.assertEqual(book["nodes"]["sec-5-2-1"]["title"], "Device ID")
        self.assertEqual(book["nodes"]["sec-5-2-6"]["title"], "Device Operation")
        self.assertEqual(book["nodes"]["sec-5-2-6"]["ancestors"], ["ch-5", "sec-5-2"])

        # Future Chapter 7 created dynamically with verbatim OASIS title.
        self.assertEqual(book["nodes"]["ch-7"]["title"], "Conformance")
        self.assertEqual(book["nodes"]["ch-7"]["children"], ["sec-7"])

        # Sidebar renders Ch. 5 devices directly in .book-tree with zero Atlas/Audit UI.
        self.assertNotIn('id="view-overview"', page)
        self.assertNotIn('class="stack-atlas"', page)
        self.assertNotIn('class="book-nav-global"', page)
        for dev_id, dev_title in (("sec-5-2", "Block Device"), ("sec-5-4", "Entropy Device"), ("sec-5-10", "Socket Device")):
            self.assertIn(f'data-book-nav="{dev_id}"', page)
            self.assertIn(dev_title, page)

        # Header subtitle dynamically advertises Devices and cards carry exact Ch. 5 node tags.
        self.assertIn("Devices", build_site.render_header_subtitle(sdoc, tdoc))
        self.assertIn('data-book-node="sec-5-4" data-book-nodes="sec-5-4 ch-5"', page)
        self.assertIn('data-book-node="sec-5-2-6" data-book-nodes="sec-5-2-6 sec-5-2 ch-5"', page)

    def test_virtqueue_only_prunes_empty_chapters_and_lands_on_first_section(self) -> None:
        sdoc, tdoc = self._base_sentences_and_trace()
        sdoc["sections"] = [s for s in sdoc["sections"] if s["number"] in ("2.7", "2.8")]
        sdoc["sentences"] = [s for s in sdoc["sentences"] if s["section_label"] in ("§2.7", "§2.8")]
        tdoc["requirements"] = [r for r in tdoc["requirements"] if r["domain"] in ("split", "packed")]
        tdoc["counts"]["oasis_total_units"] = 2
        tdoc["counts"]["oasis_required_total"] = 2
        tdoc["counts"]["oasis_required_covered"] = 2
        tdoc["counts"]["requirements_total"] = 2
        tdoc["counts"]["requirements_by_disposition"]["formalized"] = 2
        tdoc["counts"]["required_sentences_by_disposition"]["formalized"] = 2

        page = build_site.build_page(sdoc, tdoc)
        bm = re.search(r'<script id="book-index" type="application/json">(.*?)</script>', page, re.S)
        book = json.loads(bm.group(1).replace("<\\/", "</"))
        self.assertEqual(book["chapters"], ["ch-2"])
        self.assertEqual(book["nodes"]["ch-2"]["children"], ["sec-2-7", "sec-2-8"])
        self.assertEqual(book["default_node"], "sec-2-7-1-4")
        self.assertRegex(page, r'<details class="book-branch book-section" data-branch-id="sec-2-7" open>')
        self.assertRegex(page, r'data-book-nav="sec-2-7-1-4"[^>]*aria-current="page"')
        for absent in ("sec-2-1-4", "sec-2-5", "sec-2-6", "ch-3", "ch-4", "ch-5", "ch-6", "ch-app"):
            self.assertNotIn(absent, book["nodes"])
        self.assertNotIn('id="view-overview"', page)
        self.assertNotIn('class="stack-atlas"', page)

    def test_shared_sentence_siblings_and_modality_separation(self) -> None:
        shared_sent = {
            "id": "content.tex:drv-device-configuration-space#23e66168",
            "section_label": "§2.5.1",
            "section_title": "Driver Requirements",
            "unit_kind": "prose",
            "required": True,
            "context": "",
            "text": "Drivers MUST NOT assume atomicity: drivers SHOULD read like so:",
        }
        r_must = {
            "id": "config.generation.atomic_snapshot_retry",
            "domain": "config",
            "layer": "transport",
            "primary_section": "§2.5.1",
            "title": "No atomic assumption",
            "actor": "driver",
            "modality": "must_not",
            "disposition": "formalized",
            "sentences": [shared_sent],
            "roles": {},
            "alignment": [],
            "evidence": {},
        }
        r_should = {
            "id": "config.generation.bracket_and_retry",
            "domain": "config",
            "layer": "transport",
            "primary_section": "§2.5.1",
            "title": "Bracket and retry",
            "actor": "driver",
            "modality": "should",
            "disposition": "gap",
            "rationale": "Unassessed retry loop.",
            "sentences": [shared_sent],
            "roles": {},
            "alignment": [],
            "evidence": {},
        }
        ctx = build_site.RenderCtx({"symbol_index": {}, "requirements": [r_must, r_should]})
        card = build_site.render_requirement_card(r_must, ctx)
        self.assertIn('data-modality="must_not"', card)
        self.assertIn('data-disp="formalized"', card)
        self.assertIn("requirement strength, separate from disposition", card)
        self.assertIn("verification status, separate from modality", card)
        self.assertIn('<span class="lbl">Shared sentence</span>', card)
        self.assertIn("config.generation.bracket_and_retry (should)", card)
        self.assertIn('badge disp-gap', card)


if __name__ == "__main__":
    unittest.main()
