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

"""Unit tests for OASIS VIRTIO 1.4 CS01 Transport LaTeX/C extraction and upstream file pinning.

Verifies:
1. 100% exact backwards compatibility of all existing Virtqueue (`split-ring.tex`,
   `packed-ring.tex`, `virtio-queue.h`) sections, units, IDs, SHA-256 digests, and counts.
2. Clean, counter-preserving extraction of `content.tex`, `transport-pci.tex`,
   `transport-mmio.tex`, `notifications-data-le.c`, and `notifications-le.c`.
3. Official OASIS 1.4 CS01 section numbering across Chapters 2, 3 (incl. §3.4 Device Suspend),
   4 (§4.1 PCI incl. all 5 `\\subparagraph` blocks and MSI-X normative clauses; §4.2 MMIO incl.
   `\\mmioreg`/`\\mmiodreg` `longtable`s), and 6 (§6.1–§6.2).
4. Zero raw LaTeX leakage in prose and rendered `tabular`/`tabularx`/`longtable` cells, plus
   full `plain_text(display_html) == sentence["text"]` parity.
5. Complete resolution of every OASIS `§` citation used across `LeanVirtio/Transport/**`.
6. Upstream SHA-256 verification of all pinned files in `oasis_tex.OASIS_PIN["files"]`.
"""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import re
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
TRACEABILITY_DIR = TESTS_DIR.parent
PKG_ROOT = TRACEABILITY_DIR.parent
SPEC_DIR = PKG_ROOT
OASIS_DIR = PKG_ROOT / "third_party" / "virtio-spec"
TRANSPORT_SRC_DIR = SPEC_DIR / "LeanVirtio" / "Spec" / "Transport"
TRANSPORT_UMBRELLA = SPEC_DIR / "LeanVirtio" / "Spec" / "Transport.lean"
VIRTQUEUE_REQ_PATH = TRACEABILITY_DIR / "ledgers" / "virtqueue.toml"

if str(TRACEABILITY_DIR) not in sys.path:
    sys.path.insert(0, str(TRACEABILITY_DIR))

import oasis_tex  # noqa: E402

# Canonical JSON SHA-256 of the OASIS VIRTIO 1.4 CS01 Virtqueue `(sections, sentences)` baseline
# (`split-ring.tex`, `packed-ring.tex`, `virtio-queue.h`: 67 sections, 362 units, 92 required).
BASELINE_VIRTQUEUE_CANON_SHA256 = (
    "bbc7a58563ea144cd934f46bbad24bd94c117c1b3800c9b1372d2b91f40da80c"
)

VIRTQUEUE_FILES = frozenset({"split-ring.tex", "packed-ring.tex", "virtio-queue.h"})
TRANSPORT_FILES = frozenset({"content.tex", "transport-pci.tex", "transport-mmio.tex"})

RAW_LATEX_LEAK_PATTERNS = (
    r"\\(?:mmioreg|mmiodreg|multirow|cline|newline|caption|label|"
    r"endfirsthead|endhead|endfoot|endlastfoot|textwidth|em|bf|url|"
    r"ref|nameref|field|begin|end|lstinputlisting|newcommand|input|"
    r"chapter|section|subsection|subsubsection|paragraph|subparagraph)\b",
    r"\\[A-Za-z]+",
    r"\|X\|",
    r"p\{0\.",
    r"notifications-(?:data-)?le\.c",
)


class TestOasisTexTransport(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.payload = oasis_tex.extract_sentences_payload(OASIS_DIR)
        cls.display = oasis_tex.extract_rich_display_map(OASIS_DIR)
        cls.ordinals = oasis_tex.extract_list_ordinals(OASIS_DIR)
        cls.sections_by_label = {s["label"]: s for s in cls.payload["sections"]}
        cls.sentences_by_id = {s["id"]: s for s in cls.payload["sentences"]}

    def test_virtqueue_exact_backwards_compatibility(self) -> None:
        """All existing Virtqueue sections, units, IDs, required flags, and hashes stay bit-identical."""
        vq_secs = [s for s in self.payload["sections"] if s["file"] in VIRTQUEUE_FILES]
        vq_sents = [s for s in self.payload["sentences"] if s["file"] in VIRTQUEUE_FILES]

        self.assertEqual(len(vq_secs), 67)
        self.assertEqual(len(vq_sents), 362)

        req_norm = sum(
            1
            for s in vq_sents
            if s["required"] and s["section_kind"] in ("driver_normative", "device_normative")
        )
        req_desc = sum(
            1 for s in vq_sents if s["required"] and s["section_kind"] == "descriptive"
        )
        self.assertEqual(req_norm, 71)
        self.assertEqual(req_desc, 21)
        self.assertEqual(req_norm + req_desc, 92)

        vq_tables = [s for s in vq_sents if s["unit_kind"] == "table"]
        vq_codes = [s for s in vq_sents if s["unit_kind"] == "code"]
        self.assertEqual(len(vq_tables), 3)
        self.assertEqual(len(vq_codes), 34)

        canon = json.dumps(
            {"sections": vq_secs, "sentences": vq_sents},
            sort_keys=True,
            ensure_ascii=False,
        ).encode("utf-8")
        self.assertEqual(
            hashlib.sha256(canon).hexdigest(),
            BASELINE_VIRTQUEUE_CANON_SHA256,
            "Virtqueue extraction drifted from locked baseline!",
        )

        # Every sentence_id already bound in virtqueue.toml must remain present.
        vq_doc = tomllib.loads(VIRTQUEUE_REQ_PATH.read_text(encoding="utf-8"))
        vq_ids = {s["id"] for s in vq_sents}
        bound_ids = {
            sid
            for req in vq_doc.get("requirements", [])
            for sid in req.get("sentence_ids", [])
        }
        self.assertGreaterEqual(len(bound_ids), 120)
        self.assertEqual(sorted(bound_ids - vq_ids), [])

        for s in self.payload["sentences"]:
            self.assertNotIn("BSD licensed", s["text"])

    def test_oasis_pin_and_minimal_pinned_dir_determinism(self) -> None:
        """All 14 OASIS files are pinned, verified, and sufficient without unpinned submodule files."""
        expected_files = {
            "split-ring.tex",
            "packed-ring.tex",
            "virtio-queue.h",
            "content.tex",
            "transport-pci.tex",
            "transport-mmio.tex",
            "notifications-data-le.c",
            "notifications-le.c",
            "device-types/console/description.tex",
            "device-types/console/driver-conformance.tex",
            "device-types/console/device-conformance.tex",
            "device-types/entropy/description.tex",
            "device-types/entropy/driver-conformance.tex",
            "device-types/entropy/device-conformance.tex",
        }
        self.assertEqual(set(oasis_tex.OASIS_PIN["files"].keys()), expected_files)
        self.assertEqual(set(self.payload["file_digests"].keys()), expected_files)
        self.assertEqual(oasis_tex.verify_upstream_dir(OASIS_DIR, OASIS_DIR), [])

        # Copying ONLY the 14 pinned files into an isolated directory must yield the exact same output.
        with tempfile.TemporaryDirectory() as tmp:
            min_dir = Path(tmp)
            for fname in expected_files:
                dst = min_dir / fname
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes((OASIS_DIR / fname).read_bytes())
            self.assertEqual(oasis_tex.extract_sentences_payload(min_dir), self.payload)
            self.assertEqual(oasis_tex.extract_rich_display_map(min_dir), self.display)

    def test_skipped_input_section_deltas_match_submodule(self) -> None:
        """INPUT_SECTION_DELTAS must match actual top-level \\section counts in the submodule."""
        sec_re = re.compile(
            r"\\(?:section\*?\{|(?:driver|device)normative\{\\section\}\s*\{)"
        )
        for fname, expected_delta in oasis_tex.INPUT_SECTION_DELTAS.items():
            raw = (OASIS_DIR / fname).read_text(encoding="utf-8")
            clean = oasis_tex.strip_tex_comments(raw)
            actual = len(sec_re.findall(clean))
            self.assertEqual(
                actual,
                expected_delta,
                f"{fname}: expected {expected_delta} top-level \\section(s), found {actual}",
            )

        # Out-of-scope sections and unpinned Chapter 5 (Device Types) must not be emitted from content.tex.
        for excluded_prefix in ("2.10", "2.12", "2.13", "2.14", "4.3", "5"):
            for sec in self.payload["sections"]:
                if sec["file"] != "content.tex":
                    continue
                num = sec["number"]
                self.assertFalse(
                    num == excluded_prefix or num.startswith(excluded_prefix + "."),
                    f"out-of-transport section {sec['label']} ({sec['file']}) should be skipped",
                )

    def test_transport_section_numbering_and_subparagraph_blocks(self) -> None:
        """Exact OASIS 1.4 CS01 section numbering for Ch. 2, 3 (incl. §3.4), 4 (§4.1 PCI, §4.2 MMIO), and 6."""
        expected_sections = {
            # Chapter 2
            "§2": ("content.tex", "descriptive", "Basic Facilities of a Virtio Device"),
            "§2.1": ("content.tex", "descriptive", "Device Status Field"),
            "§2.1.1": ("content.tex", "driver_normative", "Driver Requirements: Device Status Field"),
            "§2.1.2": ("content.tex", "device_normative", "Device Requirements: Device Status Field"),
            "§2.2": ("content.tex", "descriptive", "Feature Bits"),
            "§2.2.1": ("content.tex", "driver_normative", "Driver Requirements: Feature Bits"),
            "§2.2.2": ("content.tex", "device_normative", "Device Requirements: Feature Bits"),
            "§2.3": ("content.tex", "descriptive", "Notifications"),
            "§2.4": ("content.tex", "descriptive", "Device Reset"),
            "§2.4.1": ("content.tex", "device_normative", "Device Requirements: Device Reset"),
            "§2.4.2": ("content.tex", "driver_normative", "Driver Requirements: Device Reset"),
            "§2.5": ("content.tex", "descriptive", "Device Configuration Space"),
            "§2.5.1": ("content.tex", "driver_normative", "Driver Requirements: Device Configuration Space"),
            "§2.5.2": ("content.tex", "device_normative", "Device Requirements: Device Configuration Space"),
            "§2.6": ("content.tex", "descriptive", "Virtqueues"),
            "§2.6.1": ("content.tex", "descriptive", "Virtqueue Reset"),
            "§2.6.1.1.1": ("content.tex", "device_normative", "Device Requirements: Virtqueue Reset"),
            "§2.6.1.1.2": ("content.tex", "driver_normative", "Driver Requirements: Virtqueue Reset"),
            "§2.6.1.2.1": ("content.tex", "device_normative", "Device Requirements: Virtqueue Re-enable"),
            "§2.6.1.2.2": ("content.tex", "driver_normative", "Driver Requirements: Virtqueue Re-enable"),
            "§2.7": ("split-ring.tex", "descriptive", "Split Virtqueues"),
            "§2.8": ("packed-ring.tex", "descriptive", "Packed Virtqueues"),
            "§2.9": ("content.tex", "descriptive", "Driver Notifications"),
            "§2.11": ("content.tex", "descriptive", "Exporting Objects"),
            # Chapter 3
            "§3": ("content.tex", "descriptive", "General Initialization And Device Operation"),
            "§3.1": ("content.tex", "descriptive", "Device Initialization"),
            "§3.1.1": ("content.tex", "driver_normative", "Driver Requirements: Device Initialization"),
            "§3.2": ("content.tex", "descriptive", "Device Operation"),
            "§3.2.1": ("content.tex", "descriptive", "Notification of Device Configuration Changes"),
            "§3.3": ("content.tex", "descriptive", "Device Cleanup"),
            "§3.3.1": ("content.tex", "driver_normative", "Driver Requirements: Device Cleanup"),
            "§3.4": ("content.tex", "descriptive", "Device Suspend"),
            "§3.4.1": ("content.tex", "driver_normative", "Driver Requirements: Device Suspend"),
            "§3.4.2": ("content.tex", "device_normative", "Device Requirements: Device Suspend"),
            # Chapter 4
            "§4": ("content.tex", "descriptive", "Virtio Transport Options"),
            "§4.1": ("transport-pci.tex", "descriptive", "Virtio Over PCI Bus"),
            "§4.1.4.3": ("transport-pci.tex", "descriptive", "Common configuration structure layout"),
            "§4.1.4.3.1": ("transport-pci.tex", "device_normative", "Device Requirements: Common configuration structure layout"),
            "§4.1.4.3.2": ("transport-pci.tex", "driver_normative", "Driver Requirements: Common configuration structure layout"),
            "§4.1.4.11.0.1": ("transport-pci.tex", "descriptive", "Device Requirements: Non-transitional Device With Legacy Driver"),
            "§4.1.5.1.1.1": ("transport-pci.tex", "descriptive", "Legacy Interface: A Note on Device Layout Detection"),
            "§4.1.5.1.2": ("transport-pci.tex", "descriptive", "MSI-X Vector Configuration"),
            "§4.1.5.1.2.1": ("transport-pci.tex", "device_normative", "Device Requirements: MSI-X Vector Configuration"),
            "§4.1.5.1.2.2": ("transport-pci.tex", "driver_normative", "Driver Requirements: MSI-X Vector Configuration"),
            "§4.1.5.1.3.1": ("transport-pci.tex", "descriptive", "Legacy Interface: A Note on Virtqueue Configuration"),
            "§4.1.5.2": ("transport-pci.tex", "descriptive", "Available Buffer Notifications"),
            "§4.1.5.2.1": ("transport-pci.tex", "driver_normative", "Driver Requirements: Available Buffer Notifications"),
            "§4.2": ("transport-mmio.tex", "descriptive", "Virtio Over MMIO"),
            "§4.2.2": ("transport-mmio.tex", "descriptive", "MMIO Device Register Layout"),
            "§4.2.2.1": ("transport-mmio.tex", "device_normative", "Device Requirements: MMIO Device Register Layout"),
            "§4.2.2.2": ("transport-mmio.tex", "driver_normative", "Driver Requirements: MMIO Device Register Layout"),
            "§4.2.3.1.1": ("transport-mmio.tex", "driver_normative", "Driver Requirements: Device Initialization"),
            "§4.2.3.3": ("transport-mmio.tex", "descriptive", "Available Buffer Notifications"),
            "§4.2.3.4.1": ("transport-mmio.tex", "driver_normative", "Driver Requirements: Notifications From The Device"),
            # Chapter 6
            "§6": ("content.tex", "descriptive", "Reserved Feature Bits"),
            "§6.1": ("content.tex", "driver_normative", "Driver Requirements: Reserved Feature Bits"),
            "§6.2": ("content.tex", "device_normative", "Device Requirements: Reserved Feature Bits"),
            "§6.3": ("content.tex", "descriptive", "Legacy Interface: Reserved Feature Bits"),
        }
        for label, (exp_file, exp_kind, exp_title) in expected_sections.items():
            self.assertIn(label, self.sections_by_label, f"missing section {label}")
            sec = self.sections_by_label[label]
            self.assertEqual(sec["file"], exp_file, label)
            self.assertEqual(sec["section_kind"], exp_kind, label)
            self.assertEqual(sec["title"], exp_title, label)

        # Verify all 5 \subparagraph blocks in transport-pci.tex (6-component dotted numbers).
        pci_subparas = [
            s
            for s in self.payload["sections"]
            if s["file"] == "transport-pci.tex" and s["number"].count(".") == 5
        ]
        self.assertEqual(
            [s["label"] for s in pci_subparas],
            [
                "§4.1.4.11.0.1",
                "§4.1.5.1.1.1",
                "§4.1.5.1.2.1",
                "§4.1.5.1.2.2",
                "§4.1.5.1.3.1",
            ],
        )

        # MSI-X normative \subparagraph blocks must extract required driver & device sentences.
        msix_dev_req = [
            s
            for s in self.payload["sentences"]
            if s["section_label"] == "§4.1.5.1.2.1" and s["required"]
        ]
        msix_drv_req = [
            s
            for s in self.payload["sentences"]
            if s["section_label"] == "§4.1.5.1.2.2" and s["required"]
        ]
        self.assertEqual(len(msix_dev_req), 9)
        self.assertEqual(len(msix_drv_req), 6)

        # All section labels must be unique and sorted in OASIS document order.
        labels = [s["label"] for s in self.payload["sections"]]
        self.assertEqual(len(labels), len(set(labels)))
        self.assertEqual(labels[0], "§2")
        self.assertEqual(labels[-1], "Appendix A")
        self.assertLess(labels.index("§2.6"), labels.index("§2.7"))
        self.assertLess(labels.index("§2.8"), labels.index("§2.9"))
        self.assertLess(labels.index("§4"), labels.index("§4.1"))
        self.assertLess(labels.index("§4.1"), labels.index("§4.2"))
        self.assertLess(labels.index("§4.2"), labels.index("§6"))

    def test_tables_mmioreg_and_zero_latex_leakage(self) -> None:
        """tabularx, longtable, \\mmioreg/\\mmiodreg, \\multirow, and \\cline extract cleanly."""
        pci_tables = [
            s
            for s in self.payload["sentences"]
            if s["file"] == "transport-pci.tex" and s["unit_kind"] == "table"
        ]
        mmio_tables = [
            s
            for s in self.payload["sentences"]
            if s["file"] == "transport-mmio.tex" and s["unit_kind"] == "table"
        ]
        self.assertEqual(len(pci_tables), 5)
        self.assertEqual(len(mmio_tables), 2)

        # PCI tabularx (§4.1.4.10) has ISR \newline Status and no |X| column-spec leakage.
        tabularx_units = [t for t in pci_tables if "Device Features bits 0:31" in t["text"]]
        self.assertEqual(len(tabularx_units), 1)
        tx_html = self.display[tabularx_units[0]["id"]]
        self.assertIn("ISR <br> Status", tx_html)
        self.assertNotIn("|X|", tx_html)
        self.assertNotIn("textwidth", tx_html)

        # PCI \multirow + \cline table (§4.1.4.10) renders ellipsis cleanly with no 1-2 leakage.
        mrow_units = [t for t in pci_tables if "Device Specific" in t["text"]]
        self.assertEqual(len(mrow_units), 1)
        mrow_html = self.display[mrow_units[0]["id"]]
        self.assertIn("<td>…</td>", mrow_html)
        self.assertNotIn("1-2", mrow_html)
        self.assertNotIn("multirow", mrow_html)

        # MMIO Device Register Layout longtable (§4.2.2): 26 rows, caption, no duplicated \endhead.
        mmio_main = [t for t in mmio_tables if t["section_label"] == "§4.2.2"][0]
        mmio_html = self.display[mmio_main["id"]]
        self.assertIn("<caption>MMIO Device Register Layout</caption>", mmio_html)
        self.assertEqual(mmio_html.count("<tr>"), 26)
        self.assertNotIn("Offset from the base", mmio_html)
        for token in (
            "<code>MagicValue</code>",
            "<code>DeviceFeatures</code>",
            "<code>QueueDescLow</code>",
            "<code>QueueDescHigh</code>",
            "<code>SHMLenLow</code>",
            "<code>SHMBaseHigh</code>",
            "<code>QueueReset</code>",
            "<code>ConfigGeneration</code>",
            "vq_index: 16;",
            "<dl><dt>Used Buffer Notification</dt>",
            '<em class="xref">Device Configuration Space</em>',
        ):
            self.assertIn(token, mmio_html, f"missing {token!r} in MMIO §4.2.2 table HTML")

        # MMIO Legacy Register Layout longtable (§4.2.4): 20 rows, caption, no duplicated \endhead.
        mmio_legacy = [t for t in mmio_tables if t["section_label"] == "§4.2.4"][0]
        legacy_html = self.display[mmio_legacy["id"]]
        self.assertIn("<caption>MMIO Device Legacy Register Layout</caption>", legacy_html)
        self.assertEqual(legacy_html.count("<tr>"), 20)
        self.assertNotIn("Offset from the base", legacy_html)

        # \newcommand{\mmioreg} / \newcommand{\mmiodreg} must never leak into §4.2.2 prose.
        for s in self.payload["sentences"]:
            if s["section_label"] == "§4.2.2" and s["unit_kind"] == "prose":
                self.assertNotIn("#1", s["text"])
                self.assertNotIn("mmioreg", s["text"])

        # Global zero raw LaTeX leakage check across ALL prose and rendered table HTML.
        for s in self.payload["sentences"]:
            if s["unit_kind"] == "code":
                continue
            for pat in RAW_LATEX_LEAK_PATTERNS:
                self.assertIsNone(
                    re.search(pat, s["text"]),
                    f"raw LaTeX pattern {pat!r} leaked in {s['id']}: {s['text'][:160]!r}",
                )
        for sid, h in self.display.items():
            if self.sentences_by_id[sid]["unit_kind"] != "table":
                continue
            for pat in RAW_LATEX_LEAK_PATTERNS:
                self.assertIsNone(
                    re.search(pat, h),
                    f"raw LaTeX pattern {pat!r} leaked in table HTML {sid}: {h[:160]!r}",
                )

    def test_lstinputlisting_c_code_units_and_fail_closed(self) -> None:
        """Pinned external C files load via \\lstinputlisting as code units; unpinned inputs fail closed."""
        pci_notif = [
            s
            for s in self.payload["sentences"]
            if s["section_label"] == "§4.1.5.2" and s["unit_kind"] == "code"
        ]
        self.assertEqual(len(pci_notif), 1)
        self.assertIn("vq_notif_config_data: 16;", pci_notif[0]["text"])
        self.assertIn("next_wrap : 1;", pci_notif[0]["text"])

        mmio_notif = [
            s
            for s in self.payload["sentences"]
            if s["section_label"] == "§4.2.3.3" and s["unit_kind"] == "code"
        ]
        self.assertEqual(len(mmio_notif), 1)
        self.assertIn("vq_index: 16;", mmio_notif[0]["text"])
        self.assertIn("next_off : 15;", mmio_notif[0]["text"])

        with self.assertRaises(oasis_tex.OasisParseError):
            oasis_tex._walk_tex_units("\\lstinputlisting{not-pinned.c}", oasis_dir=OASIS_DIR)
        with self.assertRaises(oasis_tex.OasisParseError):
            oasis_tex.parse_content_tex("content.tex", "\\chapter{Basic}\n\\input{unknown.tex}\n")

    def test_rich_display_parity_for_all_tables_and_code_units(self) -> None:
        """Every table and code unit across Virtqueue + Transport maintains exact plain_text parity."""
        expected_ids = {
            s["id"] for s in self.payload["sentences"] if s["unit_kind"] in ("table", "code")
        }
        self.assertEqual(set(self.display.keys()), expected_ids)
        self.assertEqual(len(self.display), 62)  # 10 tables + 52 code blocks (incl. §5.3 Console)
        for sid, h in self.display.items():
            rec = self.sentences_by_id[sid]
            self.assertEqual(oasis_tex.plain_text(h), rec["text"], sid)
            if rec["unit_kind"] == "table":
                self.assertTrue(h.startswith('<table class="spec-table">'), sid)
                self.assertTrue(h.endswith("</table>"), sid)
            else:
                self.assertTrue(h.startswith('<pre class="oasis-code-block"><code>'), sid)
                self.assertTrue(h.endswith("</code></pre>"), sid)

    def test_all_55_transport_lean_citations_resolve(self) -> None:
        """Every OASIS § citation across Transport & Lifecycle specs/proofs resolves to an extracted section."""
        lean_files = sorted(set(
            [
                TRANSPORT_UMBRELLA,
                SPEC_DIR / "LeanVirtio" / "Spec" / "Features.lean",
                SPEC_DIR / "LeanVirtio" / "Proofs" / "Lifecycle.lean",
                SPEC_DIR / "LeanVirtio" / "Proofs" / "Transport.lean",
                SPEC_DIR / "LeanVirtio" / "Proofs" / "Witnesses" / "Transport.lean",
            ]
            + sorted((SPEC_DIR / "LeanVirtio" / "Spec" / "Lifecycle").rglob("*.lean"))
            + sorted(TRANSPORT_SRC_DIR.rglob("*.lean"))
            + sorted((SPEC_DIR / "LeanVirtio" / "Proofs" / "Transport").rglob("*.lean"))
        ))
        self.assertGreaterEqual(len(lean_files), 12)
        cited: set[str] = set()
        for lf in lean_files:
            for m in re.finditer(r"§([0-9]+(?:\.[0-9]+)*)", lf.read_text(encoding="utf-8")):
                cited.add("§" + m.group(1))
        self.assertGreaterEqual(len(cited), 55)
        missing = sorted(cited - set(self.sections_by_label.keys()))
        self.assertEqual(missing, [], f"Transport citations missing from extraction: {missing}")

    def test_oasis_pin_files_verify_upstream_catches_c_listing_tampering(self) -> None:
        """oasis_tex.OASIS_PIN['files'] pins all 14 files and catches tampering with C listings."""
        pinned_files = tuple(oasis_tex.OASIS_PIN["files"].keys())
        self.assertEqual(len(pinned_files), 14)
        self.assertEqual(oasis_tex.verify_upstream_dir(OASIS_DIR, OASIS_DIR), [])

        with tempfile.TemporaryDirectory() as tmp:
            tampered_oasis = Path(tmp) / "oasis"
            tampered_oasis.mkdir()
            for fn in pinned_files:
                dst = tampered_oasis / fn
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes((OASIS_DIR / fn).read_bytes())
            (tampered_oasis / "notifications-le.c").write_bytes(b"tampered\n")
            errs = oasis_tex.verify_upstream_dir(OASIS_DIR, tampered_oasis)
            self.assertTrue(any("notifications-le.c" in e for e in errs), errs)

    def test_inline_macros_and_tabular_helpers(self) -> None:
        """Direct unit tests for \\url, \\em, \\bf, \\newline, \\multirow, \\cline, and \\ref space."""
        self.assertEqual(
            oasis_tex.render_inline(r"See \url{http://www.pcisig.com} and {\em large enough}."),
            "See <code>http://www.pcisig.com</code> and <em>large enough</em>.",
        )
        self.assertEqual(
            oasis_tex.render_inline(r"devices \em{do not} offer {\bf bold} text"),
            "devices <em>do not</em> offer <strong>bold</strong> text",
        )
        self.assertEqual(
            oasis_tex.render_inline(r"ISR \newline Status"),
            "ISR <br> Status",
        )
        self.assertEqual(
            oasis_tex.render_inline(r"See \ref {sec:A / B}."),
            'See <em class="xref">B</em>.',
        )
        self.assertEqual(
            oasis_tex.render_inline(r"\multirow{3}{*}{\ldots}"),
            "…",
        )
        self.assertEqual(oasis_tex.render_inline(r"\cline{1-2}"), "")
        self.assertEqual(
            oasis_tex.remove_macro_defs(
                r"\newcommand{\mmioreg}[5]{{\field{#1}} & #2 \\}Keep me."
            ),
            "Keep me.",
        )


if __name__ == "__main__":
    unittest.main()
