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

"""Tests for the layout-preserving OASIS display map (`extract_rich_display_map`).

The display map enriches `table` / `code` units with layout-preserving HTML for the viewer
while leaving the generated `trace/build/sentences.json` inventory byte-identical. The key invariant
(enforced fail-closed downstream) is text parity: `plain_text(display_html) == sentence.text`.
"""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TESTS_DIR.parent
TRACE_DIR = LEAN_VIRTIO_DIR / "trace"
TOOLS_DIR = TRACE_DIR / "tools"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import oasis_tex  # noqa: E402

OASIS_DIR = LEAN_VIRTIO_DIR / "third_party" / "virtio-spec"
SENTENCES_PATH = TRACE_DIR / "build" / "sentences.json"


class TestRichDisplayMap(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        oasis_tex.ensure_sentences_file(OASIS_DIR, SENTENCES_PATH)
        cls.disk = json.loads(SENTENCES_PATH.read_text(encoding="utf-8"))
        cls.by_id = {s["id"]: s for s in cls.disk["sentences"]}
        cls.display = oasis_tex.extract_rich_display_map(OASIS_DIR)

    def test_sentences_payload_unchanged(self) -> None:
        """The extracted sentences inventory must match deterministic extraction from pinned OASIS sources."""
        fresh = oasis_tex.extract_sentences_payload(OASIS_DIR)
        rendered = json.dumps(fresh, indent=2, ensure_ascii=False) + "\n"
        self.assertEqual(SENTENCES_PATH.read_text(encoding="utf-8"), rendered)

    def test_map_covers_exactly_table_and_code_ids(self) -> None:
        expected = {s["id"] for s in self.disk["sentences"] if s["unit_kind"] in ("table", "code")}
        self.assertEqual(set(self.display), expected)
        kinds = [self.by_id[i]["unit_kind"] for i in self.display]
        self.assertGreaterEqual(kinds.count("table"), 3)
        self.assertGreaterEqual(kinds.count("code"), 34)
        # Preserve exact Virtqueue baseline counts across split-ring.tex, packed-ring.tex, virtio-queue.h
        vq_files = {"split-ring.tex", "packed-ring.tex", "virtio-queue.h"}
        vq_kinds = [
            self.by_id[i]["unit_kind"]
            for i in self.display
            if self.by_id[i].get("file") in vq_files
        ]
        self.assertEqual(vq_kinds.count("table"), 3)
        self.assertEqual(vq_kinds.count("code"), 34)

    def test_no_prose_ids(self) -> None:
        for sid in self.display:
            self.assertNotEqual(self.by_id[sid]["unit_kind"], "prose", sid)

    def test_plain_text_parity_for_every_entry(self) -> None:
        mismatches = []
        for sid, html in self.display.items():
            if oasis_tex.plain_text(html) != self.by_id[sid]["text"]:
                mismatches.append(sid)
        self.assertEqual(mismatches, [], f"parity broken for {len(mismatches)} unit(s)")

    def test_display_html_shapes(self) -> None:
        for sid, html in self.display.items():
            kind = self.by_id[sid]["unit_kind"]
            if kind == "table":
                self.assertTrue(html.startswith('<table class="spec-table">'), sid)
                self.assertTrue(html.endswith("</table>"), sid)
            else:
                self.assertTrue(html.startswith('<pre class="oasis-code-block"><code>'), sid)
                self.assertTrue(html.endswith("</code></pre>"), sid)
                inner = html[len('<pre class="oasis-code-block"><code>') : -len("</code></pre>")]
                # Raw markup must be escaped inside <pre>; only entities may contain '&'.
                self.assertNotIn("<", inner, sid)
                self.assertNotIn(">", inner, sid)
                self.assertFalse(inner.startswith("\n") or inner.endswith("\n"), sid)

    def test_code_blocks_preserve_layout(self) -> None:
        multi_line = [
            h for sid, h in self.display.items()
            if self.by_id[sid]["unit_kind"] == "code" and "\n" in h
        ]
        self.assertGreater(len(multi_line), 0, "expected multi-line code units in the spec")
        indented = [h for h in multi_line if "\n " in h or "\n\t" in h]
        self.assertGreater(len(indented), 0, "expected indented lines to survive")

    def test_render_code_block_unit(self) -> None:
        raw = "\n\n    struct s {\n        int a; /* 1 < 2 && 3 > 2 */\n    }\n\n"
        html = oasis_tex.render_code_block(raw)
        self.assertEqual(
            html,
            '<pre class="oasis-code-block"><code>struct s {\n'
            "    int a; /* 1 &lt; 2 &amp;&amp; 3 &gt; 2 */\n"
            "}</code></pre>",
        )
        self.assertEqual(oasis_tex.plain_text(html), oasis_tex.norm_ws(raw))


if __name__ == "__main__":
    unittest.main()
