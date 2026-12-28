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

"""Pure zero-heuristic HTML renderer for the LeanVirtio Specification Viewer.

Inputs:
  - `build/trace.json`     (produced & validated by `traceability/check_trace.py`)
  - `build/sentences.json` (generated from `third_party/virtio-spec/` by `traceability/oasis_tex.py`)
  - `tools/viewer/template.html` (self-contained HTML/CSS/JS skeleton)

Output:
  - `dist/index.html` (single self-contained HTML file; zero external network assets)

All traceability validation (R1-R12) happens upstream in `check_trace.py`. If
`build/sentences.json`, `build/export.json`, or `build/trace.json` has not been
generated yet, `build_site.py` runs `oasis_tex.ensure_sentences_file()`, `lake exe trace_export`,
and `check_trace.verify_all()` first.

Every link, marker and hover rendered here comes from an explicit field of
`trace.json` (`alignment`, `refs`, `pp_type_tokens`, `symbol_index`, ...). The renderer
never matches identifiers by substring or regular expression to create links. All
schema-2 fields are optional: a schema-1 `trace.json` renders without markers, hovers
or signature tables.
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter
import html
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

VIEWER_DIR = Path(__file__).resolve().parent
PKG_DIR = VIEWER_DIR.parents[1]
BUILD_DIR = PKG_DIR / "build"
TRACEABILITY_DIR = PKG_DIR / "traceability"
TOOLS_LINT_DIR = PKG_DIR / "tools" / "lint"

for _p in (TRACEABILITY_DIR, TOOLS_LINT_DIR):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import check_trace  # noqa: E402
import oasis_tex  # noqa: E402

TEMPLATE_PATH = VIEWER_DIR / "template.html"
DEFAULT_OUTPUT_DIR = PKG_DIR / "dist"

RFC2119_RE = re.compile(r"\b(MUST NOT|MUST|SHALL NOT|SHALL|SHOULD NOT|SHOULD|MAY|OPTIONAL|REQUIRED|RECOMMENDED)\b")
INLINE_CODE_RE = re.compile(r"`([^`]+)`")
LEAN_TOKEN_RE = re.compile(
    r"(/-[\s\S]*?-/|--[^\n]*)"
    r"|(\"(?:\\.|[^\"\\])*\")"
    r"|\b(def|abbrev|theorem|lemma|structure|inductive|where|match|with|if|then|else|let|in|fun|by|forall|exists|namespace|end|open|import|export|deriving|module|public|private|section|do|return|have|show|instance|class|extends|opaque|axiom|noncomputable|protected|true|false|some|none)\b"
    r"|\b(Prop|Type|Sort|Nat|Bool|Char|UInt8|UInt16|UInt32|UInt64|USize|ISize|Int|Int8|Int16|Int32|Int64|List|Option|Except|Unit|String|BitVec|Fin|Array|ByteArray|Prod)\b"
)
_PURE_INT_RE = re.compile(r"^\d+$")

KIND_LABEL = {
    "thm": "theorem",
    "defn": "def",
    "induct": "inductive",
    "opaque": "opaque",
    "ctor": "constructor",
    "recursor": "recursor",
    "axiom": "axiom",
}
FORMAL_DISPOSITIONS = {"formalized", "implied", "interpretation"}

# Declarations whose presence (by exact name) on a card triggers the default ChainPolicy matrix.
CHAIN_POLICY_DECLS = {"LeanVirtio.ChainPolicy", "LeanVirtio.ChainPolicy.oasis"}

LAYER_ORDER = ("virtqueue", "transport", "device", "other")
LAYER_META: dict[str, str] = {
    "virtqueue": "Virtqueue Layer",
    "transport": "Transport Layer",
    "device": "Device Layer",
    "other": "Other",
}

DOMAIN_ORDER = ("split", "packed", "lifecycle", "config", "bridge", "pci", "mmio", "console", "entropy")
# domain -> (layer, requirement heading, walkthrough heading, short subtitle label)
DOMAIN_META: dict[str, tuple[str, str, str, str]] = {
    "split": ("virtqueue", "Split Virtqueues (§2.7)", "Split Walkthroughs (§2.7)", "Split"),
    "packed": ("virtqueue", "Packed Virtqueues (§2.8)", "Packed Walkthroughs (§2.8)", "Packed"),
    "lifecycle": (
        "transport",
        "Device Lifecycle & Features (§2.1–§2.4, §2.9, §3.1–§3.4, §6)",
        "Device Lifecycle & Features (§2.1–§2.4, §2.9, §3.1–§3.4, §6)",
        "Lifecycle",
    ),
    "config": (
        "transport",
        "Device Configuration Space (§2.5)",
        "Device Configuration Space (§2.5)",
        "Config",
    ),
    "bridge": (
        "transport",
        "Transport-to-Virtqueue Bridge (§2.6)",
        "Transport-to-Virtqueue Bridge (§2.6)",
        "Bridge",
    ),
    "pci": (
        "transport",
        "Virtio Over PCI Bus (§4.1)",
        "Virtio Over PCI Bus (§4.1)",
        "PCI",
    ),
    "mmio": (
        "transport",
        "Virtio Over MMIO (§4.2)",
        "Virtio Over MMIO (§4.2)",
        "MMIO",
    ),
    "console": (
        "device",
        "Console Device (§5.3)",
        "Console Walkthroughs (§5.3)",
        "Console",
    ),
    "entropy": (
        "device",
        "Entropy Device (§5.4)",
        "Entropy Walkthroughs (§5.4)",
        "Entropy",
    ),
}

ROLE_FOLDS = (
    ("obligation", "Normative obligations"),
    ("decision", "Executable checks (decision)"),
    ("refinement", "Refinement & equivalence theorems"),
    ("witness", "Examples & witnesses"),
    ("ambiguity", "Spec ambiguities & counterexamples"),
)

FLOW_ROLE_FOLDS = (
    ("refinement", "Round-trip & soundness theorems"),
    ("witness", "Closed-loop execution traces"),
    ("ambiguity", "OASIS specification defect counterexamples"),
)

PERSPECTIVE_META: dict[str, tuple[str, str]] = {
    "driver-step": ("driver step", "Executable driver-side transition (producer, register write, or lifecycle action)"),
    "device-step": ("device step", "Executable device-side transition (consumer, register access, completion, or IRQ)"),
    "coupled-step": ("coupled step", "Coupled driver–device transition (shared ring or transport–virtqueue bridge)"),
    "predicate": ("invariant", "Declarative or decidable protocol, lifecycle, or transport invariant"),
    "data-layout": ("data layout", "Shared-memory descriptor, ring, capability, or register layout field"),
}

# Kernel-derived theorem shapes for obligations and model refinements.
SHAPE_KIND_META: dict[str, tuple[str, str, str]] = {
    "iff": ("iff", "⇔ equivalence", "decision procedure ⇔ declarative Prop (kernel Iff equivalence)"),
    "implication": ("sk-implication", "→ implication", "one-directional kernel implication theorem"),
    "equality": ("sk-equality", "= equality", "kernel equality theorem (Eq conclusion)"),
    "existential": ("sk-existential", "∃ existence", "kernel existential theorem (Exists conclusion)"),
    "negation": ("sk-negation", "¬ negation", "kernel negation theorem (Not / False conclusion)"),
    "conjunction": ("sk-conjunction", "∧ conjunction", "kernel conjunction theorem (And conclusion)"),
    "atomic": ("sk-atomic", "assertion", "kernel atomic proposition theorem"),
}

# Precedence of overlapping regions inside `render_lean_source` (higher wins).
_PRIO_KW = 1
_PRIO_SYM = 2
_PRIO_LIT = 4  # comments / strings
_INNER_TAG = {
    "cm": ('<span class="lk-cm">', "</span>"),
    "st": ('<span class="lk-st">', "</span>"),
    "kw": ('<span class="lk-kw">', "</span>"),
    "ty": ('<span class="lk-ty">', "</span>"),
}


class BuildError(Exception):
    pass


def esc(text: str) -> str:
    return html.escape(text, quote=True)


def _format_literal(val: Any) -> str:
    """Display pure kernel-reduced integer literals >= 16 as `decimal (0xhex)` (P1)."""
    s = str(val)
    stripped = s.strip()
    if _PURE_INT_RE.match(stripped):
        n = int(stripped)
        if n >= 16:
            return f"{stripped} (0x{n:x})"
    return s


def render_prose(text: str) -> str:
    """Escape ledger/docstring prose and render Markdown-style `inline code` spans."""
    return INLINE_CODE_RE.sub(lambda m: f"<code>{m.group(1)}</code>", esc(text))


DOC_BOLD_RE = re.compile(r"\*\*(?=\S)(.+?)(?<=\S)\*\*")
DOC_ITALIC_RE = re.compile(r"(?<![\w*])\*(?=[^\s*])([^*]+?)(?<=[^\s*])\*(?![\w*])")


def _render_doc_inline(text: str) -> str:
    """`render_prose` plus Markdown `**bold**` and `*italic*`, as Lean docstrings use them.
    Code spans are rendered first and shielded, so an asterisk inside code stays literal and
    emphasis may contain code."""
    code: list[str] = []

    def stash(m: re.Match[str]) -> str:
        code.append(f"<code>{m.group(1)}</code>")
        return f"\x00{len(code) - 1}\x00"

    out = INLINE_CODE_RE.sub(stash, esc(text))
    out = DOC_BOLD_RE.sub(r"<strong>\1</strong>", out)
    out = DOC_ITALIC_RE.sub(r"<em>\1</em>", out)
    return re.sub(r"\x00(\d+)\x00", lambda m: code[int(m.group(1))], out)


def render_docstring(doc: str) -> str:
    """Render a hard-wrapped Lean docstring: reflow wrapped lines into paragraphs and
    `- item` / `1. item` lists (indented lines continue the current item), with inline code,
    `**bold**` and `*italic*`."""
    blocks: list[tuple[str, list[str]]] = []  # ("p" | "ul" | "ol", lines/items)
    for line in doc.splitlines():
        s = line.strip()
        m = re.match(r"(?:([-*])|\d+\.)\s+(.*)", s)
        if not s:
            blocks.append(("", []))
        elif m:
            tag = "ul" if m.group(1) else "ol"
            if not blocks or blocks[-1][0] != tag:
                blocks.append((tag, []))
            blocks[-1][1].append(m.group(2))
        elif blocks and blocks[-1][0] in ("ul", "ol") and line[:1].isspace():
            blocks[-1][1][-1] += " " + s
        else:
            if not blocks or blocks[-1][0] != "p":
                blocks.append(("p", []))
            blocks[-1][1].append(s)
    out: list[str] = []
    for tag, parts in blocks:
        if tag == "p":
            out.append(f"<p>{_render_doc_inline(' '.join(parts))}</p>")
        elif tag:
            out.append(f"<{tag}>" + "".join(f"<li>{_render_doc_inline(x)}</li>" for x in parts) + f"</{tag}>")
    return "".join(out)


def first_paragraph(doc: str) -> str:
    """First paragraph of a docstring, reflowed onto one line (plain text)."""
    para: list[str] = []
    for line in (doc or "").strip().splitlines():
        s = line.strip()
        if not s:
            if para:
                break
            continue
        para.append(s)
    return " ".join(para)


def highlight_oasis_text(text: str) -> str:
    parts: list[str] = []
    last = 0
    for m in RFC2119_RE.finditer(text):
        parts.append(esc(text[last : m.start()]))
        parts.append(f'<span class="rfc-kw">{esc(m.group(0))}</span>')
        last = m.end()
    parts.append(esc(text[last:]))
    return "".join(parts)


def marker_glyph(n: int) -> str:
    """Circled-digit glyph for alignment marker `n` (1-based)."""
    if 1 <= n <= 20:
        return chr(0x2460 + n - 1)
    return f"({n})"


HTML_TAG_SPLIT_RE = re.compile(r"(<[^>]+>)")


BLOCK_TAG_RE = re.compile(r"^<\s*/?\s*(?:table|caption|thead|tbody|tr|td|th|pre|div|p|li|ul|ol|br|h[1-6])\b", re.I)


def _mark_open_tag(mks: list[int]) -> str:
    m0 = mks[0]
    if len(mks) == 1:
        return f'<mark class="align" data-align-id="{m0}" title="alignment {marker_glyph(m0)}">'
    ids_s = " ".join(str(x) for x in mks)
    glyphs = " ".join(marker_glyph(x) for x in mks)
    return f'<mark class="align" data-align-id="{m0}" data-align-ids="{ids_s}" title="alignment {glyphs}">'


def _merge_span_ranges(ranges: list[tuple[int, int, int]]) -> list[tuple[int, int, list[int]]]:
    accepted: list[tuple[int, int, list[int]]] = []
    for s, e, marker in sorted(ranges):
        if accepted and s < accepted[-1][1]:
            s0, e0, mks = accepted[-1]
            if marker not in mks:
                mks.append(marker)
            accepted[-1] = (s0, max(e0, e), mks)
        else:
            accepted.append((s, e, [marker]))
    return accepted


_NEWLINE_GAP_RE = re.compile(r"[^\S\n]*\n\s*")


def _collapse_ws(full: str) -> tuple[str, list[int]]:
    """Collapse every whitespace run of `full` into one space, the normalisation
    `oasis_tex.plain_text` applies inside a block when it derives the pinned sentence text, and
    return the collapsed string together with the offset in `full` of each collapsed character."""
    chars: list[str] = []
    offsets: list[int] = []
    for i, ch in enumerate(full):
        if ch.isspace():
            if chars and chars[-1] == " ":
                continue
            ch = " "
        chars.append(ch)
        offsets.append(i)
    return "".join(chars), offsets


def _apply_spans_to_rich_html(display_html: str, span_marks: list[tuple[str, int]]) -> tuple[str, set[int]]:
    """Wrap `oasis_span` matches inside text nodes of `display_html` (including spans split
    across inline tags like `<span class="math">`) without crossing block tags or altering
    plain-text parity. Returns `(html, placed_markers)`.

    Spans are quoted from the pinned sentence text, whose whitespace is collapsed, while
    `display_html` keeps the line breaks and indentation of tables and C listings. The match
    therefore runs on the whitespace-collapsed text of each block and is mapped back to the
    layout-preserving text; a span that continues over a line break is marked line by line so
    that indentation is never highlighted."""
    pending = [(span, marker) for span, marker in span_marks if span]
    placed: set[int] = set()
    if not pending:
        return display_html, placed
    parts = HTML_TAG_SPLIT_RE.split(display_html)
    # Partition parts into runs between block-level HTML tags so matches stay inside one cell/block.
    used: set[int] = set()
    out = list(parts)
    run: list[tuple[int, str]] = []  # [(part_idx, unescaped_text)]

    def flush_run() -> None:
        if not run:
            return
        full = "".join(t for _, t in run)
        collapsed, offsets = _collapse_ws(full)
        ranges: list[tuple[int, int, int]] = []
        for idx, (span, marker) in enumerate(pending):
            if idx in used:
                continue
            pos = collapsed.find(span)
            if pos == -1:
                continue
            start, end = offsets[pos], offsets[pos + len(span) - 1] + 1
            seg_start = start
            for gap in _NEWLINE_GAP_RE.finditer(full, start, end):
                if gap.start() > seg_start:
                    ranges.append((seg_start, gap.start(), marker))
                seg_start = gap.end()
            if end > seg_start:
                ranges.append((seg_start, end, marker))
            used.add(idx)
            placed.add(marker)
        accepted = _merge_span_ranges(ranges)
        if accepted:
            off = 0
            for part_idx, raw in run:
                p_end = off + len(raw)
                local = [(max(s, off) - off, min(e, p_end) - off, mks) for s, e, mks in accepted if s < p_end and e > off]
                if local:
                    seg: list[str] = []
                    c = 0
                    for ls, le, mks in local:
                        seg.append(html.escape(raw[c:ls], quote=False))
                        seg.append(f"{_mark_open_tag(mks)}{html.escape(raw[ls:le], quote=False)}</mark>")
                        c = le
                    seg.append(html.escape(raw[c:], quote=False))
                    out[part_idx] = "".join(seg)
                off = p_end
        run.clear()

    for idx, part in enumerate(parts):
        if not part:
            continue
        if part.startswith("<"):
            if BLOCK_TAG_RE.match(part):
                flush_run()
        else:
            run.append((idx, html.unescape(part)))
    flush_run()
    return "".join(out), placed


def render_oasis_unit_text(
    unit: dict[str, Any],
    display_html: str | None = None,
    span_marks: list[tuple[str, int]] | None = None,
) -> str:
    """Render one OASIS unit.

    `display_html` (from `trace.json.sentences_display`, R9-verified to be textually
    identical to `unit["text"]`) wins for table/code units; `span_marks` are applied
    exclusively inside text nodes so plain-text parity is preserved.

    A span that cannot be placed raises `BuildError`: an alignment whose OASIS phrase is left
    unmarked would show the reader a marker with nothing to compare it to.
    """
    wanted = [(span, marker) for span, marker in (span_marks or []) if span]
    placed: set[int] = set()
    if display_html:
        rich, placed = _apply_spans_to_rich_html(display_html, wanted)
        rendered = f'<div class="oasis-rich">{rich}</div>'
    else:
        text = unit["text"]
        if unit.get("unit_kind") == "code":
            rendered = f'<code class="oasis-code">{esc(text)}</code>'
        elif not wanted:
            rendered = highlight_oasis_text(text)
        else:
            ranges: list[tuple[int, int, int]] = []
            for span, marker in wanted:
                i = text.find(span)
                if i == -1:
                    continue
                ranges.append((i, i + len(span), marker))
                placed.add(marker)
            out: list[str] = []
            cursor = 0
            for start, end, mks in _merge_span_ranges(ranges):
                out.append(highlight_oasis_text(text[cursor:start]))
                out.append(f"{_mark_open_tag(mks)}{highlight_oasis_text(text[start:end])}</mark>")
                cursor = end
            out.append(highlight_oasis_text(text[cursor:]))
            rendered = "".join(out)
    missing = [(span, marker) for span, marker in wanted if marker not in placed]
    if missing:
        raise BuildError(
            f"OASIS unit `{unit.get('id', '?')}`: cannot place alignment span(s) "
            + ", ".join(f"{marker_glyph(m)} {sp!r}" for sp, m in missing)
            + " in the displayed text (a span must lie inside one table cell / code block and must not cross inline markup)"
        )
    return rendered


def highlight_lean_code(src: str) -> str:
    """Keyword/type/comment/string colouring only (no links). Equivalent to
    `render_lean_source(src, 1, [])` without the line gutter."""
    out: list[str] = []
    last = 0
    for m in LEAN_TOKEN_RE.finditer(src):
        out.append(esc(src[last : m.start()]))
        cm, st, kw, ty = m.groups()
        tok = esc(m.group(0))
        if cm is not None:
            out.append(f'<span class="lk-cm">{tok}</span>')
        elif st is not None:
            out.append(f'<span class="lk-st">{tok}</span>')
        elif kw is not None:
            out.append(f'<span class="lk-kw">{tok}</span>')
        elif ty is not None:
            out.append(f'<span class="lk-ty">{tok}</span>')
        last = m.end()
    out.append(esc(src[last:]))
    return "".join(out)


# ---------------------------------------------------------------------------
# Single-pass Lean source renderer
# ---------------------------------------------------------------------------


def render_lean_source(
    src: str,
    base_line: int,
    spans: list[dict[str, Any]],
    col_shift: int = 0,
    *,
    interactive_gutter: bool = False,
) -> str:
    """Render a raw Lean snippet in one pass with keyword colouring, symbol links and
    alignment marks, plus a line-number gutter.

    `base_line` is the file line number of the first line of `src`. Every span is given
    in FILE coordinates: `{"line", "col", "end_line", "end_col", "kind": "sym"|"align",
    "data": {...}}` with 1-based lines and 0-based code-point columns. `col`/`end_col`
    may be `None` for whole-line spans. Spans outside the snippet are clipped.
    `col_shift` is the number of leading characters removed from every line of `src`
    (dedented excerpts); file columns are shifted by it. An `align` span whose `data`
    carries a `label` adds it to the `data-note` attribute of the span's first line (shown by
    CSS after the code, so the text content stays exactly the source). When
    `interactive_gutter` is True, marked gutter cells render as empty focusable `<button>`
    elements (styled via CSS `::before`) so `strip_tags(output) == src` stays exact.

    Structure of the output (text content is exactly `html.escape(src)`; gutter numbers
    and marker badges live in `data-*` attributes rendered via CSS):

        <span class="code-line" data-ln="139" data-align-ids="1">
          <span class="ln-gutter" data-marks="①"></span> ...segments... </span>\\n

    Segments: `<mark class="align" data-align-id="N">` (outer; plus `data-align-ids` when
    multiple alignments overlap and `align-block` for whole-declaration / >6-line blocks)
    may wrap `<span class="lk-sym" data-sym="FQ">` / `lk-kw` / `lk-ty` / `lk-cm` / `lk-st`
    (inner). Overlaps resolve as comment/string > sym > keyword inside a mark.
    """
    n = len(src)
    line_starts = [0] + [i + 1 for i, ch in enumerate(src) if ch == "\n"]
    line_ends = [ls - 1 for ls in line_starts[1:]] + [n]  # offset of "\n" (or n) per line
    n_lines = len(line_starts)

    def to_offset(line: Any, col: Any, *, end: bool) -> int:
        if not isinstance(line, int):
            return n if end else 0
        li = line - base_line
        if li < 0:
            return 0
        if li >= n_lines:
            return n
        if col is None or not isinstance(col, int):
            return line_ends[li] if end else line_starts[li]
        return max(line_starts[li], min(line_starts[li] + max(0, col - col_shift), line_ends[li]))

    # Regions: (start, end, prio, kind, payload)
    inner: list[tuple[int, int, int, str, str]] = []
    aligns: list[tuple[int, int, int, bool]] = []  # (start, end, marker, is_block)
    labels: list[tuple[int, int, str]] = []  # (start offset, marker, label)
    for m in LEAN_TOKEN_RE.finditer(src):
        cm, st, kw, ty = m.groups()
        kind = "cm" if cm is not None else "st" if st is not None else "kw" if kw is not None else "ty"
        prio = _PRIO_LIT if kind in ("cm", "st") else _PRIO_KW
        inner.append((m.start(), m.end(), prio, kind, ""))
    for sp in spans:
        kind = sp.get("kind")
        data = sp.get("data") or {}
        s = to_offset(sp.get("line"), sp.get("col"), end=False)
        e_line = sp.get("end_line", sp.get("line"))
        e = to_offset(e_line, sp.get("end_col"), end=True)
        if e <= s:
            continue
        if kind == "sym" and data.get("sym"):
            inner.append((s, e, _PRIO_SYM, "sym", str(data["sym"])))
        elif kind == "align" and data.get("marker") is not None:
            is_block = bool(data.get("block"))
            aligns.append((s, e, int(data["marker"]), is_block))
            if data.get("label"):
                labels.append((s, int(data["marker"]), str(data["label"])))
    inner.sort(key=lambda r: (r[0], -r[2]))
    aligns.sort()

    # Elementary boundaries: all region edges plus every line boundary.
    bounds: set[int] = {0, n}
    for s, e, *_ in inner:
        bounds.update((s, e))
    for s, e, _m, _blk in aligns:
        bounds.update((s, e))
    for ls in line_starts[1:]:
        bounds.update((ls - 1, ls))
    cuts = sorted(bounds)

    def line_of(off: int) -> int:
        return max(0, min(n_lines - 1, bisect.bisect_right(line_starts, off) - 1))

    # Per-line marker sets (for gutter badges / JS highlighting).
    marks_by_line: dict[int, set[int]] = {}
    nonblock_lines: set[int] = set()
    for s, e, marker, is_block in aligns:
        for li in range(line_of(s), line_of(e - 1) + 1):
            marks_by_line.setdefault(li, set()).add(marker)
            if not is_block:
                nonblock_lines.add(li)

    notes_by_line: dict[int, list[str]] = {}
    for s, _marker, label in sorted(labels, key=lambda x: (line_of(x[0]), x[1])):
        notes_by_line.setdefault(line_of(s), []).append(label)

    # Sweep-line state: regions whose start <= current interval start, not yet ended.
    inner_ptr = 0
    inner_active: list[tuple[int, int, int, str, str]] = []
    align_ptr = 0
    align_active: list[tuple[int, int, int, bool]] = []

    def winner_inner(a: int, b: int) -> tuple[int, str, str] | None:
        nonlocal inner_ptr, inner_active
        while inner_ptr < len(inner) and inner[inner_ptr][0] <= a:
            inner_active.append(inner[inner_ptr])
            inner_ptr += 1
        inner_active = [r for r in inner_active if r[1] > a]
        best: tuple[int, str, str] | None = None
        for _s, e, prio, kind, payload in inner_active:
            if e >= b and (best is None or prio > best[0]):
                best = (prio, kind, payload)
        return best

    def winner_align(a: int, b: int) -> tuple[tuple[int, ...], bool]:
        nonlocal align_ptr, align_active
        while align_ptr < len(aligns) and aligns[align_ptr][0] <= a:
            align_active.append(aligns[align_ptr])
            align_ptr += 1
        align_active = [r for r in align_active if r[1] > a]
        mks: set[int] = set()
        all_block = True
        for _s, e, marker, is_block in align_active:
            if e >= b:
                mks.add(marker)
                if not is_block:
                    all_block = False
        if not mks:
            return (), False
        return tuple(sorted(mks)), all_block

    out: list[str] = []
    li = 0
    open_mark: tuple[tuple[int, ...], bool] = ((), False)
    open_inner: tuple[str, str] | None = None  # (kind, payload)

    def close_inner() -> None:
        nonlocal open_inner
        if open_inner is not None:
            out.append("</span>")
            open_inner = None

    def close_mark() -> None:
        nonlocal open_mark
        close_inner()
        if open_mark[0]:
            out.append("</mark>")
            open_mark = ((), False)

    def open_line(i: int) -> None:
        marks = sorted(marks_by_line.get(i, ()))
        if marks:
            glyphs = "".join(marker_glyph(x) for x in marks)
            ids = " ".join(str(x) for x in marks)
            note = notes_by_line.get(i)
            note_attr = f' data-note="{esc(" · ".join(note))}"' if note else ""
            blk_cls = " align-block" if i not in nonblock_lines else ""
            if interactive_gutter:
                gutter = (
                    f'<button type="button" class="ln-gutter" data-marks="{esc(glyphs)}" '
                    f'aria-label="Jump to aligned OASIS unit {esc(glyphs)}"></button>'
                )
            else:
                gutter = f'<span class="ln-gutter" data-marks="{esc(glyphs)}"></span>'
            out.append(
                f'<span class="code-line{blk_cls}" data-ln="{base_line + i}" data-align-ids="{ids}"{note_attr}>'
                f"{gutter}"
            )
        else:
            out.append(f'<span class="code-line" data-ln="{base_line + i}"><span class="ln-gutter"></span>')

    at_line_start = True
    for a, b in zip(cuts, cuts[1:]):
        if a >= n:
            break
        if at_line_start:
            open_line(li)
            at_line_start = False
        if src[a:b] == "\n" and b - a == 1:
            close_mark()
            out.append("</span>\n")
            li += 1
            at_line_start = True
            continue
        seg = esc(src[a:b])
        mk_key = winner_align(a, b)
        inn = winner_inner(a, b)
        inn_key = (inn[1], inn[2]) if inn else None
        if mk_key != open_mark:
            close_mark()
            if mk_key[0]:
                mks, is_blk = mk_key
                blk_cls = " align-block" if is_blk else ""
                extra_ids = f' data-align-ids="{" ".join(str(x) for x in mks)}"' if len(mks) > 1 else ""
                out.append(f'<mark class="align{blk_cls}" data-align-id="{mks[0]}"{extra_ids}>')
                open_mark = mk_key
        if inn_key != open_inner:
            close_inner()
            if inn_key is not None:
                if inn_key[0] == "sym":
                    out.append(f'<span class="lk-sym" data-sym="{esc(inn_key[1])}">')
                else:
                    out.append(_INNER_TAG[inn_key[0]][0])
                open_inner = inn_key
        out.append(seg)
    if not at_line_start:
        close_mark()
        out.append("</span>")
    elif n == 0:
        out.append('<span class="code-line" data-ln="%d"><span class="ln-gutter"></span></span>' % base_line)
    return "".join(out)


def _strip_docstring(src: str, doc: str = "") -> tuple[str, int]:
    """Drop a single leading `/-- ... -/` block (rendered separately as prose).
    Returns `(snippet, stripped_lines)` where `stripped_lines` is the number of newlines
    removed from the head of `src` (used to keep file line numbers exact)."""
    head = src.lstrip()
    end = head.find("-/")
    if head.startswith("/--") and end != -1 and "/-" not in head[3:end]:
        new = head[end + 2 :].lstrip("\n")
        return new, src[: len(src) - len(new)].count("\n")
    return src, 0


def _strip_leading_attrs(src: str) -> tuple[str, int]:
    """Drop leading `@[...]` attribute blocks (single- or multi-line, e.g. `@[oasis ...]`),
    returning `(snippet, stripped_lines)` so `structure` / `def` / `inductive` starts on
    line 1 while keeping file line numbers exact."""
    cur = src
    removed_nl = 0
    while True:
        m = re.match(r"^[ \t\n]*@\[", cur)
        if not m:
            break
        i = m.end()
        depth = 1
        in_str = False
        esc_next = False
        n = len(cur)
        while i < n and depth > 0:
            ch = cur[i]
            if in_str:
                if esc_next:
                    esc_next = False
                elif ch == "\\":
                    esc_next = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "-" and cur[i : i + 2] == "--":
                    nl = cur.find("\n", i + 2)
                    i = n if nl == -1 else nl
                    continue
                elif ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
            i += 1
        if depth != 0:
            break
        while i < n and cur[i] in (" ", "\t"):
            i += 1
        while i < n and cur[i] == "\n":
            i += 1
            j = i
            while j < n and cur[j] in (" ", "\t"):
                j += 1
            if j < n and cur[j] != "\n":
                break
            i = j
        removed_nl += cur[:i].count("\n")
        cur = cur[i:]
    return cur, removed_nl


def _strip_decl_header(src: str, doc: str = "") -> tuple[str, int]:
    """Strip leading `/-- ... -/` docstrings and `@[...]` attribute blocks in any order."""
    cur = src
    total_nl = 0
    while True:
        next_cur, nl1 = _strip_docstring(cur, doc)
        next_cur, nl2 = _strip_leading_attrs(next_cur)
        if nl1 == 0 and nl2 == 0:
            break
        total_nl += nl1 + nl2
        cur = next_cur
    if src.strip() and not cur.strip():
        return _strip_docstring(src, doc)
    return cur, total_nl


# ---------------------------------------------------------------------------
# Multi-layer / multi-domain helpers & OASIS section metadata
# ---------------------------------------------------------------------------


def _item_domain(item: dict[str, Any]) -> str:
    raw = str(item.get("domain") or "").strip()
    if raw:
        return raw
    iid = str(item.get("id") or "").strip()
    if "." in iid:
        prefix = iid.split(".", 1)[0].strip()
        if prefix in DOMAIN_META:
            return prefix
    return "other"


def _domain_layer(domain: str) -> str:
    meta = DOMAIN_META.get(domain)
    return meta[0] if meta else "other"


def _is_chapter5_section(sec_str: Any) -> bool:
    num = str(sec_str or "").strip().lstrip("§").strip()
    return num == "5" or num.startswith("5.")


def _item_layer(item: dict[str, Any]) -> str:
    explicit = str(item.get("layer") or "").strip()
    if explicit:
        return explicit
    dom = _item_domain(item)
    if dom in DOMAIN_META:
        return DOMAIN_META[dom][0]
    if _is_chapter5_section(item.get("primary_section")):
        return "device"
    for sec in item.get("sections") or ():
        if _is_chapter5_section(sec):
            return "device"
    return "other"


def _layer_sort_key(layer: str) -> tuple[int, str]:
    try:
        return (LAYER_ORDER.index(layer), layer)
    except ValueError:
        return (len(LAYER_ORDER), layer)


def _domain_sort_key(domain: str) -> tuple[int, int, str]:
    layer = _domain_layer(domain)
    l_rank = _layer_sort_key(layer)[0]
    try:
        d_rank = DOMAIN_ORDER.index(domain)
    except ValueError:
        d_rank = len(DOMAIN_ORDER)
    return (l_rank, d_rank, domain)


def _layer_label(layer: str) -> str:
    if layer in LAYER_META:
        return LAYER_META[layer]
    return layer.replace("_", " ").replace("-", " ").title() or "Other"


def _domain_heading(domain: str, *, is_flow: bool = False) -> str:
    meta = DOMAIN_META.get(domain)
    if meta:
        return meta[2] if is_flow else meta[1]
    pretty = domain.replace("_", " ").replace("-", " ").title() or "Other"
    return f"{pretty} Walkthroughs" if is_flow else pretty


def _domain_short_label(domain: str) -> str:
    meta = DOMAIN_META.get(domain)
    if meta:
        return meta[3]
    return domain.replace("_", " ").replace("-", " ").title() or "Other"


def _oasis_section_group(sec: dict[str, Any]) -> tuple[str, str]:
    """Return `(group_key, group_label)` for an OASIS section in collapsible `#toc-oasis` and filters."""
    raw_num = str(sec.get("number") or sec.get("label") or "").strip()
    num = raw_num.lstrip("§").strip()
    if num == "2.7" or num.startswith("2.7."):
        return ("§2.7", "Split Virtqueues (§2.7)")
    if num == "2.8" or num.startswith("2.8."):
        return ("§2.8", "Packed Virtqueues (§2.8)")
    if num == "4.1" or num.startswith("4.1."):
        return ("§4.1", "Virtio Over PCI Bus (§4.1)")
    if num == "4.2" or num.startswith("4.2."):
        return ("§4.2", "Virtio Over MMIO (§4.2)")
    if num == "2" or num.startswith("2."):
        return ("§2", "Basic Facilities (§2)")
    if num == "3" or num.startswith("3."):
        return ("§3", "General Initialization & Operation (§3)")
    if num == "4" or num.startswith("4."):
        return ("§4", "Virtio Transport Options (§4)")
    if num == "5" or num.startswith("5."):
        return ("§5", "Device Types (§5)")
    if num == "6" or num.startswith("6."):
        return ("§6", "Reserved Feature Bits (§6)")
    if num == "7" or num.startswith("7."):
        return ("§7", "Conformance (§7)")
    if num.lower().startswith("appendix"):
        return (num, num)
    m = re.match(r"^(\d+)", num)
    if m:
        top = f"§{m.group(1)}"
        return (top, f"Section {top}")
    fallback = str(sec.get("label") or sec.get("file") or "Other").strip() or "Other"
    return (fallback, fallback)


def _section_label_to_domains(sec_str: str) -> list[str]:
    """Infer canonical domain(s) from an OASIS section number or label (e.g. `§4.1.4.3`, `Appendix A`)."""
    num = str(sec_str or "").strip().lstrip("§").strip()
    if num == "2.7" or num.startswith("2.7."):
        return ["split"]
    if num == "2.8" or num.startswith("2.8."):
        return ["packed"]
    if num == "2.5" or num.startswith("2.5."):
        return ["config"]
    if num == "2.6" or num.startswith("2.6."):
        return ["bridge"]
    if num == "4":
        return ["pci", "mmio"]
    if num == "4.1" or num.startswith("4.1."):
        return ["pci"]
    if num == "4.2" or num.startswith("4.2."):
        return ["mmio"]
    if num in {"5.3", "7.2.6", "7.3.6"} or num.startswith("5.3."):
        return ["console"]
    if num in {"5.4", "7.2.7", "7.3.7"} or num.startswith("5.4."):
        return ["entropy"]
    if (
        num in {"2", "2.1", "2.2", "2.3", "2.4", "2.9", "2.11", "3", "6"}
        or num.startswith(("2.1.", "2.2.", "2.3.", "2.4.", "2.9.", "2.11.", "3.", "6."))
    ):
        return ["lifecycle"]
    if num.lower().startswith("appendix"):
        return ["split", "packed"]
    return []


def _oasis_section_domains(
    sec: dict[str, Any],
    linked_reqs: list[dict[str, Any]] | None = None,
    linked_flows: list[dict[str, Any]] | None = None,
) -> list[str]:
    raw_sec = str(sec.get("number") or sec.get("label") or "")
    doms: set[str] = set(_section_label_to_domains(raw_sec))
    if str(sec.get("file") or "") == "virtio-queue.h":
        doms.update(("split", "packed"))
    for item in [*(linked_reqs or ()), *(linked_flows or ())]:
        d = _item_domain(item)
        if d:
            doms.add(d)
    if not doms:
        doms.add("device" if _is_chapter5_section(raw_sec) else "other")
    return sorted(doms, key=_domain_sort_key)


def _oasis_sec_anchor(sec: dict[str, Any], seen: set[str]) -> str:
    """Deterministic section-based anchor (`#oasis-sec-2-7`, `#oasis-sec-4-1-4-3`, `#oasis-sec-appendix-a`)."""
    raw = str(sec.get("number") or sec.get("id") or sec.get("label") or sec.get("tex_label") or "sec").strip()
    raw = raw.lstrip("§").strip()
    slug = re.sub(r"[^a-z0-9]+", "-", raw.lower()).strip("-") or "sec"
    base = f"oasis-sec-{slug}"
    cand = base
    if cand in seen:
        extra = re.sub(r"[^a-z0-9]+", "-", str(sec.get("tex_label") or sec.get("file") or "").lower()).strip("-")
        if extra:
            cand = f"{base}-{extra}"
    n = 2
    while cand in seen:
        cand = f"{base}-{n}"
        n += 1
    seen.add(cand)
    return cand


def _fmt_oasis_section_tag(sec_str: str) -> str:
    s = str(sec_str or "").strip()
    if not s:
        return ""
    if s[0].isdigit():
        return f"§{s}"
    return s


def _ordered_oasis_files(
    oasis_meta: dict[str, Any], sentences_doc: dict[str, Any] | None = None
) -> list[tuple[str, str]]:
    """Return ordered `[(filename, formatted_section_str)]` derived from `oasis_meta['files']` and `sentences_doc`."""
    files_meta = oasis_meta.get("files") if isinstance(oasis_meta.get("files"), dict) else {}
    sec_order: list[str] = []
    sec_by_file: dict[str, list[str]] = {}
    if isinstance(sentences_doc, dict):
        for sec in sentences_doc.get("sections") or []:
            fname = str(sec.get("file") or "").strip()
            if not fname:
                continue
            if fname not in sec_order:
                sec_order.append(fname)
            lbl = str(sec.get("label") or sec.get("number") or "").strip()
            if lbl:
                sec_by_file.setdefault(fname, []).append(lbl)

    ordered_names: list[str] = [fn for fn in sec_order if fn in files_meta or not files_meta]
    for fn in files_meta:
        if fn not in ordered_names:
            ordered_names.append(fn)

    out: list[tuple[str, str]] = []
    for fn in ordered_names:
        meta = files_meta.get(fn) if isinstance(files_meta.get(fn), dict) else {}
        sec_str = _fmt_oasis_section_tag(str(meta.get("section") or ""))
        if not sec_str and fn in sec_by_file:
            labels = sec_by_file[fn]
            sec_str = labels[0] if len(labels) == 1 else f"{labels[0]}–{labels[-1]}"
        out.append((fn, sec_str))
    return out


def _normalize_policy_matrices(trace: dict[str, Any]) -> list[dict[str, Any]]:
    """Accept legacy singular `policy_matrix` dict and/or plural `policy_matrices` list."""
    raw_list: list[dict[str, Any]] = []
    pms = trace.get("policy_matrices")
    if isinstance(pms, list):
        raw_list.extend(m for m in pms if isinstance(m, dict))
    pm = trace.get("policy_matrix")
    if isinstance(pm, dict) and pm.get("columns"):
        raw_list.append(pm)
    elif isinstance(pm, list):
        raw_list.extend(m for m in pm if isinstance(m, dict))

    normalized: list[dict[str, Any]] = []
    seen_keys: set[tuple[str, tuple[str, ...], tuple[str, ...]]] = set()
    for raw in raw_list:
        cols = [c for c in (raw.get("columns") or []) if isinstance(c, dict)]
        if not cols:
            continue
        fields = [str(f) for f in (raw.get("fields") or [])]
        if not fields:
            for c in cols:
                for k in (c.get("values") or {}):
                    ks = str(k)
                    if ks not in fields:
                        fields.append(ks)
        is_legacy = not raw.get("title") and not raw.get("trigger_decls")
        title = str(raw.get("title") or "ChainPolicy modes")
        heading = str(raw.get("heading") or ("ChainPolicy mode matrix" if is_legacy else title))
        if raw.get("summary") is not None:
            summary = str(raw["summary"])
        elif is_legacy:
            summary = (
                "OASIS VIRTIO 1.4 AMB-01 descriptor-chain policy modes "
                "(`ChainPolicy.oasis true` vs. `ChainPolicy.oasis false`), "
                "with every policy field reduced by the Lean kernel."
            )
        else:
            summary = ""
        raw_triggers = raw.get("trigger_decls")
        if isinstance(raw_triggers, list) and raw_triggers:
            triggers = {str(x) for x in raw_triggers}
        elif is_legacy:
            triggers = set(CHAIN_POLICY_DECLS)
        else:
            triggers = set()
        amb_ids = [str(x) for x in (raw.get("ambiguity_ids") or (["AMB-01"] if is_legacy else []))]
        domains = [str(x) for x in (raw.get("domains") or (["split", "packed"] if is_legacy else []))]
        sections = [str(x) for x in (raw.get("sections") or [])]
        dedup_key = (title, tuple(fields), tuple(str(c.get("label", "")) for c in cols))
        if dedup_key in seen_keys:
            continue
        seen_keys.add(dedup_key)
        normalized.append(
            {
                "title": title,
                "heading": heading,
                "summary": summary,
                "trigger_decls": triggers,
                "ambiguity_ids": amb_ids,
                "domains": domains,
                "sections": sections,
                "fields": fields,
                "columns": cols,
            }
        )
    return normalized


def _render_domain_toc(
    entries: list[tuple[str, str, str]],
    *,
    is_flow: bool = False,
) -> str:
    """Render collapsible multi-domain (and multi-layer when >1 layer) TOC HTML.

    `entries` is a list of `(layer, domain, li_html)` tuples in document order.
    """
    by_layer_domain: dict[str, dict[str, list[str]]] = {}
    for layer, domain, li_html in entries:
        by_layer_domain.setdefault(layer, {}).setdefault(domain, []).append(li_html)

    layers = sorted(by_layer_domain.keys(), key=_layer_sort_key)
    multi_layer = len(layers) > 1
    out: list[str] = []
    for layer in layers:
        dom_map = by_layer_domain[layer]
        doms = sorted(dom_map.keys(), key=_domain_sort_key)
        layer_groups: list[str] = []
        layer_total = 0
        for dom in doms:
            items = dom_map[dom]
            layer_total += len(items)
            heading = _domain_heading(dom, is_flow=is_flow)
            layer_groups.append(
                f'<details class="toc-group" data-domain="{esc(dom)}" data-layer="{esc(layer)}" open>'
                f'<summary class="toc-group-title">'
                f'<span class="toc-group-label">{esc(heading)}</span>'
                f'<span class="toc-group-count" data-total="{len(items)}">{len(items)}</span>'
                f"</summary>"
                f'<ul class="toc-list">{"".join(items)}</ul>'
                f"</details>"
            )
        if multi_layer:
            out.append(
                f'<div class="toc-layer" data-layer="{esc(layer)}">'
                f'<div class="toc-layer-title">{esc(_layer_label(layer))} '
                f'<span class="toc-group-count" data-total="{layer_total}">{layer_total}</span></div>'
                f'{"".join(layer_groups)}'
                f"</div>"
            )
        else:
            out.extend(layer_groups)
    return "".join(out)


def render_header_subtitle(sentences_doc: dict[str, Any], trace_payload: dict[str, Any]) -> str:
    """Compute header subtitle dynamically from active domains and layers."""
    reqs = trace_payload.get("requirements") or []
    flows = trace_payload.get("flows") if isinstance(trace_payload.get("flows"), list) else []
    active_domains = sorted({_item_domain(x) for x in [*reqs, *flows]}, key=_domain_sort_key)
    if not active_domains:
        counts = trace_payload.get("counts") if isinstance(trace_payload.get("counts"), dict) else {}
        for map_key in ("requirements_by_domain", "flows_by_domain"):
            dom_map = counts.get(map_key)
            if isinstance(dom_map, dict):
                for d, cnt in dom_map.items():
                    if isinstance(cnt, int) and cnt > 0 and str(d) not in active_domains:
                        active_domains.append(str(d))
        active_domains.sort(key=_domain_sort_key)
    if not active_domains:
        for sec in (sentences_doc.get("sections") or []):
            for d in _section_label_to_domains(str(sec.get("number") or sec.get("label") or "")):
                if d not in active_domains:
                    active_domains.append(d)
        active_domains.sort(key=_domain_sort_key)

    device_dom_set = {
        _item_domain(x) for x in [*reqs, *flows] if _item_layer(x) == "device" and _item_domain(x) != "other"
    }
    vq_doms = [d for d in active_domains if _domain_layer(d) == "virtqueue"]
    tr_doms = [d for d in active_domains if _domain_layer(d) == "transport"]
    dev_doms = [d for d in active_domains if d in device_dom_set]
    other_doms = [
        d for d in active_domains if _domain_layer(d) not in {"virtqueue", "transport"} and d not in device_dom_set and d != "other"
    ]

    if vq_doms and not tr_doms and not dev_doms and not other_doms:
        parts = []
        if "split" in vq_doms:
            parts.append("§2.7 Split")
        if "packed" in vq_doms:
            parts.append("§2.8 Packed")
        full_scope = " & ".join(parts) if parts else "Virtqueues"
        full_title = f"OASIS VIRTIO 1.4 ({full_scope}) ↔ Lean 4"
        return f'<span title="{esc(full_title)}">VIRTIO 1.4 &harr; Lean 4</span>'

    full_parts: list[str] = []
    if vq_doms:
        full_parts.append("Virtqueues")
    if tr_doms:
        tr_labels = " / ".join(_domain_short_label(d) for d in tr_doms)
        full_parts.append(f"Transport: {tr_labels}")
    if dev_doms:
        dev_labels = " / ".join(_domain_short_label(d) for d in dev_doms)
        full_parts.append(f"Devices: {dev_labels}")
    if other_doms:
        for d in other_doms:
            full_parts.append(_domain_short_label(d))
    full_scope = " & ".join(full_parts) if full_parts else "Specification"
    full_title = f"OASIS VIRTIO 1.4 ({full_scope}) ↔ Lean 4"
    return f'<span title="{esc(full_title)}">VIRTIO 1.4 &harr; Lean 4</span>'


# ---------------------------------------------------------------------------
# Render context (symbol index + per-requirement alignments) and declaration boxes
# ---------------------------------------------------------------------------


class RenderCtx:
    """Read-only view of the schema-2 lookup tables of `trace.json` (all optional)."""

    def __init__(self, trace: dict[str, Any]):
        self.trace = trace
        si = trace.get("symbol_index")
        self.symbol_index: dict[str, dict[str, Any]] = si if isinstance(si, dict) else {}
        sd = trace.get("sentences_display")
        self.sentences_display: dict[str, str] = sd if isinstance(sd, dict) else {}
        so = trace.get("sentences_ordinals")
        self.sentences_ordinals: dict[str, list[str]] = so if isinstance(so, dict) else {}
        self.policy_matrices: list[dict[str, Any]] = _normalize_policy_matrices(trace)
        self.policy_matrix: dict[str, Any] | None = self.policy_matrices[0] if self.policy_matrices else None
        gl = trace.get("glossary")
        self.glossary: list[dict[str, Any]] = gl if isinstance(gl, list) else []
        vec = trace.get("vectors")
        self.vectors: dict[str, list[dict[str, Any]]] = vec if isinstance(vec, dict) else {}
        self.reqs_by_id: dict[str, dict[str, Any]] = {r["id"]: r for r in trace.get("requirements", [])}
        self.sent_reqs: dict[str, list[dict[str, Any]]] = {}
        for r in trace.get("requirements", []):
            for s in r.get("sentences") or []:
                sid = s.get("id")
                if sid:
                    self.sent_reqs.setdefault(sid, []).append(r)
        # Reverse map declaration name -> [(req id, role)] from the @[oasis] roles (always present).
        self.decl_reqs: dict[str, list[tuple[str, str]]] = {}
        for r in trace.get("requirements", []):
            for role, decls in (r.get("roles") or {}).items():
                for d in decls:
                    self.decl_reqs.setdefault(d["name"], []).append((r["id"], role))
        fl = trace.get("flows")
        self.flows: list[dict[str, Any]] = fl if isinstance(fl, list) else []
        self.flows_by_id: dict[str, dict[str, Any]] = {f["id"]: f for f in self.flows if isinstance(f, dict) and f.get("id")}
        self.req_flows: dict[str, list[dict[str, Any]]] = {}
        self.decl_flows: dict[str, list[tuple[str, str]]] = {}
        for f in self.flows:
            fid = f["id"]
            for rid in f.get("related_requirements") or []:
                self.req_flows.setdefault(rid, []).append(f)
            for role, decls in (f.get("roles") or {}).items():
                for d in decls:
                    self.decl_flows.setdefault(d["name"], []).append((fid, role))

    def sym_spans(self, d: dict[str, Any]) -> list[dict[str, Any]]:
        spans: list[dict[str, Any]] = []
        for ref in d.get("refs") or []:
            c = ref.get("c")
            if not c or c not in self.symbol_index:
                continue
            spans.append(
                {
                    "line": ref.get("line"),
                    "col": ref.get("col"),
                    "end_line": ref.get("end_line", ref.get("line")),
                    "end_col": ref.get("end_col"),
                    "kind": "sym",
                    "data": {"sym": c},
                }
            )
        return spans

    @staticmethod
    def align_spans(
        d: dict[str, Any], alignments: list[dict[str, Any]], *, with_labels: bool = False
    ) -> list[dict[str, Any]]:
        """Alignments whose file range lies inside declaration `d` (pure range containment).
        `with_labels` attaches the marker glyph and the (shortened) OASIS phrase of each
        alignment so the full declaration can be read on its own."""
        spans: list[dict[str, Any]] = []
        ls, le = d.get("line_start"), d.get("line_end")
        if not isinstance(ls, int) or not isinstance(le, int):
            return spans
        for a in alignments:
            if a.get("file_rel") != d.get("file_rel"):
                continue
            a_ls, a_le = a.get("line_start"), a.get("line_end", a.get("line_start"))
            if not isinstance(a_ls, int) or not isinstance(a_le, int):
                continue
            if a_ls < ls or a_le > le:
                continue
            # `all_usages` alignments claim several separate usage sites; the others claim one range.
            segments = a.get("segments") if isinstance(a.get("segments"), list) and a.get("segments") else [
                {"line": a_ls, "col_start": a.get("col_start"), "end_line": a_le, "col_end": a.get("col_end")}
            ]
            is_block = a.get("mode") == "declaration" or (a_le - a_ls + 1 > 6)
            for seg in segments:
                seg_block = is_block and seg.get("col_start") is None and seg.get("col_end") is None
                spans.append(
                    {
                        "line": seg.get("line"),
                        "col": seg.get("col_start"),
                        "end_line": seg.get("end_line", seg.get("line")),
                        "end_col": seg.get("col_end"),
                        "kind": "align",
                        "data": {
                            "marker": a.get("marker"),
                            "label": _align_label(a) if with_labels else None,
                            "block": seg_block,
                        },
                    }
                )
        return spans

    def req_chips(self, pairs: list[tuple[str, str]]) -> str:
        chips: list[str] = []
        seen: set[str] = set()
        for rid, role in pairs:
            if rid in seen or rid not in self.reqs_by_id:
                continue
            seen.add(rid)
            disp = self.reqs_by_id[rid]["disposition"]
            title_attr = f' title="{esc(role)}"' if role else ""
            chips.append(
                f'<a class="req-chip badge disp-{esc(disp)}" href="#{esc(_anchor_id(rid))}"{title_attr}>{esc(rid)}</a>'
            )
        return "".join(chips)


ALIGN_LABEL_MAX = 56


def _align_label(a: dict[str, Any]) -> str:
    """Marker glyph plus the OASIS phrase of alignment `a`, shortened for a one-line note."""
    m = a.get("marker")
    glyph = marker_glyph(int(m)) if isinstance(m, int) else ""
    phrase = str(a.get("oasis_span") or "").strip()
    if not phrase:
        return f"{glyph} whole sentence".strip()
    if len(phrase) > ALIGN_LABEL_MAX:
        phrase = phrase[: ALIGN_LABEL_MAX - 1].rstrip() + "…"
    return f"{glyph} “{phrase}”".strip()


def _anchor_id(req_id: str) -> str:
    return "req-" + re.sub(r"[^a-zA-Z0-9_-]", "-", req_id)


def _flow_anchor_id(flow_id: str) -> str:
    return "flow-" + re.sub(r"[^a-zA-Z0-9_-]", "-", flow_id)


def _sent_anchor(sentence_id: str) -> str:
    return "sent-" + re.sub(r"[^a-zA-Z0-9_-]", "-", sentence_id.rsplit("#", 1)[-1])


def _short_sym_link(name: str, ctx: RenderCtx | None) -> str:
    short = name.removeprefix("LeanVirtio.").removeprefix("Transport.").removeprefix("Strong.")
    if ctx and name in ctx.symbol_index:
        return f'<span class="lk-sym" data-sym="{esc(name)}">{esc(short)}</span>'
    return esc(short)


def _render_iff_heads(d: dict[str, Any], ctx: RenderCtx | None = None) -> str:
    if d.get("shape") != "iff":
        return ""
    ih = d.get("iff_heads")
    if not isinstance(ih, dict):
        return ""
    lhs, rhs = ih.get("lhs"), ih.get("rhs")
    if not (isinstance(lhs, str) and isinstance(rhs, str) and lhs and rhs and lhs != rhs):
        return ""
    return (
        f'<div class="decl-iff-heads" title="Kernel-derived biconditional: {esc(lhs)} ⇔ {esc(rhs)}">'
        f'<span>Proves equivalence:</span> <code>{_short_sym_link(lhs, ctx)}</code> &harr; '
        f'<code>{_short_sym_link(rhs, ctx)}</code></div>'
    )


def _provenance_badges(d: dict[str, Any], ctx: RenderCtx | None = None) -> str:
    """Compact `Classical.choice` micro-badge derived solely from kernel `axioms` (P1).

    Emitted only when `"Classical.choice"` is in `axioms`; returns empty string otherwise.
    """
    si_entry = ctx.symbol_index.get(d.get("name", "")) if ctx and d.get("name") else None
    axioms = d.get("axioms") if "axioms" in d else (si_entry.get("axioms") if isinstance(si_entry, dict) else None)
    if isinstance(axioms, list) and "Classical.choice" in axioms:
        full_ax = ", ".join(str(x) for x in axioms)
        return (
            f'<span class="prov-badge axiom-choice" '
            f'title="Depends on Classical.choice (non-constructive axiom) · axioms: {esc(full_ax)}">'
            "Classical.choice</span>"
        )
    return ""


def shape_badge(
    d: dict[str, Any],
    *,
    role: str | None = None,
    ctx: RenderCtx | None = None,
    ref_info: dict[str, Any] | None = None,
) -> str:
    """Kernel-derived shape of an obligation or a model refinement.

    Keeps `⇔ equivalence` strictly for kernel `Iff` (`shape == "iff"`). Never renders
    shape badges on `witness` or `ambiguity` theorems.
    """
    if role not in {"obligation", "refinement"}:
        return ""
    shape = d.get("shape")
    sk = d.get("shape_kind")
    parts: list[str] = []
    if shape == "iff":
        parts.append(
            '<span class="shape-badge iff" title="decision procedure ⇔ declarative Prop (equivalence)">⇔ equivalence</span>'
        )
    elif d.get("kind") == "thm":
        if isinstance(sk, str) and sk in SHAPE_KIND_META and sk != "iff":
            mod, lbl, tip = SHAPE_KIND_META[sk]
            parts.append(f'<span class="shape-badge {mod}" title="{esc(tip)}">{esc(lbl)}</span>')
        elif sk == "iff" and shape is None:
            parts.append(
                '<span class="shape-badge iff" title="decision procedure ⇔ declarative Prop (equivalence)">⇔ equivalence</span>'
            )
        elif shape == "non_iff":
            parts.append(
                '<span class="shape-badge non-iff" title="one-directional lemma (soundness), not an equivalence">→ soundness lemma</span>'
            )
    if isinstance(ref_info, dict):
        refs = ref_info.get("references")
        if refs == "decision_only":
            parts.append(
                '<span class="ref-scope-badge decision-only" '
                'title="Theorem statement references executable decision procedure(s) only, not the declarative Spec rule (Prop)">decision-only</span>'
            )
        elif refs == "prop":
            parts.append(
                '<span class="ref-scope-badge bridges" '
                'title="Theorem statement directly references the declarative Spec rule (Prop)">bridges Prop</span>'
            )
    return " ".join(parts)


def _render_tokens(tokens: Any, fallback_text: str, ctx: RenderCtx | None) -> str:
    """Render elaborator-tagged tokens (`[{t, c}]`) with clickable `.lk-sym` spans for indexed constants."""
    if isinstance(tokens, list) and tokens:
        sym_idx = ctx.symbol_index if ctx else {}
        out: list[str] = []
        for tok in tokens:
            if not isinstance(tok, dict):
                continue
            t = str(tok.get("t", ""))
            c = tok.get("c")
            if c and c in sym_idx:
                out.append(f'<span class="lk-sym" data-sym="{esc(c)}">{esc(t)}</span>')
            else:
                out.append(highlight_lean_code(t))
        return "".join(out)
    return highlight_lean_code(fallback_text)


def render_pp_tokens(d: dict[str, Any], ctx: RenderCtx) -> str:
    """Short formal statement. Tokens whose constant is in `symbol_index` become links."""
    return _render_tokens(d.get("pp_type_tokens"), d.get("pp_type_short") or d.get("pp_type") or "", ctx)


def _sig_table(d: dict[str, Any], ctx: RenderCtx | None = None) -> str:
    params = d.get("params")
    conclusion = d.get("conclusion")
    if not isinstance(params, list) or conclusion is None:
        return ""
    rows: list[str] = []
    n_explicit = 0
    n_hyps = 0
    n_implicit = 0
    n_inst = 0
    for p in params:
        raw_name = str(p.get("name", "_"))
        is_prop = bool(p.get("is_prop"))
        bi = str(p.get("binder_info") or "")
        if not bi:
            bi = "explicit" if p.get("explicit", True) else "implicit"
        if bi == "instance":
            n_inst += 1
            cls = "inst"
            label = "instance"
            disp_name = f"[{raw_name}]"
        elif is_prop:
            n_hyps += 1
            cls = "hyp"
            label = "hypothesis"
            if bi == "implicit":
                disp_name = f"{{{raw_name}}}"
            elif bi == "strict_implicit":
                disp_name = f"⦃{raw_name}⦄"
            else:
                disp_name = raw_name
        elif bi == "strict_implicit":
            n_implicit += 1
            cls = "imp strict-imp"
            label = "strict implicit"
            disp_name = f"⦃{raw_name}⦄"
        elif bi == "implicit":
            n_implicit += 1
            cls = "imp"
            label = "implicit"
            disp_name = f"{{{raw_name}}}"
        else:
            n_explicit += 1
            cls = "var"
            label = "input"
            disp_name = raw_name
        type_html = _render_tokens(p.get("type_tokens"), str(p.get("type", "")), ctx)
        rows.append(
            f'<tr class="{cls}"><td class="sig-role">{label}</td>'
            f'<td><code>{esc(disp_name)}</code></td>'
            f"<td><code>{type_html}</code></td></tr>"
        )
    kind = d.get("kind")
    out_label = "conclusion" if kind == "thm" else "returns"
    concl_html = _render_tokens(d.get("conclusion_tokens"), str(conclusion), ctx)
    rows.append(
        f'<tr class="ret"><td class="sig-role">{out_label}</td><td></td>'
        f"<td><code>{concl_html}</code></td></tr>"
    )
    meta_html = ""
    if len(params) >= 5 or n_hyps >= 3:
        bits = [f"{n_explicit} inputs", f"{n_hyps} hypotheses"]
        if n_implicit:
            bits.append(f"{n_implicit} implicit")
        if n_inst:
            bits.append(f"{n_inst} instance")
        meta_html = f' <span class="count sig-meta">{" · ".join(bits)}</span>'
    return (
        '<details class="sig-fold"><summary>Signature'
        + (f' <span class="count">{len(params)}</span>' if params else "")
        + meta_html
        + "</summary>"
        '<div class="table-scroll"><table class="sig-table"><caption>Signature</caption>'
        "<thead><tr><th></th><th>name</th><th>type</th></tr></thead>"
        f'<tbody>{"".join(rows)}</tbody></table></div></details>'
    )


def _trace_steps_table(d: dict[str, Any], ctx: RenderCtx | None = None) -> str:
    """Render kernel-reduced execution trace(s) with structured P1 `state_fields` delta dimming
    and multi-run (`trace_runs`) sub-headers. Zero regex parsing of `{ k := v }` strings."""
    raw_runs = d.get("trace_runs")
    runs: list[dict[str, Any]] = []
    if isinstance(raw_runs, list) and raw_runs:
        for r in raw_runs:
            if isinstance(r, dict) and isinstance(r.get("steps"), list) and r["steps"]:
                runs.append(r)
    if not runs:
        ts = d.get("trace_steps")
        if isinstance(ts, list) and ts:
            runs = [{"runner": "", "steps": ts}]
    if not runs:
        return ""

    total_steps = sum(len(r["steps"]) for r in runs)
    multi_run = len(runs) > 1
    t_rows_parts: list[str] = []

    for r_idx, run in enumerate(runs, 1):
        steps = run["steps"]
        if multi_run:
            runner = str(run.get("runner") or "")
            runner_short = runner.rsplit(".", 1)[-1] if runner else f"trace_{r_idx}"
            if runner and ctx and runner in ctx.symbol_index:
                runner_html = f'<span class="lk-sym" data-sym="{esc(runner)}">{esc(runner_short)}</span>'
            else:
                runner_html = esc(runner_short)
            step_word = "step" if len(steps) == 1 else "steps"
            t_rows_parts.append(
                f'<tr class="trace-run-head"><th colspan="4">'
                f"Run {r_idx}/{len(runs)} &middot; <code>{runner_html}</code> "
                f'<span class="count">({len(steps)} {step_word})</span></th></tr>'
            )

        prev_fields: dict[str, str] = {}
        for st in steps:
            side_raw = str(st.get("side", "coupled")).strip() or "coupled"
            side_cls = re.sub(r"[^a-z0-9_-]", "-", side_raw.lower())
            sf = st.get("state_fields")
            if isinstance(sf, list) and sf:
                head = str(st.get("outcome_head") or "").strip()
                head_html = f'<code class="sf-head">{highlight_lean_code(head)}</code>' if head else ""
                cur_fields: dict[str, str] = {}
                field_spans: list[str] = []
                for item in sf:
                    if not isinstance(item, dict):
                        continue
                    fk = str(item.get("k", ""))
                    fv = str(item.get("v", ""))
                    cur_fields[fk] = fv
                    is_changed = (fk not in prev_fields) or (prev_fields[fk] != fv)
                    sf_cls = "sf-changed" if is_changed else "sf-same"
                    field_spans.append(
                        f'<span class="sf-item {sf_cls}">'
                        f'<code class="sf-k">{esc(fk)}</code>'
                        f'<span class="sf-eq"> := </span>'
                        f'<code class="sf-v">{highlight_lean_code(fv)}</code></span>'
                    )
                prev_fields = cur_fields
                outcome_html = f'<div class="sf-outcome">{head_html}<div class="sf-fields">{"".join(field_spans)}</div></div>'
            else:
                prev_fields = {}
                outcome_html = f'<code>{highlight_lean_code(str(st.get("outcome", "")))}</code>'
            t_rows_parts.append(
                f'<tr><td class="trace-idx">{esc(str(st.get("step", "")))}</td>'
                f'<td><span class="persp-badge persp-{esc(side_cls)}-step">'
                f'{esc(side_raw)}</span></td>'
                f'<td><code>{highlight_lean_code(str(st.get("action", "")))}</code></td>'
                f"<td>{outcome_html}</td></tr>"
            )

    if multi_run:
        cap_count = f"{len(runs)} runs &middot; {total_steps} steps"
    else:
        cap_count = f"{total_steps} steps"
    return (
        '<div class="table-scroll trace-scroll"><table class="example-table trace-steps"><caption>Execution trace '
        f'<span class="count">{cap_count}</span></caption>'
        '<colgroup><col style="width:3%"><col style="width:8%"><col style="width:44%"><col style="width:45%"></colgroup>'
        "<thead><tr><th>#</th><th>actor</th><th>action</th><th>outcome</th></tr></thead>"
        f'<tbody>{"".join(t_rows_parts)}</tbody></table></div>'
    )


def _example_tables(d: dict[str, Any], role: str | None = None, ctx: RenderCtx | None = None) -> str:
    """Kernel-derived concrete values: structure literals, Bool instances, execution traces
    (`trace_runs` / `trace_steps`) and (for `ambiguity`-role theorems) the `have` premises +
    `f args = / ≠ value` conjuncts."""
    out: list[str] = []
    lf = d.get("literal_fields")
    if isinstance(lf, list) and lf:
        rows = "".join(
            f"<tr><td><code>{esc(str(f.get('field', '')))}</code></td><td><code>{esc(_format_literal(f.get('value', '')))}</code></td></tr>"
            for f in lf
        )
        out.append(
            '<div class="table-scroll"><table class="example-table"><caption>Example value</caption>'
            f"<tbody>{rows}</tbody></table></div>"
        )
    elif d.get("literal"):
        out.append(
            '<div class="example-literal"><span class="caption">Example value</span>'
            f"<code>{esc(_format_literal(d['literal']))}</code></div>"
        )
    inst = d.get("instances")
    if isinstance(inst, list) and inst:
        fields: list[str] = []
        for it in inst:
            for f in it.get("literal_fields") or []:
                if f.get("field") not in fields:
                    fields.append(f.get("field"))
        if fields:
            head = "".join(f"<th>{esc(str(f))}</th>" for f in fields)
            body = ""
            for it in inst:
                vals = {f.get("field"): f.get("value") for f in it.get("literal_fields") or []}
                cells = "".join(f"<td><code>{esc(_format_literal(vals.get(f, '')))}</code></td>" for f in fields)
                body += f"<tr><td><code>{esc(' '.join(str(a) for a in it.get('args', [])))}</code></td>{cells}</tr>"
            out.append(
                '<div class="table-scroll"><table class="example-table instances"><caption>Instances</caption>'
                f"<thead><tr><th>args</th>{head}</tr></thead><tbody>{body}</tbody></table></div>"
            )
        else:
            body = "".join(
                f"<tr><td><code>{esc(' '.join(str(a) for a in it.get('args', [])))}</code></td><td><code>{esc(_format_literal(it.get('literal', '')))}</code></td></tr>"
                for it in inst
            )
            out.append(
                '<div class="table-scroll"><table class="example-table instances"><caption>Instances</caption>'
                f"<thead><tr><th>args</th><th>value</th></tr></thead><tbody>{body}</tbody></table></div>"
            )
    trace_html = _trace_steps_table(d, ctx)
    if trace_html:
        out.append(trace_html)
    hb = d.get("have_bindings") or []
    eq = d.get("eq_rows") or []
    if role == "ambiguity" and ((isinstance(eq, list) and eq) or (isinstance(hb, list) and hb)):
        rows: list[str] = []
        for h in hb:
            rows.append(
                f'<tr class="premise"><td>premise</td><td><code>{esc(str(h.get("name", "")))}</code></td>'
                f'<td class="ce-op-cell"><span class="ce-op ce-def">:=</span></td>'
                f"<td><code>{highlight_lean_code(str(h.get('value', '')))}</code></td></tr>"
            )
        for row in eq:
            params = row.get("fn_params") or []
            args = row.get("args") or []
            if params and len(params) == len(args):
                binding = ", ".join(f"{p}={a}" for p, a in zip(params, args))
            else:
                binding = ", ".join(str(a) for a in args)
            fn_name = str(row.get("fn", ""))
            fn_short = fn_name.removeprefix("LeanVirtio.")
            fn_html = (
                f'<span class="lk-sym" data-sym="{esc(fn_name)}">{esc(fn_short)}</span>'
                if ctx and fn_name in ctx.symbol_index
                else esc(fn_short)
            )
            op = str(row.get("op") or "=")
            is_ne = op in ("≠", "!=")
            tr_cls = ' class="ce-row-ne"' if is_ne else ""
            op_html = (
                '<span class="ce-op ce-ne" title="not equal (Ne)">≠</span>'
                if is_ne
                else f'<span class="ce-op ce-eq">{esc(op)}</span>'
            )
            rows.append(
                f"<tr{tr_cls}><td><code>{fn_html}</code></td>"
                f"<td><code>{highlight_lean_code(binding)}</code></td>"
                f'<td class="ce-op-cell">{op_html}</td>'
                f"<td><code>{highlight_lean_code(str(row.get('value', '')))}</code></td></tr>"
            )
        out.append(
            '<div class="table-scroll"><table class="example-table counterexample"><caption>Counterexample</caption>'
            '<thead><tr><th>function</th><th>params / args</th><th class="ce-op-col">op</th><th>value</th></tr></thead>'
            f'<tbody>{"".join(rows)}</tbody></table></div>'
        )
    return "".join(out)


def _vector_tables(name: str, ctx: RenderCtx) -> str:
    """Folded test-vector tables (`trace.json.vectors[decl]`): columns are the union of
    keys in order of first appearance, with `note` last."""
    suites = ctx.vectors.get(name)
    if not isinstance(suites, list) or not suites:
        return ""
    tables: list[str] = []
    for suite in suites:
        rows = suite.get("vectors") or []
        cols: list[str] = []
        for row in rows:
            for k in row:
                if k not in cols:
                    cols.append(str(k))
        if "note" in cols:
            cols = [c for c in cols if c != "note"] + ["note"]
        head = "".join(f"<th>{esc(c)}</th>" for c in cols)
        body = "".join(
            "<tr>" + "".join(f"<td><code>{esc(str(row.get(c, '')))}</code></td>" for c in cols) + "</tr>" for row in rows
        )
        label = esc(str(suite.get("suite", "")))
        sec = esc(str(suite.get("spec_section") or ""))
        tables.append(
            f'<div class="table-scroll"><table class="example-table vectors"><caption>{label}'
            + (f' <span class="badge">{sec}</span>' if sec else "")
            + f' <span class="count">{len(rows)}</span></caption>'
            f"<thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div>"
        )
    return (
        f'<details class="vec-fold"><summary>Test vectors <span class="count">{sum(len(s.get("vectors") or []) for s in suites)}</span></summary>'
        f'{"".join(tables)}</details>'
    )


_GUTTER_MARKS_RE = re.compile(r'<(?:span|button)\b[^>]*class="ln-gutter"[^>]*data-marks="([^"]*)"')


def _code_block(rendered: str, extra_cls: str = "") -> str:
    """Wrap `render_lean_source` output. The marker gutter is as wide as the busiest line needs
    (`--gutter-marks`), so several markers on one line never overlap the code."""
    cls = "lean-code gutter" + (f" {extra_cls}" if extra_cls else "")
    widest = max((len(html.unescape(m)) for m in _GUTTER_MARKS_RE.findall(rendered)), default=1)
    style = f' style="--gutter-marks:{widest}"' if widest > 1 else ""
    return f'<pre class="{cls}"{style}><code>{rendered}</code></pre>'


def _render_decl_box(
    d: dict[str, Any],
    ctx: RenderCtx | None = None,
    alignments: list[dict[str, Any]] | None = None,
    *,
    role: str | None = None,
    show_formalizes: bool = False,
    current_req: str | None = None,
    current_flow: str | None = None,
    line_notes: bool = False,
    tables_first: bool = False,
    ref_info: dict[str, Any] | None = None,
) -> str:
    """Render one declaration.

    `line_notes` (walkthrough cards) annotates every aligned source line with its marker and
    OASIS phrase and emits empty focusable gutter jump buttons. `tables_first` (witnesses /
    ambiguity counterexamples) puts the kernel-derived execution-trace or counterexample
    table above the formal statement and folds the statement, which for these theorems is a
    long closed term.
    """
    ctx = ctx or RenderCtx({})
    alignments = alignments or []
    loc = d["file_rel"]
    if d.get("line_start") and d.get("line_end"):
        loc = f"{loc}:{d['line_start']}-{d['line_end']}"
    doc = (d.get("doc_string") or "").strip()
    raw_src = d.get("source_snippet") or ""
    src, stripped_lines = _strip_decl_header(raw_src, doc)
    base_line = (d.get("line_start") or 1) + stripped_lines
    align_sp = ctx.align_spans(d, alignments, with_labels=line_notes)
    spans = ctx.sym_spans(d) + align_sp
    kind = d["kind"]
    n_src_lines = src.count("\n") + 1 if src else 0

    src_html = _code_block(render_lean_source(src, base_line, spans, interactive_gutter=line_notes)) if src else ""
    sig_html = _sig_table(d, ctx)
    line_word = "line" if n_src_lines == 1 else "lines"
    parts: list[str] = []
    src_fold = ""
    has_code_block = False
    if kind == "thm" and (d.get("pp_type") or d.get("pp_type_short") or d.get("pp_type_tokens")):
        # Theorems: formal statement always expanded (or folded below P1 table when tables_first); tactic proof folded.
        thm_marks = sorted({int(sp["data"]["marker"]) for sp in align_sp if sp.get("data", {}).get("marker") is not None})
        thm_block = all(bool(sp.get("data", {}).get("block")) for sp in align_sp) if align_sp else False
        stmt_tokens = render_pp_tokens(d, ctx)
        if thm_marks:
            ids_s = " ".join(str(m) for m in thm_marks)
            m0 = thm_marks[0]
            extra_ids = f' data-align-ids="{ids_s}"' if len(thm_marks) > 1 else ""
            blk_cls = " align-block" if thm_block else ""
            parts.append(
                f'<pre class="lean-code stmt" data-align-ids="{ids_s}">'
                f'<code><mark class="align{blk_cls}" data-align-id="{m0}"{extra_ids}>{stmt_tokens}</mark></code></pre>'
            )
        else:
            parts.append(f'<pre class="lean-code stmt"><code>{stmt_tokens}</code></pre>')
        if src:
            has_code_block = True
            src_fold = f'<details class="src-fold"><summary>Lean source &amp; proof ({n_src_lines} {line_word})</summary>{src_html}</details>'
    else:
        # Definitions, structures, and inductives: full clean Lean code always expanded.
        has_code_block = True
        code = src or f"{d['user_name']} : {d.get('pp_type') or ''}"
        parts.append(
            _code_block(
                render_lean_source(code, base_line, spans if src else [], interactive_gutter=line_notes),
                "decl-primary",
            )
        )

    doc_html = (
        f'<details class="author-note"><summary>Author note</summary>'
        f'<div class="decl-doc">{render_docstring(doc)}</div></details>'
        if doc
        else ""
    )
    formalizes = ""
    if show_formalizes:
        pairs = ctx.decl_reqs.get(d["name"], [])
        si_entry = ctx.symbol_index.get(d["name"], {})
        for br in si_entry.get("bound_requirements") or []:
            if isinstance(br, dict) and br.get("req"):
                pairs = pairs + [(br["req"], br.get("role", ""))]
        if current_req:
            pairs = [(rid, rrole) for rid, rrole in pairs if rid != current_req]
        chips = ctx.req_chips(pairs)
        seen_flows: set[str] = set()
        flow_chips_parts: list[str] = []
        for fid, frole in ctx.decl_flows.get(d["name"], []):
            if fid == current_flow or fid in seen_flows or fid not in ctx.flows_by_id:
                continue
            seen_flows.add(fid)
            fobj = ctx.flows_by_id[fid]
            title_attr = f' title="{esc(fobj["title"])}' + (f' ({esc(frole)})' if frole else "") + '"'
            flow_chips_parts.append(
                f'<a class="flow-chip badge kind-{esc(fobj["kind"])}" href="#{esc(_flow_anchor_id(fid))}"{title_attr}>{esc(fid)}</a>'
            )
        all_chips = chips + "".join(flow_chips_parts)
        if all_chips:
            lbl = "Also formalizes" if current_req else "This declaration formalizes"
            formalizes = f'<div class="decl-formalizes"><span class="lbl">{lbl}</span>{all_chips}</div>'

    kind_label = KIND_LABEL.get(kind, kind)
    if d.get("is_private"):
        kind_label = "private " + kind_label
    examples_html = _example_tables(d, role, ctx)
    vectors_html = _vector_tables(d["name"], ctx)
    if tables_first and kind == "thm" and examples_html and parts:
        stmt_fold = (
            '<details class="stmt-fold"><summary>Formal theorem statement</summary>'
            f'{"".join(parts)}</details>'
        )
        body = examples_html + stmt_fold + doc_html + sig_html + vectors_html + src_fold
    else:
        body = "".join(parts) + examples_html + doc_html + sig_html + vectors_html + src_fold
    wrap_btn = (
        '<button type="button" class="wrap-toggle" aria-pressed="false" title="Toggle line wrapping">Wrap</button>'
        if has_code_block
        else ""
    )
    badge_html = shape_badge(d, role=role, ctx=ctx, ref_info=ref_info)
    badge_part = f" {badge_html}" if badge_html else ""
    prov_html = _provenance_badges(d, ctx)
    iff_heads_bar = _render_iff_heads(d, ctx)
    return (
        f'<div class="decl-box" data-decl="{esc(d["name"])}" data-kind="{esc(kind)}">'
        f'<div class="decl-head"><span class="decl-head-main"><span class="decl-kind">{esc(kind_label)}</span> '
        f'<strong>{esc(d["user_name"])}</strong>{badge_part}</span>'
        f'<span class="decl-head-right">{prov_html}{wrap_btn}<span class="decl-loc">{esc(loc)}</span></span></div>'
        f"{iff_heads_bar}{formalizes}{body}"
        f"</div>"
    )


def _render_xref_chips(
    already_shown: list[tuple[dict[str, Any], str]],
    ctx: RenderCtx,
) -> str:
    if not already_shown:
        return ""
    ref_chips = "".join(
        f'<span class="wit-xref">↳ <code>{_short_sym_link(d["name"], ctx)}</code> '
        f'<span class="wit-xref-role">(shown in {esc(prev_role)})</span></span>'
        for d, prev_role in already_shown
    )
    return f'<div class="card-crosslinks inline wit-xrefs">{ref_chips}</div>'


def _render_role_fold(
    role: str,
    label: str,
    items: list[dict[str, Any]],
    ctx: RenderCtx,
    alignments: list[dict[str, Any]],
    aid: str,
    current_req: str | None = None,
    tables_first: bool = False,
    ref_info_map: dict[str, dict[str, Any]] | None = None,
    already_shown: list[tuple[dict[str, Any], str]] | None = None,
) -> str:
    already_shown = already_shown or []
    total = len(items) + len(already_shown)
    if not total:
        return ""
    ref_info_map = ref_info_map or {}
    boxes = "".join(
        _render_decl_box(
            d,
            ctx,
            alignments,
            role=role,
            current_req=current_req,
            tables_first=tables_first,
            ref_info=ref_info_map.get(d["name"]),
        )
        for d in items
    )
    refs_html = _render_xref_chips(already_shown, ctx)
    return (
        f'<details class="role-fold role-{esc(role)}" id="{esc(aid)}-role-{esc(role)}">'
        f'<summary>{esc(label)} <span class="count">{total}</span></summary>'
        f'<div class="fold-body">{boxes}{refs_html}</div>'
        f"</details>"
    )


def _render_witness_group_html(
    cls: str,
    title_cls: str,
    heading: str,
    items: list[dict[str, Any]],
    already_shown: list[tuple[dict[str, Any], str]],
    ctx: RenderCtx,
    alignments: list[dict[str, Any]],
    current_req: str | None,
) -> str:
    total = len(items) + len(already_shown)
    if total == 0:
        return ""
    boxes = "".join(
        _render_decl_box(d, ctx, alignments, role="witness", current_req=current_req, tables_first=True)
        for d in items
    )
    refs_html = _render_xref_chips(already_shown, ctx)
    tcls = f"witness-group-title {title_cls}".strip()
    return (
        f'<div class="witness-group {esc(cls)}">'
        f'<div class="{esc(tcls)}">{heading} <span class="count">{total}</span></div>'
        f"{boxes}{refs_html}</div>"
    )


def _find_alignment_host(a: dict[str, Any], r: dict[str, Any], ctx: RenderCtx) -> dict[str, Any] | None:
    for decls in (r.get("roles") or {}).values():
        for d in decls:
            if RenderCtx.align_spans(d, [a]):
                return d
    for name in (a.get("in_decl"), a.get("decl")):
        d = ctx.symbol_index.get(name or "")
        if d and RenderCtx.align_spans(d, [a]):
            return d
    return None


# Two code excerpts of one declaration are shown as a single block when at most this many
# source lines separate their claimed line ranges (so their context lines would touch).
EXCERPT_MERGE_GAP = 2

UNALIGNED_STATUS_META: dict[str, tuple[str, str]] = {
    "narrative": ("narrative", "Introduction, motivation or cross-reference: states no step, state or constraint"),
    "not-modelled": ("not modelled", "Behaviour or state the Lean model deliberately does not represent"),
    "subsumed": ("subsumed", "Restates a step that another aligned unit of this walkthrough already covers"),
}


def _alignment_block(a: dict[str, Any], host: dict[str, Any]) -> dict[str, Any] | None:
    """Displayable excerpt of alignment `a` inside declaration `host`.

    `stmt`: the alignment claims a whole theorem, shown as its kernel statement.
    `code`: the alignment claims file lines `lo..hi` of the header-stripped source of `host`
    (`ctx` extra lines of surrounding context are shown dimmed around branch claims).
    """
    mode = a.get("mode")
    if mode == "declaration" and host.get("kind") == "thm" and (host.get("pp_type_tokens") or host.get("pp_type_short")):
        return {"kind": "stmt", "host": host, "aligns": [a]}
    if not host.get("source_snippet"):
        return None
    src, stripped = _strip_decl_header(host["source_snippet"], (host.get("doc_string") or "").strip())
    base = int(host.get("line_start") or 1) + stripped
    last = base + len(src.split("\n")) - 1
    if mode == "declaration":
        lo, hi = base, last
    else:
        lo = int(a["line_start"])
        hi = int(a.get("line_end") or lo)
    return {
        "kind": "code",
        "host": host,
        "lo": max(base, min(lo, last)),
        "hi": max(base, min(hi, last)),
        "ctx": 1 if mode == "branch" else 0,
        "aligns": [a],
    }


def _blocks_mergeable(g: dict[str, Any], b: dict[str, Any]) -> bool:
    return (
        g["kind"] == "code"
        and b["kind"] == "code"
        and g["host"]["name"] == b["host"]["name"]
        and b["lo"] - g["hi"] <= EXCERPT_MERGE_GAP
        and g["lo"] - b["hi"] <= EXCERPT_MERGE_GAP
    )


def _merge_blocks(blocks: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Merge code excerpts of the same declaration whose claimed line ranges overlap or lie
    within `EXCERPT_MERGE_GAP` lines of each other. Purely a layout rule over validated line
    ranges: the same source lines are never printed twice on one card row."""
    groups: list[dict[str, Any]] = []
    for b in blocks:
        cur = {**b, "aligns": list(b["aligns"])}
        merged = True
        while merged:
            merged = False
            for g in groups:
                if _blocks_mergeable(g, cur):
                    groups.remove(g)
                    cur = {
                        **g,
                        "lo": min(g["lo"], cur["lo"]),
                        "hi": max(g["hi"], cur["hi"]),
                        "ctx": max(g["ctx"], cur["ctx"]),
                        "aligns": g["aligns"] + cur["aligns"],
                    }
                    merged = True
                    break
        groups.append(cur)
    for g in groups:
        g["aligns"].sort(key=lambda x: int(x.get("marker") or 0))
    groups.sort(key=lambda g: int(g["aligns"][0].get("marker") or 0))
    return groups


def _owner_blocks(alignments: list[dict[str, Any]], owner: dict[str, Any], ctx: RenderCtx) -> list[dict[str, Any]]:
    blocks: list[dict[str, Any]] = []
    for a in alignments:
        if not isinstance(a.get("marker"), int):
            continue
        host = _find_alignment_host(a, owner, ctx)
        if host is None:
            continue
        block = _alignment_block(a, host)
        if block is not None:
            blocks.append(block)
    return blocks


def _clause_head(
    a: dict[str, Any],
    host: dict[str, Any],
    ctx: RenderCtx,
    *,
    is_defect: bool = False,
    jump: bool = True,
    ref_below: bool = False,
) -> str:
    """One `"phrase" ↔ Target` 2-row CSS Grid header of a clause excerpt. With `jump` the source
    location (basename-only, full path in `title`) is a button that reveals the same lines in
    the full declaration on the card."""
    m = int(a["marker"])

    def _sym_wrap(label: str, key: str) -> str:
        if key and key in ctx.symbol_index:
            return f'<span class="lk-sym" data-sym="{esc(key)}">{esc(label)}</span>'
        return esc(label)

    raw_span = str(a.get("oasis_span") or "").strip()
    if raw_span:
        phrase_html = f'<span class="clause-phrase">&quot;{esc(raw_span)}&quot;</span>'
    else:
        phrase_html = '<span class="clause-phrase whole">whole sentence</span>'

    decl_name = str(a.get("decl") or "")
    in_decl = a.get("in_decl")
    short_decl = decl_name.removeprefix("LeanVirtio.")
    if in_decl:
        short_in = str(in_decl).removeprefix("LeanVirtio.")
        target_html = (
            f'<code class="clause-target">{_sym_wrap(short_in, host["name"])}</code>'
            f'<span class="clause-arrow">▸</span><code class="clause-branch">{esc(short_decl.rsplit(".", 1)[-1])}</code>'
        )
    else:
        sym_key = decl_name if decl_name in ctx.symbol_index else host["name"]
        target_html = f'<code class="clause-target">{_sym_wrap(short_decl, sym_key)}</code>'

    persp = str(a.get("perspective") or "")
    if persp in PERSPECTIVE_META:
        p_lbl, p_tip = PERSPECTIVE_META[persp]
        persp_html = f'<span class="persp-badge persp-{esc(persp)}" title="{esc(p_tip)}">{esc(p_lbl)}</span>'
    else:
        persp_html = ""
    defect_html = (
        '<span class="st-badge st-defect" title="The target is a formal counterexample to this OASIS text, '
        'not an implementation of it">⚠ OASIS defect</span>'
        if is_defect
        else ""
    )
    status_html = (
        '<span class="st-badge st-abstracted" title="The Lean model realises this step in a deliberately '
        'different shape; see the note">abstracted</span>'
        if a.get("status") == "abstracted"
        else ""
    )
    below_html = (
        '<span class="clause-anchor-cue" title="Full primary declaration is unfolded directly below">full declaration below</span>'
        if ref_below
        else ""
    )
    note_html = f'<span class="align-note">{render_prose(str(a["note"]))}</span>' if a.get("note") else ""
    a_ls = a.get("line_start")
    a_le = a.get("line_end") or a_ls
    file_rel = str(host["file_rel"])
    base_name = file_rel.rsplit("/", 1)[-1]
    if isinstance(a.get("segments"), list) and len(a["segments"]) > 1:
        line_part = ", ".join(str(sg.get("line")) for sg in a["segments"])
    else:
        line_part = f"{a_ls}" + (f"–{a_le}" if a.get("range") and a_le != a_ls else "")
    full_loc = f"{file_rel}:{line_part}"
    short_loc = f"{base_name}:{line_part}"
    loc_html = (
        f'<button class="decl-loc goto-src" type="button" data-goto-align="{m}" '
        f'title="Show these lines in the full declaration ({esc(full_loc)})">{esc(short_loc)}</button>'
        if jump
        else f'<span class="decl-loc" title="{esc(full_loc)}">{esc(short_loc)}</span>'
    )
    meta_inner = f"{persp_html}{defect_html}{status_html}{below_html}{note_html}"
    meta_html = f'<div class="clause-meta">{meta_inner}</div>' if meta_inner else ""
    return (
        f'<div class="clause-head" data-align-id="{m}">'
        f'<button class="align-badge" type="button" data-align-id="{m}" title="{esc(_align_title(a))}">{marker_glyph(m)}</button>'
        f'<span class="clause-main">{phrase_html}<span class="clause-sep">&harr;</span>{target_html}</span>'
        f"{loc_html}"
        f"{meta_html}"
        f"</div>"
    )


def _render_clause_group(
    group: dict[str, Any],
    ctx: RenderCtx,
    defect_names: frozenset[str] = frozenset(),
    *,
    jump: bool = True,
    dedup_primary: set[str] | None = None,
    collapse_long_decl: bool = False,
) -> str:
    """Render one excerpt block: a header line per alignment, then the Lean text once."""
    host = group["host"]
    aligns = group["aligns"]
    is_defect = host["name"] in defect_names
    all_decl_mode = bool(aligns) and all(a.get("mode") == "declaration" for a in aligns)
    n_claimed_lines = (int(group["hi"]) - int(group["lo"]) + 1) if group["kind"] == "code" else 0
    is_ref_only = bool(
        dedup_primary
        and group["kind"] == "code"
        and host["name"] in dedup_primary
        and all_decl_mode
        and n_claimed_lines > 8
    )
    heads = "".join(_clause_head(a, host, ctx, is_defect=is_defect, jump=jump, ref_below=is_ref_only) for a in aligns)
    ids = " ".join(str(int(a["marker"])) for a in aligns)
    if is_ref_only:
        body_html = ""
    elif group["kind"] == "stmt":
        m = int(aligns[0]["marker"])
        extra_ids = f' data-align-ids="{ids}"' if len(aligns) > 1 else ""
        stmt_text = host.get("pp_type_short") or host.get("pp_type") or ""
        blk_cls = " align-block" if all_decl_mode and stmt_text.count("\n") >= 6 else ""
        stmt_html = (
            f'<pre class="lean-code stmt clause-code" data-align-ids="{ids}">'
            f'<code><mark class="align{blk_cls}" data-align-id="{m}"{extra_ids}>{render_pp_tokens(host, ctx)}</mark></code></pre>'
        )
        tables = _example_tables(host, "ambiguity", ctx) if is_defect else ""
        if tables:
            body_html = (
                f"{tables}"
                '<details class="stmt-fold"><summary>Formal theorem statement</summary>'
                f"{stmt_html}</details>"
            )
        else:
            body_html = stmt_html
    else:
        src, stripped = _strip_decl_header(host["source_snippet"], (host.get("doc_string") or "").strip())
        base = int(host.get("line_start") or 1) + stripped
        lines = src.split("\n")
        lo_i = max(0, group["lo"] - group["ctx"] - base)
        hi_i = min(len(lines), group["hi"] + group["ctx"] - base + 1)
        # Dedent by the indentation common to the non-blank lines; file columns shift by `cut`.
        shown = lines[lo_i:hi_i]
        cut = min((len(ln) - len(ln.lstrip(" ")) for ln in shown if ln.strip()), default=0)
        clipped = [ln[cut:] if ln.strip() else "" for ln in shown]
        spans = ctx.sym_spans(host) + RenderCtx.align_spans(host, aligns)
        if collapse_long_decl and all_decl_mode and len(clipped) > 20:
            head_n = 4
            head_html = _code_block(
                render_lean_source("\n".join(clipped[:head_n]), base + lo_i, spans, col_shift=cut),
                "clause-code clause-preview",
            )
            rest_lines = clipped[head_n:]
            rest_html = _code_block(
                render_lean_source("\n".join(rest_lines), base + lo_i + head_n, spans, col_shift=cut),
                "clause-code",
            )
            body_html = (
                f"{head_html}"
                f'<details class="excerpt-more"><summary>Expand remaining {len(rest_lines)} lines '
                f'({len(clipped)} total)</summary>{rest_html}</details>'
            )
        else:
            body_html = _code_block(render_lean_source("\n".join(clipped), base + lo_i, spans, col_shift=cut), "clause-code")
    cls_parts = ["clause-item", "sent-stmt"]
    if is_defect:
        cls_parts.append("defect")
    if all_decl_mode:
        cls_parts.append("mode-declaration")
    if is_ref_only:
        cls_parts.extend(["clause-compact", "clause-ref-only"])
    return f'<div class="{" ".join(cls_parts)}" data-align-ids="{ids}">{heads}{body_html}</div>'


def _render_clause_groups(
    alignments: list[dict[str, Any]],
    owner: dict[str, Any],
    ctx: RenderCtx,
    defect_names: frozenset[str] = frozenset(),
    *,
    jump: bool = True,
    dedup_primary: set[str] | None = None,
) -> tuple[list[str], set[str]]:
    """Render the merged excerpt blocks of `alignments`. Also returns the declarations whose text
    an excerpt already shows (so callers do not list them again). `jump` offers the
    source-location jump, and only for excerpts of declarations rendered in full on the card."""
    groups = _merge_blocks(_owner_blocks(alignments, owner, ctx))
    on_card = _card_decl_names(owner)
    excerpted = {
        g["host"]["name"] for g in groups if g["host"].get("kind") != "thm" or g["kind"] == "stmt"
    }
    rows = [
        _render_clause_group(
            g,
            ctx,
            defect_names,
            jump=jump and g["host"]["name"] in on_card,
            dedup_primary=dedup_primary,
        )
        for g in groups
    ]
    return rows, excerpted


def _card_decl_names(owner: dict[str, Any]) -> set[str]:
    """Declarations a requirement / walkthrough card renders in full (all of its roles)."""
    return {d["name"] for decls in (owner.get("roles") or {}).values() for d in decls}


def render_aligned_clauses(
    r: dict[str, Any], ctx: RenderCtx, *, primary_names: set[str] | None = None
) -> tuple[str, set[str]]:
    alignments = r.get("alignment")
    if not isinstance(alignments, list) or not alignments:
        return "", set()
    rows, excerpted = _render_clause_groups(alignments, r, ctx, dedup_primary=primary_names)
    if not rows:
        return "", set()
    return f'<div class="aligned-clauses">{"".join(rows)}</div>', excerpted


def render_policy_matrix(ctx: RenderCtx, pm: dict[str, Any] | None = None) -> str:
    matrix = pm if pm is not None else ctx.policy_matrix
    if not matrix:
        return ""
    fields = [str(f) for f in matrix.get("fields") or []]
    cols = matrix.get("columns") or []
    if not cols:
        return ""
    title = str(matrix.get("title") or "Policy modes")
    head = "".join(f"<th>{esc(str(c.get('label', '')))}</th>" for c in cols)
    body = ""
    for f in fields:
        cells = "".join(f"<td><code>{esc(_format_literal((c.get('values') or {}).get(f, '')))}</code></td>" for c in cols)
        body += f"<tr><th><code>{esc(f)}</code></th>{cells}</tr>"
    return (
        f'<div class="table-scroll"><table class="policy-matrix"><caption>{esc(title)}</caption>'
        f"<thead><tr><th>field</th>{head}</tr></thead><tbody>{body}</tbody></table></div>"
    )


def render_matching_policy_matrices(decl_names: set[str], ctx: RenderCtx) -> str:
    """Render every policy matrix whose `trigger_decls` intersects `decl_names`."""
    if not decl_names or not ctx.policy_matrices:
        return ""
    return "".join(
        render_policy_matrix(ctx, pm)
        for pm in ctx.policy_matrices
        if decl_names & (pm.get("trigger_decls") or set())
    )


def render_assurance_strip(
    r: dict[str, Any],
    aid: str,
    role_items: dict[str, list[dict[str, Any]]] | None = None,
    *,
    ctx: RenderCtx | None = None,
    n_wit_override: int | None = None,
    n_wc: int = 0,
    n_vecs: int = 0,
) -> str:
    roles = r.get("roles") or {}
    ev = r.get("evidence") if isinstance(r.get("evidence"), dict) else {}
    n_prop = len(roles.get("definition", []))
    n_interp = len(roles.get("interpretation", []))
    visible = role_items if role_items is not None else roles
    n_obligations = len(visible.get("obligation", []))
    n_ref = len(visible.get("refinement", []))
    n_dec = len(visible.get("decision", []))
    n_wit = len(visible.get("witness", [])) if n_wit_override is None else n_wit_override
    n_amb = len(visible.get("ambiguity", []))
    ref_href = f"#{esc(aid)}-role-refinement"
    refs = ev.get("refinements") if isinstance(ev.get("refinements"), list) else None
    iff_names = [x.get("name", "") for x in (refs or []) if x.get("shape") == "iff"]
    if refs is None:
        iff_names = [d.get("user_name", "") for d in roles.get("refinement", []) if d.get("shape") == "iff"]
    has_shape = refs is not None or any("shape" in d for d in roles.get("refinement", []))
    has_iff = bool(ev.get("has_iff")) or bool(iff_names)

    pills: list[str] = []
    if n_prop:
        pills.append(f'<a class="ev-pill def" href="#{esc(aid)}-def">Spec rule (Prop) <span class="count">{n_prop}</span></a>')
    if n_interp:
        pills.append(f'<a class="ev-pill interp" href="#{esc(aid)}-def">Interpretation <span class="count">{n_interp}</span></a>')
    if n_obligations:
        pills.append(
            f'<a class="ev-pill ref" href="#{esc(aid)}-role-obligation">Obligations <span class="count">{n_obligations}</span></a>'
        )
    if n_ref:
        if has_iff:
            short = ", ".join(x.rsplit(".", 1)[-1] for x in iff_names[:2]) + (" …" if len(iff_names) > 2 else "")
            pills.append(
                f'<a class="ev-pill iff" href="{ref_href}" title="{esc(", ".join(iff_names))}">'
                f'⇔ equivalence <span class="names">{esc(short)}</span></a>'
            )
        elif has_shape:
            pills.append(
                f'<a class="ev-pill non-iff" href="{ref_href}">→ soundness <span class="count">{n_ref}</span></a>'
            )
        else:
            pills.append(
                f'<a class="ev-pill ref" href="{ref_href}">refinement <span class="count">{n_ref}</span></a>'
            )
    if n_dec:
        pills.append(
            f'<a class="ev-pill dec" href="#{esc(aid)}-role-decision">Executable check (decision) <span class="count">{n_dec}</span></a>'
        )
    if n_wit:
        pills.append(
            f'<a class="ev-pill wit" href="#{esc(aid)}-role-witness">Examples / witnesses ✓ <span class="count">{n_wit}</span></a>'
        )
    if n_wc:
        pills.append(
            f'<a class="ev-pill wc" href="#{esc(aid)}-role-write_confinement">write confinement ✓ <span class="count">{n_wc}</span></a>'
        )
    if n_vecs:
        pills.append(
            f'<a class="ev-pill vec" href="#{esc(aid)}" data-jump-fold="vec" title="Open executable-oracle test vectors on this card">'
            f'test vectors <span class="count">{n_vecs}</span></a>'
        )
    if n_amb:
        pills.append(
            f'<a class="ev-pill amb" href="#{esc(aid)}-role-ambiguity">Spec ambiguity ⚠ <span class="count">{n_amb}</span></a>'
        )
    for fp in ev.get("feature_paths") or []:
        fp_s = str(fp)
        fp_short = fp_s.removeprefix("LeanVirtio.")
        fp_html = (
            f'<span class="lk-sym" data-sym="{esc(fp_s)}">{esc(fp_short)}</span>'
            if ctx and fp_s in ctx.symbol_index
            else esc(fp_short)
        )
        pills.append(f'<span class="ev-pill gate" title="@[oasis_condition] reached via R4: {esc(fp_s)}">gate ⟶ {fp_html}</span>')
    state = "iff" if has_iff else "def"
    if n_wit:
        state += " witnessed"
    return f'<div class="assurance" data-state="{state}">{"".join(pills)}</div>'


def _render_card_sentences(
    sentences: list[dict[str, Any]],
    alignments: list[dict[str, Any]],
    ctx: RenderCtx,
) -> str:
    align_by_sid: dict[str, list[dict[str, Any]]] = {}
    for a in alignments:
        align_by_sid.setdefault(str(a.get("sentence_id")), []).append(a)

    sent_blocks: list[str] = []
    prev_ctx: str | None = None
    for s in sentences:
        cur_ctx = s.get("context") or None
        ordinals = [str(x) for x in ctx.sentences_ordinals.get(s["id"], [])]
        show_ctx = bool(cur_ctx and cur_ctx != prev_ctx)
        split_ord = show_ctx and len(ordinals) > 1
        ctx_ord = " ".join(ordinals[:-1]) if split_ord else ""
        unit_ord = ordinals[-1] if split_ord else " ".join(ordinals)
        ctx_html = (
            '<div class="oasis-ctx">'
            + (f'<span class="oasis-ord">{esc(ctx_ord)}</span> ' if ctx_ord else "")
            + f"{esc(cur_ctx)}</div>"
            if show_ctx
            else ""
        )
        prev_ctx = cur_ctx
        kind_tag = "normative" if s.get("required") else s.get("unit_kind", "prose")
        al = [a for a in align_by_sid.get(s["id"], []) if isinstance(a.get("marker"), int)]
        markers = [int(a["marker"]) for a in al]
        badge_html = "".join(
            f'<button class="align-badge" type="button" data-align-id="{m}" '
            f'title="{esc(_align_title(a))}">{marker_glyph(m)}</button>'
            for a, m in zip(al, markers)
        )
        ids_attr = f' data-align-ids="{" ".join(str(m) for m in markers)}"' if markers else ""
        span_marks = [(a.get("oasis_span"), int(a["marker"])) for a in al if a.get("oasis_span")]
        ord_html = f'<span class="oasis-ord">{esc(unit_ord)}</span> ' if unit_ord else ""
        sent_blocks.append(
            f'<div class="oasis-unit"{ids_attr} data-sid="{esc(s["id"])}">'
            f'<div class="oasis-meta"><span>{esc(s["section_label"])} {esc(s["section_title"])}</span>'
            + (f'<span class="align-badges">{badge_html}</span>' if badge_html else "")
            + f'<span class="sid"><a href="#{esc(_sent_anchor(s["id"]))}" title="{esc(s["id"])} — open in Verbatim OASIS">'
            f'{esc(kind_tag)} &middot; {esc(s["id"].rsplit("#", 1)[-1])}</a></span></div>'
            f"{ctx_html}"
            f'<div class="oasis-text">{ord_html}{render_oasis_unit_text(s, ctx.sentences_display.get(s["id"]), span_marks)}</div>'
            + "</div>"
        )
    return "".join(sent_blocks)


def render_requirement_card(
    r: dict[str, Any], ctx: RenderCtx | None = None, *, book: BookModel | None = None
) -> str:
    ctx = ctx or RenderCtx({})
    rid = r["id"]
    disp = r["disposition"]
    aid = _anchor_id(rid)
    modality = r["modality"].upper().replace("_", " ")
    gate = r.get("feature_gate") or ""
    alignments: list[dict[str, Any]] = r.get("alignment") if isinstance(r.get("alignment"), list) else []

    meta_items: list[str] = [
        f'<span class="fld section" title="section">{esc(r["primary_section"])}</span>',
        f'<span class="fld actor" title="actor">{esc(r["actor"])}</span>',
        f'<span class="fld modality" title="modality (requirement strength, separate from disposition)">{esc(modality)}</span>',
    ]
    if gate:
        meta_items.append(f'<span class="fld gate" title="feature gate">if {esc(gate)}</span>')
    for amb_id in r.get("ambiguity_ids", []):
        meta_items.append(f'<a class="badge amb" href="#amb-{esc(amb_id.lower())}">{esc(amb_id)}</a>')

    struct_line = (
        '<div class="req-struct">'
        + '<span class="sep">·</span>'.join(meta_items)
        + f'<span class="req-struct-end"><a class="req-id" href="#{esc(aid)}">{esc(rid)}</a>'
        + f'<span class="badge disp-{esc(disp)}" title="disposition (verification status, separate from modality)">{esc(disp)}</span></span>'
        + "</div>"
    )

    sent_blocks_html = _render_card_sentences(r["sentences"], alignments, ctx)

    roles = r.get("roles", {})
    if disp in FORMAL_DISPOSITIONS:
        primary_defs: list[dict[str, Any]] = []
        primary_names: set[str] = set()
        decl_first_role: dict[str, str] = {}
        for d in roles.get("definition", []):
            if d["name"] not in primary_names:
                primary_names.add(d["name"])
                decl_first_role[d["name"]] = "Spec rule"
                primary_defs.append(d)
        for d in roles.get("interpretation", []):
            if d["name"] not in primary_names:
                primary_names.add(d["name"])
                decl_first_role[d["name"]] = "Interpretation"
                primary_defs.append(d)

        clauses_html, _ = render_aligned_clauses(r, ctx, primary_names=primary_names)
        primary_html = "".join(
            _render_decl_box(
                d,
                ctx,
                alignments,
                role="definition",
                show_formalizes=True,
                current_req=rid,
            )
            for d in primary_defs
        )
        seen_card_decls = set(primary_names)
        ev = r.get("evidence") if isinstance(r.get("evidence"), dict) else {}
        ref_info_map = {
            str(x.get("name")): x
            for x in (ev.get("refinements") or [])
            if isinstance(x, dict) and x.get("name")
        }

        role_items: dict[str, list[dict[str, Any]]] = {}
        folds_parts: list[str] = []

        # 1. Public obligations and supporting evidence
        for role, label, short_role in (
            ("obligation", "Normative obligations", "Obligation"),
            ("decision", "Executable checks (decision)", "Executable check"),
            ("refinement", "Refinement & equivalence theorems", "Refinement"),
        ):
            items: list[dict[str, Any]] = []
            already_shown: list[tuple[dict[str, Any], str]] = []
            role_seen: set[str] = set()
            for d in roles.get(role, []):
                nm = d["name"]
                if nm in role_seen:
                    continue
                role_seen.add(nm)
                if nm not in seen_card_decls:
                    seen_card_decls.add(nm)
                    decl_first_role[nm] = short_role
                    items.append(d)
                elif role == "refinement":
                    already_shown.append((d, decl_first_role.get(nm, "above")))
            role_items[role] = items + [d for d, _ in already_shown]
            folds_parts.append(
                _render_role_fold(
                    role,
                    label,
                    items,
                    ctx,
                    alignments,
                    aid,
                    current_req=rid,
                    ref_info_map=ref_info_map if role == "refinement" else None,
                    already_shown=already_shown if role == "refinement" else None,
                )
            )

        # 2. Witness fold: R3b paired positive (Acceptance ✓) & negative (Minimal violation ✗) + @[oasis witness]
        pos_wits = [d for d in (r.get("positive_witnesses") or []) if isinstance(d, dict) and d.get("name")]
        neg_wits = [d for d in (r.get("negative_witnesses") or []) if isinstance(d, dict) and d.get("name")]
        role_wits = [d for d in (roles.get("witness") or []) if isinstance(d, dict) and d.get("name")]
        if pos_wits or neg_wits:
            pos_new: list[dict[str, Any]] = []
            pos_xref: list[tuple[dict[str, Any], str]] = []
            neg_new: list[dict[str, Any]] = []
            neg_xref: list[tuple[dict[str, Any], str]] = []
            other_wits: list[dict[str, Any]] = []
            grouped_seen: set[str] = set()
            for d in pos_wits:
                nm = d["name"]
                if nm in grouped_seen:
                    continue
                grouped_seen.add(nm)
                if nm in seen_card_decls:
                    pos_xref.append((d, decl_first_role.get(nm, "above")))
                else:
                    seen_card_decls.add(nm)
                    decl_first_role[nm] = "Acceptance witness"
                    pos_new.append(d)
            for d in neg_wits:
                nm = d["name"]
                if nm in grouped_seen:
                    continue
                grouped_seen.add(nm)
                if nm in seen_card_decls:
                    neg_xref.append((d, decl_first_role.get(nm, "above")))
                else:
                    seen_card_decls.add(nm)
                    decl_first_role[nm] = "Minimal violation witness"
                    neg_new.append(d)
            for d in role_wits:
                nm = d["name"]
                if nm in grouped_seen or nm in seen_card_decls:
                    continue
                grouped_seen.add(nm)
                seen_card_decls.add(nm)
                decl_first_role[nm] = "Witness"
                other_wits.append(d)
            wit_total = len(pos_new) + len(pos_xref) + len(neg_new) + len(neg_xref) + len(other_wits)
            role_items["witness"] = pos_new + neg_new + other_wits
            if wit_total > 0:
                wit_body = (
                    _render_witness_group_html("wit-pos", "accept", "Acceptance ✓", pos_new, pos_xref, ctx, alignments, rid)
                    + _render_witness_group_html("wit-neg", "reject", "Minimal violation ✗", neg_new, neg_xref, ctx, alignments, rid)
                    + _render_witness_group_html("wit-other", "", "Additional witnesses", other_wits, [], ctx, alignments, rid)
                )
                folds_parts.append(
                    f'<details class="role-fold role-witness" id="{esc(aid)}-role-witness">'
                    f'<summary>Examples &amp; witnesses <span class="count">{wit_total}</span></summary>'
                    f'<div class="fold-body">{wit_body}</div></details>'
                )
        else:
            w_items: list[dict[str, Any]] = []
            for d in role_wits:
                if d["name"] not in seen_card_decls:
                    seen_card_decls.add(d["name"])
                    decl_first_role[d["name"]] = "Witness"
                    w_items.append(d)
            role_items["witness"] = w_items
            wit_total = len(w_items)
            folds_parts.append(
                _render_role_fold("witness", "Examples & witnesses", w_items, ctx, alignments, aid, current_req=rid, tables_first=True)
            )

        # 3. Write confinement fold (R3b write-prohibition obligation)
        wc_thms = [d for d in (r.get("write_confinement_theorems") or []) if isinstance(d, dict) and d.get("name")]
        wc_new: list[dict[str, Any]] = []
        wc_xref: list[tuple[dict[str, Any], str]] = []
        wc_seen: set[str] = set()
        for d in wc_thms:
            nm = d["name"]
            if nm in wc_seen:
                continue
            wc_seen.add(nm)
            if nm in seen_card_decls:
                wc_xref.append((d, decl_first_role.get(nm, "above")))
            else:
                seen_card_decls.add(nm)
                decl_first_role[nm] = "Write confinement"
                wc_new.append(d)
        n_wc = len(wc_new) + len(wc_xref)
        if n_wc > 0:
            wc_obl = str(r.get("write_confinement_obligation") or "").strip()
            obl_badge = f' <span class="badge">{esc(wc_obl)}</span>' if wc_obl else ""
            wc_boxes = "".join(
                _render_decl_box(d, ctx, alignments, role="refinement", current_req=rid, tables_first=True)
                for d in wc_new
            )
            wc_refs = _render_xref_chips(wc_xref, ctx)
            folds_parts.append(
                f'<details class="role-fold role-write_confinement" id="{esc(aid)}-role-write_confinement">'
                f'<summary>Write confinement proofs <span class="count">{n_wc}</span>{obl_badge}</summary>'
                f'<div class="fold-body">{wc_boxes}{wc_refs}</div></details>'
            )

        # 4. Ambiguity fold (tables_first=True)
        amb_items: list[dict[str, Any]] = []
        for d in roles.get("ambiguity", []):
            if d["name"] not in seen_card_decls:
                seen_card_decls.add(d["name"])
                decl_first_role[d["name"]] = "Spec ambiguity"
                amb_items.append(d)
        role_items["ambiguity"] = amb_items
        folds_parts.append(
            _render_role_fold(
                "ambiguity",
                "Spec ambiguities & counterexamples",
                amb_items,
                ctx,
                alignments,
                aid,
                current_req=rid,
                tables_first=True,
            )
        )

        folds_html = "".join(folds_parts)
        names = seen_card_decls | {d["name"] for decls in roles.values() for d in decls}
        n_vecs = sum(len(s.get("vectors") or []) for nm in names for s in (ctx.vectors.get(nm) or []))
        policy_html = render_matching_policy_matrices(names, ctx)
        raw_summary = (r.get("summary") or "").strip()
        summary_html = (
            f'<div class="req-summary"><strong>Note:</strong> {render_prose(raw_summary)}</div>'
            if raw_summary
            else ""
        )
        lean_pane_inner = (
            f'<div class="pane-label">Lean 4 specification</div>'
            f'{clauses_html}'
            f'<div class="role-primary" id="{esc(aid)}-def">{primary_html}</div>'
            f"{policy_html}"
            f"{render_assurance_strip(r, aid, role_items=role_items, ctx=ctx, n_wit_override=wit_total, n_wc=n_wc, n_vecs=n_vecs)}"
            f"{folds_html}"
        )
    else:
        label = "Why this is a tracked gap" if disp == "gap" else "Why this is out of scope"
        summary_html = ""
        lean_pane_inner = (
            f'<div class="pane-label">{esc(label)}</div>'
            f'<div class="rationale-box">{render_prose(r.get("rationale", ""))}</div>'
        )

    linked_flows = ctx.req_flows.get(rid, [])
    flow_chips_html = "".join(
        f'<a class="flow-chip badge kind-{esc(f["kind"])}" href="#{esc(_flow_anchor_id(f["id"]))}" '
        f'title="{esc(f["title"])}">{esc(f["id"])}</a>'
        for f in linked_flows
    )
    sibling_reqs: list[dict[str, Any]] = []
    seen_sib: set[str] = {rid}
    for s in r.get("sentences") or []:
        for sib in ctx.sent_reqs.get(str(s.get("id") or ""), []):
            sib_id = str(sib.get("id") or "")
            if sib_id and sib_id not in seen_sib:
                seen_sib.add(sib_id)
                sibling_reqs.append(sib)
    sibling_chips_html = "".join(
        f'<a class="badge disp-{esc(sib["disposition"])}" href="#{esc(_anchor_id(sib["id"]))}" '
        f'title="{esc(sib["id"])}: {esc(sib["actor"])} / {esc(sib["modality"])} ({esc(sib["disposition"])})">'
        f'{esc(sib["id"])} ({esc(sib["modality"])})</a>'
        for sib in sibling_reqs
    )
    siblings_html = (
        f'<div class="card-crosslinks"><span class="lbl">Shared sentence</span>{sibling_chips_html}</div>'
        if sibling_chips_html
        else ""
    )
    crosslinks_html = (
        siblings_html
        + (
            f'<div class="card-crosslinks"><span class="lbl">Walkthroughs</span>{flow_chips_html}</div>'
            if flow_chips_html
            else ""
        )
    )

    domain = _item_domain(r)
    layer = _item_layer(r)
    if book is not None:
        book_attrs = book.req_attrs(rid)
    else:
        book_attrs = _fallback_item_book_attrs(
            [str(r.get("primary_section") or "")]
            + [str(s.get("section_label") or "") for s in (r.get("sentences") or [])]
        )
    return (
        f'<article class="req-card" id="{esc(aid)}" data-disp="{esc(disp)}" data-actor="{esc(r["actor"])}" '
        f'data-modality="{esc(r["modality"])}" '
        f'data-domain="{esc(domain)}" data-layer="{esc(layer)}" data-gate="{esc(gate)}" data-req="{esc(rid)}"{book_attrs}>'
        f'<div class="req-head">'
        f'<div class="req-title-wrap"><h2 class="req-title">{render_prose(r["title"])}</h2></div>'
        f"{struct_line}"
        f"</div>"
        f'<div class="side-by-side">'
        f'<div class="pane oasis-pane"><div class="oasis-sticky">'
        f'<div class="pane-label">OASIS VIRTIO 1.4 text ({len(r["sentences"])})</div>'
        f"{sent_blocks_html}"
        f"{summary_html}{crosslinks_html}"
        f"</div></div>"
        f'<div class="pane lean-pane">{lean_pane_inner}</div>'
        f"</div>"
        f"</article>"
    )


def _flow_rows(f: dict[str, Any], ctx: RenderCtx) -> list[dict[str, Any]]:
    """Lay a walkthrough out as rows: `{"section": (label, title), "units": [(unit, its
    alignments), ...], "groups": [excerpt blocks]}`.

    A row normally holds one OASIS unit and the Lean excerpt(s) it is aligned with. Units that
    follow each other inside one OASIS section and whose excerpts are the same block of one
    declaration (see `_merge_blocks`) share a row, so that the Lean lines of, say, one loop
    body appear once next to all the steps they implement; unaligned units between two such
    units stay in that row. Every unit of the flow appears in exactly one row, in OASIS order.
    """
    alignments: list[dict[str, Any]] = f.get("alignment") if isinstance(f.get("alignment"), list) else []
    by_sid: dict[str, list[dict[str, Any]]] = {}
    for a in alignments:
        by_sid.setdefault(str(a.get("sentence_id")), []).append(a)
    units: list[dict[str, Any]] = list(f.get("sentences") or [])
    unit_aligns = [by_sid.get(u["id"], []) for u in units]
    unit_blocks = [_owner_blocks(al, f, ctx) for al in unit_aligns]

    rows: list[dict[str, Any]] = []
    i = 0
    n = len(units)
    while i < n:
        sec = (units[i]["section_label"], units[i]["section_title"])
        groups = _merge_blocks(unit_blocks[i])
        last = i
        if groups:
            j = i + 1
            while j < n and (units[j]["section_label"], units[j]["section_title"]) == sec:
                blocks_j = unit_blocks[j]
                if blocks_j:
                    if not all(any(_blocks_mergeable(g, b) for g in groups) for b in blocks_j):
                        break
                    groups = _merge_blocks(groups + blocks_j)
                    last = j
                j += 1
        rows.append({"section": sec, "units": list(zip(units[i : last + 1], unit_aligns[i : last + 1])), "groups": groups})
        i = last + 1
    return rows


def _unit_status_html(
    status: dict[str, Any] | None,
    f: dict[str, Any],
    ctx: RenderCtx,
    *,
    with_by_markers: bool = True,
) -> str:
    """Status line under a walkthrough unit: why it has no Lean excerpt of its own (stated
    reason) and which normative requirement owns the sentence, with that requirement's
    disposition. Empty when neither applies.
    `with_by_markers` shows the card markers of the unit named by `subsumed … by`; it is off
    where those markers are not on screen (Full OASIS Text)."""
    if not status:
        return ""
    parts: list[str] = []
    un = status.get("unaligned")
    if isinstance(un, dict) and un.get("status") in UNALIGNED_STATUS_META:
        lbl, tip = UNALIGNED_STATUS_META[un["status"]]
        parts.append(f'<span class="st-badge st-{esc(un["status"])}" title="{esc(tip)}">{esc(lbl)}</span>')
        if un.get("by") and with_by_markers:
            by_marks = sorted(
                int(a["marker"])
                for a in (f.get("alignment") or [])
                if a.get("sentence_id") == un["by"] and isinstance(a.get("marker"), int)
            )
            parts.append(
                '<span class="st-by">by '
                + "".join(
                    f'<button class="align-badge" type="button" data-align-id="{m}" '
                    f'title="aligned unit that covers this text">{marker_glyph(m)}</button>'
                    for m in by_marks
                )
                + "</span>"
            )
        if un.get("note"):
            parts.append(f'<span class="st-note">{render_prose(str(un["note"]))}</span>')
    chips = "".join(
        f'{ctx.req_chips([(rid, "")])}<span class="st-disp">{esc(ctx.reqs_by_id[rid]["disposition"])}</span>'
        for rid in status.get("requirements") or []
        if rid in ctx.reqs_by_id
    )
    if chips:
        parts.append(f'<span class="st-req"><span class="st-lbl">normative clause</span>{chips}</span>')
    return f'<div class="unit-status">{"".join(parts)}</div>' if parts else ""


def _render_flow_unit(
    u: dict[str, Any],
    aligns: list[dict[str, Any]],
    status: dict[str, Any] | None,
    f: dict[str, Any],
    ctx: RenderCtx,
    prev_ctx: str | None,
) -> str:
    cur_ctx = u.get("context") or None
    ordinals = [str(x) for x in ctx.sentences_ordinals.get(u["id"], [])]
    show_ctx = bool(cur_ctx and cur_ctx != prev_ctx)
    # `5.` `(a)`: the outer label belongs to the lead-in shown as context, the inner one to this unit.
    split_ord = show_ctx and len(ordinals) > 1
    ctx_ord = " ".join(ordinals[:-1]) if split_ord else ""
    unit_ord = ordinals[-1] if split_ord else " ".join(ordinals)
    ctx_html = (
        '<div class="oasis-ctx">'
        + (f'<span class="oasis-ord">{esc(ctx_ord)}</span> ' if ctx_ord else "")
        + f"{esc(cur_ctx)}</div>"
        if show_ctx
        else ""
    )
    al = [a for a in aligns if isinstance(a.get("marker"), int)]
    markers = [int(a["marker"]) for a in al]
    badge_html = "".join(
        f'<button class="align-badge" type="button" data-align-id="{m}" title="{esc(_align_title(a))}">{marker_glyph(m)}</button>'
        for a, m in zip(al, markers)
    )
    ids_attr = f' data-align-ids="{" ".join(str(m) for m in markers)}"' if markers else ""
    span_marks = [(a.get("oasis_span"), int(a["marker"])) for a in al if a.get("oasis_span")]
    state = str((status or {}).get("state") or ("aligned" if markers else ""))
    state_attr = f' data-state="{esc(state)}"' if state else ""
    kind_tag = "normative" if u.get("required") else u.get("unit_kind", "prose")
    ord_html = f'<span class="oasis-ord">{esc(unit_ord)}</span> ' if unit_ord else ""
    return (
        f'<div class="oasis-unit flow-unit"{ids_attr}{state_attr} data-sid="{esc(u["id"])}">'
        f"{ctx_html}"
        f'<div class="flow-unit-main">'
        f'<div class="oasis-text">{ord_html}'
        f'{render_oasis_unit_text(u, ctx.sentences_display.get(u["id"]), span_marks)}</div>'
        f'<div class="flow-unit-meta">'
        + (f'<span class="align-badges">{badge_html}</span>' if badge_html else "")
        + f'<a class="sid" href="#{esc(_sent_anchor(u["id"]))}" '
        f'title="{esc(kind_tag)} · {esc(u["id"])} — open in Verbatim OASIS">¶</a>'
        f"</div></div>"
        f"{_unit_status_html(status, f, ctx)}"
        f"</div>"
    )


def _flow_coverage_html(f: dict[str, Any]) -> str:
    cov = f.get("coverage")
    if not isinstance(cov, dict) or not cov.get("units"):
        return ""
    items = [
        ("aligned", "aligned", "units with at least one Lean excerpt"),
        ("requirement", "normative clause", "unaligned units that are sentences of a normative requirement"),
        ("declared", "stated reason", "unaligned units with a stated reason (narrative, not modelled, subsumed)"),
    ]
    chips = "".join(
        f'<button type="button" class="cov-chip cov-{key}" data-flow-row-filter="{key}" aria-pressed="false" '
        f'title="{esc(tip)} — click to filter rows"><strong>{int(cov.get(key, 0))}</strong> {esc(lbl)}</button>'
        for key, lbl, tip in items
        if int(cov.get(key, 0)) or key == "aligned"
    )
    return (
        f'<div class="flow-coverage" role="group" aria-label="Filter walkthrough rows by coverage class" '
        f'title="Every unit of this walkthrough is aligned, a normative clause, or has a stated reason">'
        f'<span class="cov-total">{int(cov["units"])} OASIS units</span>{chips}</div>'
    )


def _flow_state_map_html(f: dict[str, Any], ctx: RenderCtx) -> str:
    sm = f.get("state_map")
    if not isinstance(sm, list) or not sm:
        return ""
    rows: list[str] = []
    for e in sm:
        lean = str(e.get("lean") or "")
        short = lean.removeprefix("LeanVirtio.")
        lean_html = (
            f'<span class="lk-sym" data-sym="{esc(lean)}">{esc(short)}</span>' if lean in ctx.symbol_index else esc(short)
        )
        note = f'{render_prose(str(e["note"]))}' if e.get("note") else ""
        rows.append(
            f'<tr><td><code class="oasis-term">{esc(str(e.get("oasis_term") or ""))}</code></td>'
            f"<td><code>{lean_html}</code></td><td>{note}</td></tr>"
        )
    open_attr = " open" if len(rows) <= 3 else ""
    preview_html = ""
    if len(rows) > 3:
        first_terms = [str(e.get("oasis_term") or "") for e in sm[:3] if e.get("oasis_term")]
        suffix = f", +{len(rows) - 3} more" if len(rows) > 3 else ""
        preview_html = f' <span class="state-map-preview">{esc(", ".join(first_terms) + suffix)}</span>'
    return (
        f'<details class="state-map"{open_attr}><summary>State correspondence '
        f'<span class="count">{len(rows)}</span>'
        f"{preview_html}</summary>"
        '<div class="table-scroll"><table class="example-table state-map-table"><thead><tr><th>OASIS term</th><th>Lean state</th><th>note</th></tr></thead>'
        f'<tbody>{"".join(rows)}</tbody></table></div></details>'
    )


def _flow_section_slug(sec_lbl: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", str(sec_lbl).lstrip("§").lower()).strip("-") or "sec"


def render_flow_card(
    f: dict[str, Any], ctx: RenderCtx | None = None, *, book: BookModel | None = None
) -> str:
    """Walkthrough card. An algorithm is reviewed step by step, so the card is a list of rows
    (`_flow_rows`): each OASIS unit sits beside the Lean lines it is aligned with, or beside
    nothing with the reason stated under the unit. The supporting evidence (theorems, execution
    traces, defect counterexamples) and the complete declarations follow the rows full-width."""
    ctx = ctx or RenderCtx({})
    fid = f["id"]
    kind = f["kind"]
    actor = f["actor"]
    domain = _item_domain(f)
    layer = _item_layer(f)
    aid = _flow_anchor_id(fid)
    alignments: list[dict[str, Any]] = f.get("alignment") if isinstance(f.get("alignment"), list) else []
    roles = f.get("roles") or {}
    has_defects = "1" if roles.get("ambiguity") else "0"
    defect_names = frozenset(d["name"] for d in roles.get("ambiguity") or [])
    unit_status: dict[str, Any] = f.get("unit_status") if isinstance(f.get("unit_status"), dict) else {}

    secs = f.get("sections") or ([f["primary_section"]] if f.get("primary_section") else [])
    sec_str = " · ".join(secs[:4]) + (f" (+{len(secs) - 4})" if len(secs) > 4 else "")
    meta_items: list[str] = [
        f'<span class="fld section" title="OASIS sections">{esc(sec_str)}</span>',
        f'<span class="fld actor" title="perspective">{esc(actor)}</span>',
        f'<span class="fld modality" title="walkthrough kind">{esc(kind.upper())}</span>',
    ]
    n_defects = len(roles.get("ambiguity") or [])
    if n_defects:
        d_word = "defect" if n_defects == 1 else "defects"
        meta_items.append(
            f'<a class="badge amb" href="#{esc(aid)}-role-ambiguity" title="Formal counterexamples to OASIS walkthrough prose/code">'
            f'⚠ {n_defects} OASIS {d_word}</a>'
        )
    struct_line = (
        '<div class="req-struct">'
        + '<span class="sep">·</span>'.join(meta_items)
        + f'<span class="req-struct-end"><a class="req-id" href="#{esc(aid)}">{esc(fid)}</a>'
        + f'<span class="badge kind-{esc(kind)}">{esc(kind)}</span></span>'
        + "</div>"
    )

    on_card = _card_decl_names(f)
    rows_html: list[str] = []
    flow_sec_anchors: list[tuple[str, str, str]] = []  # (id, label, title)
    seen_flow_sec_ids: set[str] = set()
    prev_sec: tuple[str, str] | None = None
    prev_ctx: str | None = None
    for row in _flow_rows(f, ctx):
        if row["section"] != prev_sec:
            prev_sec = row["section"]
            prev_ctx = None
            sec_lbl, sec_title = row["section"]
            slug = _flow_section_slug(sec_lbl)
            base_sec_id = f"{aid}-sec-{slug}"
            fsec_id = base_sec_id
            n_dup = 2
            while fsec_id in seen_flow_sec_ids:
                fsec_id = f"{base_sec_id}-{n_dup}"
                n_dup += 1
            seen_flow_sec_ids.add(fsec_id)
            flow_sec_anchors.append((fsec_id, sec_lbl, sec_title))
            rows_html.append(
                f'<div class="flow-sec" id="{esc(fsec_id)}">'
                f'<span class="flow-sec-main"><span class="flow-sec-label">{esc(sec_lbl)}</span> '
                f'{esc(sec_title)}</span>'
                f'<a class="flow-top-link" href="#{esc(aid)}" title="Jump to top of walkthrough card">↑ Card top</a>'
                f"</div>"
            )
        units_html: list[str] = []
        row_states: set[str] = set()
        for u, u_aligns in row["units"]:
            st_obj = unit_status.get(u["id"])
            st_val = str((st_obj or {}).get("state") or ("aligned" if u_aligns else ""))
            if st_val:
                row_states.add(st_val)
            units_html.append(_render_flow_unit(u, u_aligns, st_obj, f, ctx, prev_ctx))
            prev_ctx = u.get("context") or None
        groups_html = "".join(
            _render_clause_group(
                g,
                ctx,
                defect_names,
                jump=g["host"]["name"] in on_card,
                collapse_long_decl=g["host"]["name"] in on_card,
            )
            for g in row["groups"]
        )
        row_cls = "flow-row" + ("" if groups_html else " no-lean")
        states_attr = f' data-row-states="{esc(" ".join(sorted(row_states)))}"' if row_states else ""
        lean_cell = (
            f'<div class="flow-row-lean aligned-clauses">{groups_html}</div>'
            if groups_html
            else '<div class="flow-row-lean flow-nolean" aria-hidden="true"></div>'
        )
        rows_html.append(
            f'<div class="{row_cls}"{states_attr}>'
            f'<div class="flow-row-oasis oasis-pane"><div class="flow-sticky">{"".join(units_html)}</div></div>'
            f"{lean_cell}"
            f"</div>"
        )

    flow_jumps_html = ""
    if len(flow_sec_anchors) >= 2:
        jump_links = "".join(
            f'<a class="flow-jump-chip" href="#{esc(sid)}" title="{esc(stitle)}">{esc(slbl)}</a>'
            for sid, slbl, stitle in flow_sec_anchors
        )
        flow_jumps_html = f'<div class="flow-jumps" aria-label="Sections in this walkthrough"><span class="lbl">Sections</span>{jump_links}</div>'

    primary_defs: list[dict[str, Any]] = []
    seen_card_decls: set[str] = set()
    for d in roles.get("definition", []):
        if d["name"] not in seen_card_decls:
            seen_card_decls.add(d["name"])
            primary_defs.append(d)
    primary_html = "".join(
        _render_decl_box(
            d,
            ctx,
            alignments,
            role="definition",
            show_formalizes=True,
            current_flow=fid,
            line_notes=True,
        )
        for d in primary_defs
    )
    role_items: dict[str, list[dict[str, Any]]] = {}
    folds_parts: list[str] = []
    for role, label in FLOW_ROLE_FOLDS:
        items: list[dict[str, Any]] = []
        for d in roles.get(role, []):
            if d["name"] not in seen_card_decls:
                seen_card_decls.add(d["name"])
                items.append(d)
        role_items[role] = items
        folds_parts.append(_render_role_fold(role, label, items, ctx, alignments, aid, tables_first=True))
    folds_html = "".join(folds_parts)

    n_def = len(primary_defs)
    n_ref = len(role_items.get("refinement", []))
    n_wit = len(role_items.get("witness", []))
    n_amb = len(role_items.get("ambiguity", []))
    has_iff = bool(f.get("has_iff")) or any(d.get("shape") == "iff" for d in role_items.get("refinement", []))
    pills: list[str] = []
    if n_def:
        pills.append(f'<a class="ev-pill def" href="#{esc(aid)}-def">transitions <span class="count">{n_def}</span></a>')
    if n_ref:
        cls = "iff" if has_iff else "non-iff"
        lbl = "⇔ round-trip &amp; equivalence" if has_iff else "→ round-trip &amp; soundness"
        pills.append(f'<a class="ev-pill {cls}" href="#{esc(aid)}-role-refinement">{lbl} <span class="count">{n_ref}</span></a>')
    if n_wit:
        pills.append(f'<a class="ev-pill wit" href="#{esc(aid)}-role-witness">execution trace ✓ <span class="count">{n_wit}</span></a>')
    if n_amb:
        pills.append(f'<a class="ev-pill amb" href="#{esc(aid)}-role-ambiguity">OASIS defects ⚠ <span class="count">{n_amb}</span></a>')
    state = ("iff" if has_iff else "def") + (" witnessed" if (n_wit or n_ref) else "")
    assurance_html = f'<div class="assurance flow-assurance" data-state="{state}">{"".join(pills)}</div>'

    raw_summary = (f.get("summary") or "").strip()
    summary_html = (
        f'<div class="req-summary"><strong>Note:</strong> {render_prose(raw_summary)}</div>'
        if raw_summary
        else ""
    )
    req_chips_html = ctx.req_chips([(rid, "") for rid in (f.get("related_requirements") or [])])
    crosslinks_html = (
        f'<div class="card-crosslinks"><span class="lbl">Normative clauses</span>{req_chips_html}</div>'
        if req_chips_html
        else ""
    )
    rel_flow_chips = "".join(
        f'<a class="flow-chip badge kind-{esc(ctx.flows_by_id[rfid]["kind"])}" '
        f'href="#{esc(_flow_anchor_id(rfid))}" title="{esc(ctx.flows_by_id[rfid]["title"])}">{esc(rfid)}</a>'
        for rfid in (f.get("related_flows") or [])
        if rfid != fid and rfid in ctx.flows_by_id
    )
    related_flows_html = (
        f'<div class="card-crosslinks"><span class="lbl">Coupled walkthroughs</span>{rel_flow_chips}</div>'
        if rel_flow_chips
        else ""
    )
    n_units = len(f.get("sentences") or [])
    if book is not None:
        book_attrs = book.flow_attrs(fid)
    else:
        book_attrs = _fallback_item_book_attrs(
            [str(f.get("primary_section") or "")]
            + [str(s) for s in (f.get("sections") or [])]
            + [str(u.get("section_label") or "") for u in (f.get("sentences") or [])]
        )

    return (
        f'<article class="flow-card" id="{esc(aid)}" data-kind="{esc(kind)}" data-actor="{esc(actor)}" '
        f'data-domain="{esc(domain)}" data-layer="{esc(layer)}" data-defects="{has_defects}" data-flow="{esc(fid)}"{book_attrs}>'
        f'<div class="req-head">'
        f'<div class="req-title-wrap"><h2 class="req-title">{render_prose(f["title"])}</h2></div>'
        f"{struct_line}"
        f"</div>"
        f'<div class="flow-intro">'
        f"{_flow_coverage_html(f)}{assurance_html}{flow_jumps_html}{_flow_state_map_html(f, ctx)}"
        f"</div>"
        f'<div class="flow-rows">'
        f'<div class="flow-cols"><div class="pane-label">OASIS VIRTIO 1.4 prose &amp; walkthrough ({n_units})</div>'
        f'<div class="pane-label">Lean 4 lines aligned with each unit</div></div>'
        f'{"".join(rows_html)}'
        f"</div>"
        f'<div class="flow-evidence lean-pane">'
        f"{summary_html}{crosslinks_html}{related_flows_html}"
        f'<div class="pane-label">Evidence &amp; complete declarations</div>'
        f"{folds_html}"
        f'<div class="role-primary flow-primary" id="{esc(aid)}-def">'
        f'<div class="pane-sublabel">Bound operational definitions &amp; state structures ({n_def})</div>'
        f"{primary_html}</div>"
        f"</div>"
        f"</article>"
    )


def render_flows_view(
    trace: dict[str, Any], ctx: RenderCtx | None = None, *, book: BookModel | None = None
) -> tuple[str, str]:
    ctx = ctx or RenderCtx(trace)
    if not ctx.flows:
        toc = '<div class="toc-group-title">Walkthroughs (0)</div>'
        body = '<div class="sec-block"><p class="amb-summary">No protocol or algorithm walkthroughs in this trace payload.</p></div>'
        return toc, body
    toc_entries: list[tuple[str, str, str]] = []
    cards_html: list[str] = []
    for f in ctx.flows:
        cards_html.append(render_flow_card(f, ctx, book=book))
        aid = _flow_anchor_id(f["id"])
        kind = f["kind"]
        dom = _item_domain(f)
        layer = _item_layer(f)
        item = (
            f'<li><a href="#{esc(aid)}" title="{esc(f["id"])} ({esc(kind)})">'
            f'<span class="dot walkthrough-{esc(kind)}" aria-hidden="true"></span>'
            f'<span class="toc-text"><span class="toc-title">'
            f'<span class="toc-sec">{esc(f.get("primary_section", ""))}</span> {render_prose(f["title"])}</span></span>'
            f"</a></li>"
        )
        toc_entries.append((layer, dom, item))
    toc_html = _render_domain_toc(toc_entries, is_flow=True)
    return toc_html, "".join(cards_html)


def _align_title(a: dict[str, Any]) -> str:
    target = a.get("decl") or ""
    where = f" in {a['in_decl']}" if a.get("in_decl") else ""
    persp = f" [{PERSPECTIVE_META[a['perspective']][0]}]" if a.get("perspective") in PERSPECTIVE_META else ""
    pol = f" ({a['polarity']})" if a.get("polarity") else ""
    note = f" — {a['note']}" if a.get("note") else ""
    # Validator messages number alignments by their position in the requirements ledger.
    pos = f" · requirements ledger alignment #{a['toml_index']}" if a.get("toml_index") not in (None, a.get("marker")) else ""
    return f"{target}{where}{persp}{pol}{note}{pos}"


# ---------------------------------------------------------------------------
# Verbatim OASIS Text view, Ambiguities view
# ---------------------------------------------------------------------------


def _ambiguity_linked_flows(amb_id: str, amb: dict[str, Any], ctx: RenderCtx) -> list[dict[str, Any]]:
    seen: set[str] = set()
    out: list[dict[str, Any]] = []
    for fid in amb.get("linked_flows") or []:
        f = ctx.flows_by_id.get(str(fid))
        if f and f["id"] not in seen:
            seen.add(f["id"])
            out.append(f)
    for f in ctx.flows:
        if amb_id in (f.get("ambiguity_ids") or []) and f["id"] not in seen:
            seen.add(f["id"])
            out.append(f)
    return out


def _collect_walkthrough_defects(ctx: RenderCtx) -> list[dict[str, Any]]:
    """Collect unique Walkthrough `roles.ambiguity` (`⚠ OASIS defect`) counterexample theorems
    in walkthrough order, along with their originating walkthrough(s), aligned rows, and filter metadata."""
    by_name: dict[str, dict[str, Any]] = {}
    ordered: list[dict[str, Any]] = []
    seen_anchors: set[str] = set()

    for f in ctx.flows:
        fid = f["id"]
        sent_by_id = {u["id"]: u for u in (f.get("sentences") or []) if isinstance(u, dict) and u.get("id")}
        aligns = [a for a in (f.get("alignment") or []) if isinstance(a, dict)]
        f_dom = _item_domain(f)
        f_layer = _item_layer(f)
        for d in (f.get("roles") or {}).get("ambiguity") or []:
            if not isinstance(d, dict) or not d.get("name"):
                continue
            dname = d["name"]
            matched_aligns = [a for a in aligns if a.get("decl") == dname or a.get("in_decl") == dname]
            occ_sents: list[dict[str, Any]] = []
            seen_sids: set[str] = set()
            for a in matched_aligns:
                sid = str(a.get("sentence_id") or "")
                if sid and sid not in seen_sids and sid in sent_by_id:
                    seen_sids.add(sid)
                    occ_sents.append(sent_by_id[sid])

            entry = by_name.get(dname)
            if entry is None:
                short = str(d.get("user_name") or dname).rsplit(".", 1)[-1]
                slug = re.sub(r"[^a-z0-9]+", "-", short.lower()).strip("-") or "defect"
                base_aid = f"amb-defect-{slug}"
                aid = base_aid
                idx = 2
                while aid in seen_anchors:
                    aid = f"{base_aid}-{idx}"
                    idx += 1
                seen_anchors.add(aid)
                entry = {
                    "anchor": aid,
                    "decl": d,
                    "short_name": short,
                    "occurrences": [],
                    "sections": [],
                    "sec_groups": [],
                    "domains": set(),
                    "layers": set(),
                }
                by_name[dname] = entry
                ordered.append(entry)

            entry["occurrences"].append({"flow": f, "aligns": matched_aligns, "sentences": occ_sents})
            if f_dom:
                entry["domains"].add(f_dom)
            if f_layer:
                entry["layers"].add(f_layer)
            sec_labels = [str(u.get("section_label") or "") for u in occ_sents if u.get("section_label")]
            if not sec_labels:
                sec_labels = [str(s) for s in (f.get("sections") or ([f["primary_section"]] if f.get("primary_section") else []))]
            for sl in sec_labels:
                if sl and sl not in entry["sections"]:
                    entry["sections"].append(sl)
                gk, _gl = _oasis_section_group({"number": sl, "label": sl})
                if gk and gk not in entry["sec_groups"]:
                    entry["sec_groups"].append(gk)
                for sd in _section_label_to_domains(sl):
                    entry["domains"].add(sd)
                    entry["layers"].add(_domain_layer(sd))

    for entry in ordered:
        doms = sorted(entry["domains"] or {"other"}, key=_domain_sort_key)
        layers = sorted(entry["layers"] or {_domain_layer(d) for d in doms}, key=_layer_sort_key)
        entry["domains"] = doms
        entry["layers"] = layers
    return ordered


def _ambiguity_meta(
    amb_id: str,
    amb: dict[str, Any],
    reqs_by_id: dict[str, dict[str, Any]],
    ctx: RenderCtx,
) -> tuple[list[str], list[str], list[str]]:
    """Return `(domains, layers, sec_groups)` for one ambiguity entry."""
    doms: set[str] = set()
    if isinstance(amb.get("domain"), str) and amb["domain"].strip():
        doms.add(amb["domain"].strip())
    for d in amb.get("domains") or []:
        if isinstance(d, str) and d.strip():
            doms.add(d.strip())
    for rid in amb.get("linked_requirements") or []:
        r = reqs_by_id.get(rid)
        if r:
            doms.add(_item_domain(r))
    for f in _ambiguity_linked_flows(amb_id, amb, ctx):
        doms.add(_item_domain(f))
    for sec in amb.get("sections") or []:
        doms.update(_section_label_to_domains(str(sec)))
    if not doms:
        doms.add("other")
    sorted_doms = sorted(doms, key=_domain_sort_key)

    layers_set: set[str] = set()
    if isinstance(amb.get("layer"), str) and amb["layer"].strip():
        layers_set.add(amb["layer"].strip())
    for d in sorted_doms:
        layers_set.add(_domain_layer(d))
    sorted_layers = sorted(layers_set, key=_layer_sort_key)

    sec_grps: list[str] = []
    for sec in amb.get("sections") or []:
        gk, _gl = _oasis_section_group({"number": str(sec), "label": str(sec)})
        if gk not in sec_grps:
            sec_grps.append(gk)
    return sorted_doms, sorted_layers, sec_grps


# ---------------------------------------------------------------------------
# OASIS Spec-Book navigation tree & Book Index
# ---------------------------------------------------------------------------

_BOOK_CHAPTER_TITLES: dict[int, str] = {
    2: "Basic Facilities",
    3: "General Initialization",
    4: "Transport Options",
    5: "Device Types",
    6: "Reserved Feature Bits",
    7: "Conformance",
}

_BOOK_CANONICAL_NODES: dict[str, tuple[str, str]] = {
    "sec-2-1-4": ("§2.1–§2.4, §2.9, §2.11", "Status, Features & Notify"),
    "sec-2-5": ("§2.5", "Device Config Space"),
    "sec-2-6": ("§2.6", "Virtqueues & Bridge"),
    "sec-2-7": ("§2.7", "Split Virtqueues"),
    "sec-2-7-1-4": ("§2.7.1–§2.7.4", "Layout, Endianness & Framing"),
    "sec-2-7-5": ("§2.7.5", "Descriptor Table & Indirect"),
    "sec-2-7-6-8": ("§2.7.6–§2.7.8", "Available, Used & Suppress"),
    "sec-2-7-9-14": ("§2.7.9–§2.7.14", "In-Order, Notify & Operation"),
    "sec-2-8": ("§2.8", "Packed Virtqueues"),
    "sec-2-8-1-4": ("§2.8.1–§2.8.4", "Wrap Counters, Polling & Flags"),
    "sec-2-8-5-9": ("§2.8.5–§2.8.9", "Scatter-Gather, Indirect & In-Order"),
    "sec-2-8-10-14": ("§2.8.10–§2.8.14", "Event Suppress, Layout & Formats"),
    "sec-2-8-15-22": ("§2.8.15–§2.8.22", "Descriptor Rules & Operation"),
    "sec-3": ("§3.1–§3.4", "Initialization, Cleanup & Suspend"),
    "sec-4-1": ("§4.1", "Virtio Over PCI Bus"),
    "sec-4-1-1-3": ("§4.1.1–§4.1.3", "Discovery & Device Layout"),
    "sec-4-1-4": ("§4.1.4", "PCI Capabilities & Common Config"),
    "sec-4-1-5": ("§4.1.5", "PCI Init, MSI-X & Notify"),
    "sec-4-2": ("§4.2", "Virtio Over MMIO"),
    "sec-4-2-1-2": ("§4.2.1–§4.2.2", "Discovery & Register Layout"),
    "sec-4-2-3-5": ("§4.2.3–§4.2.5", "MMIO Init, Notify & Legacy"),
    "sec-6": ("§6", "Reserved Feature Bits"),
    "sec-app-a": ("Appendix A", "virtio-queue.h"),
}

_BOOK_CHILD_ORDER: dict[str, tuple[str, ...]] = {
    "ch-2": ("sec-2-1-4", "sec-2-5", "sec-2-6", "sec-2-7", "sec-2-8"),
    "sec-2-7": ("sec-2-7-1-4", "sec-2-7-5", "sec-2-7-6-8", "sec-2-7-9-14"),
    "sec-2-8": ("sec-2-8-1-4", "sec-2-8-5-9", "sec-2-8-10-14", "sec-2-8-15-22"),
    "ch-3": ("sec-3",),
    "ch-4": ("sec-4-1", "sec-4-2"),
    "sec-4-1": ("sec-4-1-1-3", "sec-4-1-4", "sec-4-1-5"),
    "sec-4-2": ("sec-4-2-1-2", "sec-4-2-3-5"),
    "ch-6": ("sec-6",),
    "ch-app": ("sec-app-a",),
}

_REQ_TITLE_PREFIX_RE = re.compile(
    r"^(?:Driver Requirements|Device Requirements|Legacy Interfaces?|Non-transitional Device[^:]*)\s*:\s*",
    re.I,
)


def _parse_oasis_section(sec_str: Any) -> tuple[str, tuple[Any, ...]]:
    """Parse an OASIS section label/number into `('num', (2, 7, 5))`, `('app', ('a', 'Appendix A'))`, or `('other', ())`."""
    raw = str(sec_str or "").strip().lstrip("§").strip()
    if not raw:
        return ("other", ())
    if raw.lower().startswith("appendix"):
        rest = raw[len("appendix") :].strip()
        slug = re.sub(r"[^a-z0-9]+", "-", rest.lower()).strip("-") or "a"
        label = f"Appendix {rest}" if rest else "Appendix A"
        return ("app", (slug, label))
    m = re.match(r"^(\d+(?:\.\d+)*)", raw)
    if m:
        return ("num", tuple(int(p) for p in m.group(1).split(".")))
    return ("other", ())


def _resolve_section_node_path(
    sec_str: Any,
    *,
    expanded_ch5: set[int] | None = None,
    expanded_other_ch: set[int] | None = None,
    file_name: str = "",
) -> tuple[str, list[str]]:
    """Map an OASIS section number/label deterministically to `(node_id, ancestors_root_to_parent)`."""
    kind, parts = _parse_oasis_section(sec_str)
    if kind == "other" and file_name == "virtio-queue.h":
        return ("sec-app-a", ["ch-app"])
    if kind == "app":
        slug = str(parts[0])
        return (f"sec-app-{slug}", ["ch-app"])
    if kind == "num":
        ch = int(parts[0])
        if ch == 2:
            if len(parts) == 1:
                return ("ch-2", [])
            sub = int(parts[1])
            if sub in (1, 2, 3, 4, 9, 11):
                return ("sec-2-1-4", ["ch-2"])
            if sub == 5:
                return ("sec-2-5", ["ch-2"])
            if sub == 6:
                return ("sec-2-6", ["ch-2"])
            if sub == 7:
                if len(parts) == 2 or int(parts[2]) <= 4:
                    return ("sec-2-7-1-4", ["ch-2", "sec-2-7"])
                if int(parts[2]) == 5:
                    return ("sec-2-7-5", ["ch-2", "sec-2-7"])
                if int(parts[2]) <= 8:
                    return ("sec-2-7-6-8", ["ch-2", "sec-2-7"])
                return ("sec-2-7-9-14", ["ch-2", "sec-2-7"])
            if sub == 8:
                if len(parts) == 2 or int(parts[2]) <= 4:
                    return ("sec-2-8-1-4", ["ch-2", "sec-2-8"])
                if int(parts[2]) <= 9:
                    return ("sec-2-8-5-9", ["ch-2", "sec-2-8"])
                if int(parts[2]) <= 14:
                    return ("sec-2-8-10-14", ["ch-2", "sec-2-8"])
                return ("sec-2-8-15-22", ["ch-2", "sec-2-8"])
            return (f"sec-2-{sub}", ["ch-2"])
        if ch == 3:
            return ("sec-3", ["ch-3"])
        if ch == 4:
            if len(parts) == 1:
                return ("ch-4", [])
            sub = int(parts[1])
            if sub == 1:
                if len(parts) == 2 or int(parts[2]) <= 3:
                    return ("sec-4-1-1-3", ["ch-4", "sec-4-1"])
                if int(parts[2]) == 4:
                    return ("sec-4-1-4", ["ch-4", "sec-4-1"])
                return ("sec-4-1-5", ["ch-4", "sec-4-1"])
            if sub == 2:
                if len(parts) == 2 or int(parts[2]) <= 2:
                    return ("sec-4-2-1-2", ["ch-4", "sec-4-2"])
                return ("sec-4-2-3-5", ["ch-4", "sec-4-2"])
            return (f"sec-4-{sub}", ["ch-4"])
        if ch == 5:
            if len(parts) == 1:
                return ("ch-5", [])
            dev_k = int(parts[1])
            if expanded_ch5 and dev_k in expanded_ch5 and len(parts) >= 3:
                return (f"sec-5-{dev_k}-{int(parts[2])}", ["ch-5", f"sec-5-{dev_k}"])
            return (f"sec-5-{dev_k}", ["ch-5"])
        if ch == 6:
            return ("sec-6", ["ch-6"])
        if expanded_other_ch and ch in expanded_other_ch and len(parts) >= 2:
            return (f"sec-{ch}-{int(parts[1])}", [f"ch-{ch}"])
        return (f"sec-{ch}", [f"ch-{ch}"])
    return ("sec-other", ["ch-other"])


def _dedup_ordered(items: list[str]) -> list[str]:
    out: list[str] = []
    seen: set[str] = set()
    for x in items:
        if x and x not in seen:
            seen.add(x)
            out.append(x)
    return out


def _book_chapter_sort_key(ch_id: str) -> tuple[int, int, str]:
    if ch_id == "ch-app":
        return (1, 0, ch_id)
    if ch_id == "ch-other":
        return (2, 0, ch_id)
    m = re.match(r"^ch-(\d+)$", ch_id)
    if m:
        return (0, int(m.group(1)), ch_id)
    return (2, 1, ch_id)


def _book_child_sort_key(parent_id: str, child_id: str) -> tuple[int, tuple[int, ...], str]:
    canon = _BOOK_CHILD_ORDER.get(parent_id)
    if canon and child_id in canon:
        return (0, (canon.index(child_id),), child_id)
    nums = tuple(int(x) for x in re.findall(r"\d+", child_id))
    return (1, nums, child_id)


def _node_default_tab(counts: dict[str, int]) -> str:
    for tab in ("oasis", "flows", "reqs", "ambs"):
        if int(counts.get(tab, 0)) > 0:
            return tab
    return "oasis"


def _format_node_count_sub(counts: dict[str, int]) -> str:
    bits: list[str] = []
    if counts.get("reqs", 0):
        n = counts["reqs"]
        bits.append(f"{n} req" if n == 1 else f"{n} reqs")
    if counts.get("flows", 0):
        n = counts["flows"]
        bits.append(f"{n} flow" if n == 1 else f"{n} flows")
    if counts.get("ambs", 0):
        bits.append(f'{counts["ambs"]} AMB')
    if not bits and counts.get("oasis", 0):
        n = counts["oasis"]
        bits.append(f"{n} unit" if n == 1 else f"{n} units")
    return " · ".join(bits)


class BookModel:
    """Deterministic OASIS Spec-Book navigation model derived solely from `sentences.json` + `trace.json`."""

    def __init__(
        self,
        *,
        default_node: str,
        chapters: list[str],
        nodes: dict[str, dict[str, Any]],
        order: list[str],
        cmdk_items: list[dict[str, Any]],
        req_nodes: dict[str, tuple[str, list[str]]],
        flow_nodes: dict[str, tuple[str, list[str]]],
        oasis_sec_nodes: dict[str, tuple[str, list[str]]],
        amb_nodes: dict[str, tuple[str, list[str]]],
        defect_nodes: dict[str, tuple[str, list[str]]],
        pm_nodes: list[list[str]],
        wt_defects: list[dict[str, Any]],
        wt_defects_all_nodes: list[str],
    ) -> None:
        self.default_node = default_node
        self.chapters = chapters
        self.nodes = nodes
        self.order = order
        self.cmdk_items = cmdk_items
        self.req_nodes = req_nodes
        self.flow_nodes = flow_nodes
        self.oasis_sec_nodes = oasis_sec_nodes
        self.amb_nodes = amb_nodes
        self.defect_nodes = defect_nodes
        self.pm_nodes = pm_nodes
        self.wt_defects = wt_defects
        self.wt_defects_all_nodes = wt_defects_all_nodes

    @staticmethod
    def format_node_attrs(primary: str, all_nodes: list[str]) -> str:
        ordered = _dedup_ordered(([primary] if primary else []) + list(all_nodes))
        if not ordered:
            return ""
        prim = primary or ordered[0]
        return f' data-book-node="{esc(prim)}" data-book-nodes="{esc(" ".join(ordered))}"'

    def req_attrs(self, req_id: str) -> str:
        pair = self.req_nodes.get(req_id)
        return self.format_node_attrs(pair[0], pair[1]) if pair else ""

    def flow_attrs(self, flow_id: str) -> str:
        pair = self.flow_nodes.get(flow_id)
        return self.format_node_attrs(pair[0], pair[1]) if pair else ""

    def oasis_sec_attrs(self, sec_id: str) -> str:
        pair = self.oasis_sec_nodes.get(sec_id)
        return self.format_node_attrs(pair[0], pair[1]) if pair else ""

    def amb_attrs(self, amb_id: str) -> str:
        pair = self.amb_nodes.get(amb_id)
        return self.format_node_attrs(pair[0], pair[1]) if pair else ""

    def defect_attrs(self, anchor_id: str) -> str:
        pair = self.defect_nodes.get(anchor_id)
        return self.format_node_attrs(pair[0], pair[1]) if pair else ""

    def pm_attrs(self, idx: int) -> str:
        if 0 <= idx < len(self.pm_nodes) and self.pm_nodes[idx]:
            return f' data-book-nodes="{esc(" ".join(self.pm_nodes[idx]))}"'
        return ""

    def wt_defects_intro_attrs(self) -> str:
        if self.wt_defects_all_nodes:
            return f' data-book-nodes="{esc(" ".join(self.wt_defects_all_nodes))}"'
        return ""


def _fallback_item_book_attrs(sec_strs: list[str], *, file_name: str = "") -> str:
    primary = ""
    all_nodes: list[str] = []
    for s in sec_strs:
        if not s:
            continue
        nid, ancs = _resolve_section_node_path(s, file_name=file_name)
        if not primary:
            primary = nid
        all_nodes.append(nid)
        all_nodes.extend(reversed(ancs))
    if not primary:
        primary = "sec-other"
        all_nodes = ["sec-other", "ch-other"]
    return BookModel.format_node_attrs(primary, all_nodes)


def build_book_model(
    sentences_doc: dict[str, Any],
    trace_payload: dict[str, Any],
    ctx: RenderCtx | None = None,
) -> BookModel:
    """Build the full data-driven OASIS Spec-Book B+ tree, counts, pagination, and Cmd+K index."""
    ctx = ctx or RenderCtx(trace_payload)
    sections = list(sentences_doc.get("sections") or [])
    sentences = list(sentences_doc.get("sentences") or [])
    reqs = list(trace_payload.get("requirements") or [])
    flows = list(ctx.flows)
    raw_ambs = trace_payload.get("ambiguities") if isinstance(trace_payload.get("ambiguities"), dict) else {}
    wt_defects = _collect_walkthrough_defects(ctx)

    # Units per (file, section_label).
    units_by_sec_key: dict[tuple[str, str], int] = {}
    for u in sentences:
        key = (str(u.get("file") or ""), str(u.get("section_label") or ""))
        units_by_sec_key[key] = units_by_sec_key.get(key, 0) + 1

    # Pass 1: Collect verbatim OASIS titles from sentences.json & detect Chapter 5 / unknown chapter auto-splits.
    sec_titles_by_num: dict[str, str] = {}
    app_titles_by_slug: dict[str, tuple[str, str]] = {}
    ch5_req_ids: dict[int, set[str]] = {}
    ch5_unit_cnt: dict[int, int] = {}
    ch5_sub_ms: dict[int, set[int]] = {}
    other_ch_req_ids: dict[int, set[str]] = {}
    other_ch_unit_cnt: dict[int, int] = {}
    other_ch_sub_ks: dict[int, set[int]] = {}

    def _note_section_num(sec_str: Any, *, req_id: str | None = None, n_units: int = 0) -> None:
        kind, parts = _parse_oasis_section(sec_str)
        if kind != "num" or not parts:
            return
        ch = int(parts[0])
        if ch == 5 and len(parts) >= 2:
            dev_k = int(parts[1])
            ch5_unit_cnt[dev_k] = ch5_unit_cnt.get(dev_k, 0) + n_units
            ch5_sub_ms.setdefault(dev_k, set())
            if req_id:
                ch5_req_ids.setdefault(dev_k, set()).add(req_id)
            if len(parts) >= 3:
                ch5_sub_ms[dev_k].add(int(parts[2]))
        elif ch not in (2, 3, 4, 5, 6):
            other_ch_unit_cnt[ch] = other_ch_unit_cnt.get(ch, 0) + n_units
            other_ch_sub_ks.setdefault(ch, set())
            if req_id:
                other_ch_req_ids.setdefault(ch, set()).add(req_id)
            if len(parts) >= 2:
                other_ch_sub_ks[ch].add(int(parts[1]))

    for sec in sections:
        raw_num = str(sec.get("number") or sec.get("label") or "").strip().lstrip("§").strip()
        raw_title = str(sec.get("title") or "").strip()
        kind, parts = _parse_oasis_section(raw_num)
        if kind == "num" and raw_title:
            key_num = ".".join(str(p) for p in parts)
            sec_titles_by_num.setdefault(key_num, raw_title)
        elif kind == "app":
            slug, lbl = str(parts[0]), str(parts[1])
            app_titles_by_slug.setdefault(slug, (lbl, raw_title or lbl))
        n_u = units_by_sec_key.get((str(sec.get("file") or ""), str(sec.get("label") or "")), 0)
        _note_section_num(raw_num, n_units=n_u)

    for r in reqs:
        rid = str(r.get("id") or "")
        _note_section_num(r.get("primary_section"), req_id=rid)
        for s in r.get("sentences") or []:
            _note_section_num(s.get("section_label"), req_id=rid)
    for f in flows:
        _note_section_num(f.get("primary_section"))
        for sec in f.get("sections") or []:
            _note_section_num(sec)
        for s in f.get("sentences") or []:
            _note_section_num(s.get("section_label"))
    for amb in raw_ambs.values():
        for sec in amb.get("sections") or []:
            _note_section_num(sec)

    expanded_ch5: set[int] = {
        k
        for k, sub_ms in ch5_sub_ms.items()
        if sub_ms and (len(ch5_req_ids.get(k, ())) >= 10 or ch5_unit_cnt.get(k, 0) >= 25)
    }
    expanded_other_ch: set[int] = {
        ch
        for ch, sub_ks in other_ch_sub_ks.items()
        if sub_ks and (len(other_ch_req_ids.get(ch, ())) >= 10 or other_ch_unit_cnt.get(ch, 0) >= 25)
    }

    def resolve(sec_str: Any, *, file_name: str = "") -> tuple[str, list[str]]:
        return _resolve_section_node_path(
            sec_str,
            expanded_ch5=expanded_ch5,
            expanded_other_ch=expanded_other_ch,
            file_name=file_name,
        )

    # Track parent/children links and per-node OASIS section titles for data-driven summaries.
    parent_of: dict[str, str | None] = {}
    children_of: dict[str, set[str]] = {}
    node_oasis_titles: dict[str, list[str]] = {}

    def register_path(nid: str, ancs: list[str]) -> list[str]:
        chain = list(ancs) + [nid]
        for idx, cur in enumerate(chain):
            par = chain[idx - 1] if idx > 0 else None
            parent_of.setdefault(cur, par)
            children_of.setdefault(cur, set())
            if par is not None:
                children_of.setdefault(par, set()).add(cur)
        return [nid] + list(reversed(ancs))

    # Pass 2: Map all entities to nodes and accumulate exact counts.
    node_counts: dict[str, dict[str, int]] = {}

    def ensure_counts(nid: str) -> dict[str, int]:
        if nid not in node_counts:
            node_counts[nid] = {"reqs": 0, "flows": 0, "oasis": 0, "ambs": 0}
        return node_counts[nid]

    # 2a. OASIS sections (same deterministic anchor sequence as `render_full_oasis_view`).
    seen_sec_ids: set[str] = set()
    oasis_sec_nodes: dict[str, tuple[str, list[str]]] = {}
    oasis_sec_records: list[tuple[str, dict[str, Any], str, int]] = []
    for sec in sections:
        sec_id = _oasis_sec_anchor(sec, seen_sec_ids)
        raw_num = str(sec.get("number") or sec.get("label") or "")
        fname = str(sec.get("file") or "")
        nid, ancs = resolve(raw_num, file_name=fname)
        all_n = register_path(nid, ancs)
        oasis_sec_nodes[sec_id] = (nid, all_n)
        n_u = units_by_sec_key.get((fname, str(sec.get("label") or "")), 0)
        oasis_sec_records.append((sec_id, sec, nid, n_u))
        raw_t = str(sec.get("title") or "").strip()
        clean_t = _REQ_TITLE_PREFIX_RE.sub("", raw_t).strip()
        for x in all_n:
            ensure_counts(x)["oasis"] += n_u
            if clean_t and clean_t not in node_oasis_titles.setdefault(x, []):
                node_oasis_titles[x].append(clean_t)

    # 2b. Requirements.
    req_nodes: dict[str, tuple[str, list[str]]] = {}
    for r in reqs:
        rid = str(r["id"])
        prim_sec = r.get("primary_section") or (
            r["sentences"][0].get("section_label") if r.get("sentences") else ""
        )
        p_nid, p_ancs = resolve(prim_sec)
        all_n = register_path(p_nid, p_ancs)
        for s in r.get("sentences") or []:
            sn, sancs = resolve(s.get("section_label"), file_name=str(s.get("file") or ""))
            all_n.extend(register_path(sn, sancs))
        ordered_n = _dedup_ordered(all_n)
        req_nodes[rid] = (p_nid, ordered_n)
        for x in ordered_n:
            ensure_counts(x)["reqs"] += 1

    # 2c. Walkthrough flows.
    flow_nodes: dict[str, tuple[str, list[str]]] = {}
    for f in flows:
        fid = str(f["id"])
        secs_f = list(f.get("sections") or [])
        prim_sec = f.get("primary_section") or (
            secs_f[0] if secs_f else (f["sentences"][0].get("section_label") if f.get("sentences") else "")
        )
        p_nid, p_ancs = resolve(prim_sec)
        all_n = register_path(p_nid, p_ancs)
        for sec_lbl in secs_f:
            sn, sancs = resolve(sec_lbl)
            all_n.extend(register_path(sn, sancs))
        for s in f.get("sentences") or []:
            sn, sancs = resolve(s.get("section_label"), file_name=str(s.get("file") or ""))
            all_n.extend(register_path(sn, sancs))
        ordered_n = _dedup_ordered(all_n)
        flow_nodes[fid] = (p_nid, ordered_n)
        for x in ordered_n:
            ensure_counts(x)["flows"] += 1

    # 2d. Ambiguities (`AMB-xx`).
    amb_nodes: dict[str, tuple[str, list[str]]] = {}
    for amb_id, amb in sorted(raw_ambs.items()):
        all_n: list[str] = []
        prim_n = ""
        for sec_lbl in amb.get("sections") or []:
            sn, sancs = resolve(sec_lbl)
            if not prim_n:
                prim_n = sn
            all_n.extend(register_path(sn, sancs))
        for rid in amb.get("linked_requirements") or []:
            pair = req_nodes.get(str(rid))
            if pair:
                if not prim_n:
                    prim_n = pair[0]
                all_n.extend(pair[1])
        for fl in _ambiguity_linked_flows(amb_id, amb, ctx):
            pair = flow_nodes.get(str(fl["id"]))
            if pair:
                if not prim_n:
                    prim_n = pair[0]
                all_n.extend(pair[1])
        if not all_n:
            prim_n, ancs = resolve("")
            all_n = register_path(prim_n, ancs)
        ordered_n = _dedup_ordered(all_n)
        amb_nodes[amb_id] = (prim_n or ordered_n[0], ordered_n)
        for x in ordered_n:
            ensure_counts(x)["ambs"] += 1

    # 2e. Walkthrough Specification Defects (`roles.ambiguity` on flows).
    defect_nodes: dict[str, tuple[str, list[str]]] = {}
    wt_all_set: list[str] = []
    for wd in wt_defects:
        all_n = []
        prim_n = ""
        for sec_lbl in wd.get("sections") or []:
            sn, sancs = resolve(sec_lbl)
            if not prim_n:
                prim_n = sn
            all_n.extend(register_path(sn, sancs))
        for occ in wd.get("occurrences") or []:
            pair = flow_nodes.get(str(occ["flow"]["id"]))
            if pair:
                if not prim_n:
                    prim_n = pair[0]
                all_n.extend(pair[1])
        if not all_n:
            prim_n, ancs = resolve("")
            all_n = register_path(prim_n, ancs)
        ordered_n = _dedup_ordered(all_n)
        defect_nodes[wd["anchor"]] = (prim_n or ordered_n[0], ordered_n)
        wt_all_set.extend(ordered_n)
        for x in ordered_n:
            ensure_counts(x)["ambs"] += 1
    wt_defects_all_nodes = _dedup_ordered(wt_all_set)

    # 2f. Policy Matrices in `#view-ambs`.
    pm_nodes: list[list[str]] = []
    for pm in ctx.policy_matrices:
        p_all: list[str] = []
        for s in pm.get("sections") or []:
            sn, sancs = resolve(s)
            p_all.extend(register_path(sn, sancs))
        for aid_ref in pm.get("ambiguity_ids") or []:
            pair = amb_nodes.get(str(aid_ref))
            if pair:
                p_all.extend(pair[1])
        if not p_all:
            pm_doms = set(pm.get("domains") or [])
            for r in reqs:
                if _item_domain(r) in pm_doms and r["id"] in req_nodes:
                    p_all.extend(req_nodes[r["id"]][1])
        pm_nodes.append(_dedup_ordered(p_all))

    # Pass 3: Prune empty nodes (`reqs + flows + oasis + ambs == 0`) & assemble ordered tree metadata.
    active_ids: set[str] = {
        nid
        for nid, cnts in node_counts.items()
        if (cnts["reqs"] + cnts["flows"] + cnts["oasis"] + cnts["ambs"]) > 0
    }
    # Ensure every active node's ancestors are also active.
    for nid in list(active_ids):
        cur = parent_of.get(nid)
        while cur is not None:
            active_ids.add(cur)
            ensure_counts(cur)
            cur = parent_of.get(cur)

    chapters = sorted(
        [nid for nid in active_ids if parent_of.get(nid) is None],
        key=_book_chapter_sort_key,
    )

    def _node_sec_and_title(nid: str) -> tuple[str, str]:
        if nid in _BOOK_CANONICAL_NODES:
            return _BOOK_CANONICAL_NODES[nid]
        if nid == "ch-app":
            return ("Appendix", "OASIS C Headers")
        if nid == "ch-other":
            return ("Other", "Additional Clauses")
        if nid == "sec-other":
            return ("Other", "Additional Clauses")
        m_ch = re.match(r"^ch-(\d+)$", nid)
        if m_ch:
            ch_n = int(m_ch.group(1))
            title = _BOOK_CHAPTER_TITLES.get(ch_n) or sec_titles_by_num.get(str(ch_n)) or f"Chapter {ch_n}"
            return (f"Ch. {ch_n}", title)
        m_app = re.match(r"^sec-app-(.+)$", nid)
        if m_app:
            slug = m_app.group(1)
            if slug in app_titles_by_slug:
                return app_titles_by_slug[slug]
            return (f"Appendix {slug.upper()}", f"Appendix {slug.upper()}")
        m_sec = re.match(r"^sec-(\d+(?:-\d+)*)$", nid)
        if m_sec:
            num_key = m_sec.group(1).replace("-", ".")
            title = sec_titles_by_num.get(num_key)
            if not title:
                # Fallback to first subsection title in sentences.json under this prefix.
                prefix = num_key + "."
                for k_num, k_title in sec_titles_by_num.items():
                    if k_num.startswith(prefix):
                        title = _REQ_TITLE_PREFIX_RE.sub("", k_title).strip() or k_title
                        break
            if not title:
                parts_n = num_key.split(".")
                if parts_n[0] == "5" and len(parts_n) == 2:
                    title = f"Device Type {num_key}"
                else:
                    title = f"Section §{num_key}"
            return (f"§{num_key}", title)
        return (nid, nid)

    def _node_summary(nid: str, title: str, kids: list[str]) -> str:
        if kids:
            kid_titles = [_node_sec_and_title(c)[1] for c in kids]
            dedup_k = _dedup_ordered([t for t in kid_titles if t and t.lower() != title.lower()])
            if dedup_k:
                shown = dedup_k[:5]
                extra = f" (+{len(dedup_k) - 5} more)" if len(dedup_k) > 5 else ""
                return " · ".join(shown) + extra
        raw_list = [t for t in node_oasis_titles.get(nid, []) if t and t.lower() != title.lower()]
        if not raw_list:
            return ""
        shown = raw_list[:5]
        extra = f" (+{len(raw_list) - 5} more)" if len(raw_list) > 5 else ""
        return " · ".join(shown) + extra

    nodes: dict[str, dict[str, Any]] = {}
    dfs_all: list[str] = []
    leaf_order: list[str] = []
    mid_order: list[str] = []

    def build_node(nid: str, ancestors: list[str], chapter_id: str) -> None:
        kids = sorted(
            [c for c in children_of.get(nid, ()) if c in active_ids],
            key=lambda c: _book_child_sort_key(nid, c),
        )
        sec_lbl, title = _node_sec_and_title(nid)
        cnts = dict(node_counts.get(nid) or {"reqs": 0, "flows": 0, "oasis": 0, "ambs": 0})
        is_leaf = len(kids) == 0
        nodes[nid] = {
            "id": nid,
            "label": f"{sec_lbl} · {title}" if sec_lbl != title else title,
            "sec": sec_lbl,
            "title": title,
            "parent": ancestors[-1] if ancestors else None,
            "chapter": chapter_id,
            "ancestors": list(ancestors),
            "children": kids,
            "is_leaf": is_leaf,
            "prev": None,
            "next": None,
            "counts": cnts,
            "default_tab": _node_default_tab(cnts),
            "summary": _node_summary(nid, title, kids),
        }
        dfs_all.append(nid)
        if is_leaf:
            leaf_order.append(nid)
        if len(ancestors) == 1 or (len(ancestors) == 0 and is_leaf):
            mid_order.append(nid)
        for c in kids:
            build_node(c, ancestors + [nid], chapter_id)

    for ch_id in chapters:
        build_node(ch_id, [], ch_id)

    # Wire prev/next pagination: leaves follow `leaf_order`, chapters follow `chapters`,
    # mid-level parent sections follow `mid_order`.
    for seq in (chapters, mid_order, leaf_order):
        for i, nid in enumerate(seq):
            if seq is chapters and nodes[nid]["is_leaf"]:
                continue
            if seq is mid_order and nodes[nid]["is_leaf"]:
                continue
            nodes[nid]["prev"] = seq[i - 1] if i > 0 else None
            nodes[nid]["next"] = seq[i + 1] if i + 1 < len(seq) else None

    # Filter entity node lists to active nodes (defensive, preserves zero-orphan invariant).
    for mapping in (req_nodes, flow_nodes, oasis_sec_nodes, amb_nodes, defect_nodes):
        for k, (prim, all_n) in list(mapping.items()):
            filt = [x for x in all_n if x in nodes]
            if filt:
                mapping[k] = (prim if prim in nodes else filt[0], filt)

    default_node = leaf_order[0] if leaf_order else (chapters[0] if chapters else "")

    # Pass 4: Build compact `cmdk_items` array (JS merges `SYM` dynamically at query time).
    cmdk_items: list[dict[str, Any]] = []
    # 4a. Spec-Book chapters & sections in reading order.
    for nid in dfs_all:
        nd = nodes[nid]
        cmdk_items.append(
            {
                "k": "sec",
                "id": nid,
                "sec": nd["sec"],
                "title": nd["title"],
                "sub": _format_node_count_sub(nd["counts"]),
                "node": nid,
                "tab": nd["default_tab"],
                "hash": "",
            }
        )
    # 4b. Requirements.
    for r in reqs:
        rid = str(r["id"])
        p_nid = req_nodes[rid][0] if rid in req_nodes else default_node
        nd_sec = nodes[p_nid]["sec"] if p_nid in nodes else ""
        cmdk_items.append(
            {
                "k": "req",
                "id": rid,
                "sec": str(r.get("primary_section") or ""),
                "title": str(r.get("title") or rid),
                "sub": " · ".join(x for x in (str(r.get("actor") or ""), nd_sec) if x),
                "node": p_nid,
                "tab": "reqs",
                "hash": f"#{_anchor_id(rid)}",
            }
        )
    # 4c. Walkthroughs.
    for f in flows:
        fid = str(f["id"])
        p_nid = flow_nodes[fid][0] if fid in flow_nodes else default_node
        nd_sec = nodes[p_nid]["sec"] if p_nid in nodes else ""
        cmdk_items.append(
            {
                "k": "flow",
                "id": fid,
                "sec": str(f.get("primary_section") or ""),
                "title": str(f.get("title") or fid),
                "sub": " · ".join(x for x in (str(f.get("kind") or ""), str(f.get("actor") or ""), nd_sec) if x),
                "node": p_nid,
                "tab": "flows",
                "hash": f"#{_flow_anchor_id(fid)}",
            }
        )
    # 4d. Ambiguities (`AMB-xx`).
    for amb_id, amb in sorted(raw_ambs.items()):
        secs_a = [str(s) for s in (amb.get("sections") or [])]
        sec_short = ", ".join(secs_a[:3]) + (f" (+{len(secs_a) - 3})" if len(secs_a) > 3 else "")
        slug = str(amb.get("oasis_issue_slug") or "").strip()
        sub = " · ".join(x for x in (sec_short, slug) if x)
        p_nid = amb_nodes[amb_id][0] if amb_id in amb_nodes else default_node
        cmdk_items.append(
            {
                "k": "amb",
                "id": amb_id,
                "sec": secs_a[0] if secs_a else "",
                "title": str(amb.get("title") or amb_id),
                "sub": sub,
                "node": p_nid,
                "tab": "ambs",
                "hash": f"#amb-{amb_id.lower()}",
            }
        )
    # 4e. Walkthrough Specification Defects.
    for wd in wt_defects:
        flow_ids = ", ".join(occ["flow"]["id"] for occ in wd["occurrences"][:2])
        p_nid = defect_nodes[wd["anchor"]][0] if wd["anchor"] in defect_nodes else default_node
        cmdk_items.append(
            {
                "k": "defect",
                "id": wd["short_name"],
                "sec": wd["sections"][0] if wd["sections"] else "",
                "title": wd["short_name"],
                "sub": f"OASIS defect · {flow_ids}" if flow_ids else "OASIS defect",
                "node": p_nid,
                "tab": "ambs",
                "hash": f"#{wd['anchor']}",
            }
        )
    # 4f. Fine-grained OASIS subsections (`#oasis-sec-*`) for instant section-number lookup in Cmd+K.
    for sec_id, sec, nid, n_u in oasis_sec_records:
        if nid not in nodes:
            continue
        nd = nodes[nid]
        sec_lbl = str(sec.get("label") or "")
        sec_title = str(sec.get("title") or "")
        if n_u == 0 and sec_lbl == nd["sec"]:
            continue
        cmdk_items.append(
            {
                "k": "sec",
                "id": sec_id,
                "sec": sec_lbl,
                "title": sec_title,
                "sub": f'Verbatim OASIS · {nd["label"]}',
                "node": nid,
                "tab": "oasis",
                "hash": f"#{sec_id}",
            }
        )

    return BookModel(
        default_node=default_node,
        chapters=chapters,
        nodes=nodes,
        order=leaf_order,
        cmdk_items=cmdk_items,
        req_nodes=req_nodes,
        flow_nodes=flow_nodes,
        oasis_sec_nodes=oasis_sec_nodes,
        amb_nodes=amb_nodes,
        defect_nodes=defect_nodes,
        pm_nodes=pm_nodes,
        wt_defects=wt_defects,
        wt_defects_all_nodes=wt_defects_all_nodes,
    )


def _book_nav_badge(nd: dict[str, Any]) -> tuple[str, str]:
    """Return `(badge_text, count_kind)` for a `.book-tree` node button."""
    cnts = nd["counts"]
    if cnts.get("reqs", 0) > 0:
        return (str(cnts["reqs"]), "reqs")
    if cnts.get("flows", 0) > 0:
        return (str(cnts["flows"]), "flows")
    if cnts.get("oasis", 0) > 0:
        return (str(cnts["oasis"]), "oasis")
    return (str(cnts.get("ambs", 0)), "ambs")


def _book_node_tooltip(nd: dict[str, Any]) -> str:
    cnts = nd["counts"]
    bits = []
    if cnts.get("oasis"):
        n = cnts["oasis"]
        bits.append(f"{n} OASIS unit" if n == 1 else f"{n} OASIS units")
    if cnts.get("flows"):
        n = cnts["flows"]
        bits.append(f"{n} walkthrough" if n == 1 else f"{n} walkthroughs")
    if cnts.get("reqs"):
        n = cnts["reqs"]
        bits.append(f"{n} requirement" if n == 1 else f"{n} requirements")
    if cnts.get("ambs"):
        n = cnts["ambs"]
        bits.append(f"{n} ambiguity" if n == 1 else f"{n} ambiguities")
    detail = ", ".join(bits) if bits else "0 items"
    return f'{nd["label"]} — {detail}'


def render_book_nav(book: BookModel) -> str:
    """Render `<!-- BOOK_NAV -->`: TOC quick-filter, Collapse/Expand, and hierarchical OASIS Chapter Tree."""
    tools_html = (
        '<div class="book-toc-tools">'
        '<div class="book-toc-tools-row">'
        '<span class="book-nav-heading">OASIS VIRTIO 1.4</span>'
        '<div class="toc-toolbar-actions">'
        '<button id="toc-collapse-all" class="toc-tool-btn" type="button" title="Collapse all chapters and sections">Collapse</button>'
        '<button id="toc-expand-all" class="toc-tool-btn" type="button" title="Expand all chapters and sections">Expand</button>'
        "</div></div>"
        '<input id="book-toc-filter" type="search" placeholder="Filter chapters &amp; sections..." '
        'aria-label="Filter OASIS chapters and sections">'
        "</div>"
    )
    default_ancs = set(book.nodes.get(book.default_node, {}).get("ancestors") or [])

    def _render_tree_node(nid: str, depth: int) -> str:
        nd = book.nodes[nid]
        cnt_txt, cnt_kind = _book_nav_badge(nd)
        tip = _book_node_tooltip(nd)
        kids = nd["children"]
        btn_cls = "book-nav-btn book-nav-chapter" if depth == 0 else (
            "book-nav-btn book-nav-section" if kids else "book-nav-btn book-nav-leaf"
        )
        cur_attr = ' aria-current="page"' if nid == book.default_node else ""
        btn = (
            f'<button type="button" class="{btn_cls}" data-book-nav="{esc(nid)}" '
            f'data-sec-range="{esc(nd["sec"])}" data-cnt-kind="{esc(cnt_kind)}" '
            f'title="{esc(tip)}"{cur_attr}>'
            f'<span class="nav-sec">{esc(nd["sec"])}</span>'
            f'<span class="nav-title">{esc(nd["title"])}</span>'
            f'<span class="nav-cnt">{esc(cnt_txt)}</span>'
            f"</button>"
        )
        if kids:
            branch_cls = "book-branch book-chapter" if depth == 0 else "book-branch book-section"
            open_attr = " open" if (depth == 0 or nid in default_ancs) else ""
            kids_html = "".join(_render_tree_node(c, depth + 1) for c in kids)
            return (
                f'<details class="{branch_cls}" data-branch-id="{esc(nid)}"{open_attr}>'
                f'<summary class="book-branch-head">{btn}</summary>'
                f'<div class="book-branch-children">{kids_html}</div>'
                f"</details>"
            )
        return btn

    all_btn = (
        '<button type="button" class="book-nav-btn book-nav-all" '
        'data-book-nav="__search__" data-sec-range="All" '
        'title="Show all OASIS chapters and sections together in the current tab">'
        '<span class="nav-sec">All</span>'
        '<span class="nav-title">All Sections</span>'
        "</button>"
    )
    tree_inner = "".join(_render_tree_node(ch_id, 0) for ch_id in book.chapters)
    tree_html = f'<nav class="book-tree" id="book-tree" aria-label="OASIS specification chapters">{all_btn}{tree_inner}</nav>'
    return f"{tools_html}{tree_html}"


def render_book_index_json(book: BookModel) -> str:
    """Embed the Spec-Book navigation graph, default landing node, pagination order, and Cmd+K search items."""
    wire = {
        "default_node": book.default_node,
        "chapters": book.chapters,
        "order": book.order,
        "nodes": book.nodes,
        "cmdk_items": book.cmdk_items,
    }
    payload = json.dumps(wire, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    return f'<script id="book-index" type="application/json">{payload}</script>'


def _sent_expand(
    unit: dict[str, Any],
    linked_reqs: list[dict[str, Any]],
    linked_flows: list[dict[str, Any]],
    remapped_aligns: dict[tuple[str, str], list[dict[str, Any]]],
    ctx: RenderCtx,
) -> str:
    items: list[str] = []
    for o_kind, owner in ([("req", r) for r in linked_reqs] + [("flow", f) for f in linked_flows]):
        is_flow = o_kind == "flow"
        oid = owner["id"]
        aid = _flow_anchor_id(oid) if is_flow else _anchor_id(oid)
        roles = owner.get("roles") or {}
        aligns = remapped_aligns.get((o_kind, oid), [])
        defect_names = frozenset(d["name"] for d in roles.get("ambiguity") or []) if is_flow else frozenset()
        align_rows, excerpted_hosts = _render_clause_groups(aligns, owner, ctx, defect_names, jump=False)
        status_html = ""
        if is_flow:
            # A walkthrough lists many units: show what is specific to this one (its aligned Lean
            # lines, or why it has none) and leave the card-level summary on the card.
            defs = []
            item_cls = "sent-expand-item flow-expand-item"
            badge_html = f'<span class="badge kind-{esc(owner["kind"])}">walkthrough &middot; {esc(owner["kind"])}</span>'
            open_lbl = "Open walkthrough ↗"
            summary = ""
            rel_html = ""
            if not align_rows:
                status_html = _unit_status_html(
                    (owner.get("unit_status") or {}).get(unit["id"]), owner, ctx, with_by_markers=False
                )
        else:
            defs = [
                d for d in (roles.get("definition", []) + roles.get("interpretation", []))
                if d["name"] not in excerpted_hosts
            ]
            item_cls = "sent-expand-item"
            badge_html = f'<span class="badge disp-{esc(owner["disposition"])}">{esc(owner["disposition"])}</span>'
            open_lbl = "Open full card ↗"
            summary = render_prose(owner.get("summary") or owner.get("rationale") or "")
            rel_html = ""
        stmts = "".join(
            f'<div class="sent-stmt"><span class="decl-kind">{esc(KIND_LABEL.get(d["kind"], d["kind"]))}</span> '
            + (
                f'<code><span class="lk-sym" data-sym="{esc(d["name"])}">{esc(d["user_name"])}</span></code>'
                if d["name"] in ctx.symbol_index
                else f'<code>{esc(d["user_name"])}</code>'
            )
            + (f" {shape_badge(d, role='definition', ctx=ctx)}" if not is_flow else "")
            + (
                f'<pre class="lean-code stmt"><code>{render_pp_tokens(d, ctx)}</code></pre>'
                if d.get("pp_type_tokens") or d.get("pp_type_short")
                else ""
            )
            + "</div>"
            for d in defs
        )
        items.append(
            f'<div class="{item_cls}" data-req="{esc(oid)}">'
            f'<div class="sent-expand-head">{badge_html} '
            f'<strong>{render_prose(owner["title"])}</strong> <a class="req-id" href="#{esc(aid)}">{esc(oid)}</a>'
            f'<a class="open-card" href="#{esc(aid)}">{open_lbl}</a></div>'
            + (f'<div class="aligned-clauses">{"".join(align_rows)}</div>' if align_rows else "")
            + status_html
            + stmts
            + (f'<div class="req-summary inline"><strong>Note:</strong> {summary}</div>' if summary else "")
            + rel_html
            + "</div>"
        )
    return f'<details class="sent-expand"><summary class="sr-only">details</summary>{"".join(items)}</details>'


def render_full_oasis_view(
    sentences_doc: dict[str, Any],
    trace: dict[str, Any],
    ctx: RenderCtx | None = None,
    *,
    book: BookModel | None = None,
) -> tuple[str, str]:
    ctx = ctx or RenderCtx(trace)
    sent_to_reqs: dict[str, list[dict[str, Any]]] = {}
    for r in trace["requirements"]:
        for s in r["sentences"]:
            sent_to_reqs.setdefault(s["id"], []).append(r)
    sent_to_flows: dict[str, list[dict[str, Any]]] = {}
    for f in ctx.flows:
        for s in f["sentences"]:
            sent_to_flows.setdefault(s["id"], []).append(f)

    by_section: dict[tuple[str, str], list[dict[str, Any]]] = {}
    for s in sentences_doc["sentences"]:
        by_section.setdefault((s["file"], s["section_label"]), []).append(s)

    seen_sec_ids: set[str] = set()
    toc_groups_order: list[str] = []
    toc_group_labels: dict[str, str] = {}
    toc_group_items: dict[str, list[str]] = {}
    sec_blocks: list[str] = []

    for sec in sentences_doc["sections"]:
        sec_id = _oasis_sec_anchor(sec, seen_sec_ids)
        label = sec["label"]
        title = sec["title"]
        kind_label = sec["section_kind"].replace("_", " ")
        grp_key, grp_label = _oasis_section_group(sec)
        if grp_key not in toc_group_items:
            toc_groups_order.append(grp_key)
            toc_group_labels[grp_key] = grp_label
            toc_group_items[grp_key] = []
        toc_group_items[grp_key].append(
            f'<li><a href="#{esc(sec_id)}"><span class="toc-text"><span class="toc-id">{esc(label)}</span>'
            f'<span class="toc-title">{esc(title)}</span></span></a></li>'
        )
        units = by_section.get((sec["file"], label), [])
        sec_linked_reqs: list[dict[str, Any]] = []
        sec_linked_flows: list[dict[str, Any]] = []
        rows: list[str] = []
        prev_ctx: str | None = None
        for u in units:
            linked_reqs = sent_to_reqs.get(u["id"], [])
            linked_flows = sent_to_flows.get(u["id"], [])
            sec_linked_reqs.extend(linked_reqs)
            sec_linked_flows.extend(linked_flows)
            has_any = bool(linked_reqs or linked_flows)
            chips_parts = [
                f'<button class="req-chip badge disp-{esc(r["disposition"])}" type="button" data-req="{esc(r["id"])}" '
                f'aria-expanded="false" title="toggle requirement mapping">{esc(r["id"])}</button>'
                for r in linked_reqs
            ] + [
                f'<button class="req-chip flow-chip badge kind-{esc(f["kind"])}" type="button" '
                f'data-req="{esc(f["id"])}" aria-expanded="false" title="toggle walkthrough mapping">{esc(f["id"])}</button>'
                for f in linked_flows
            ]
            chips = "".join(chips_parts)
            cur_ctx = u.get("context") or None
            ordinals = [str(x) for x in ctx.sentences_ordinals.get(u["id"], [])]
            is_dup_ctx = bool(cur_ctx and cur_ctx == prev_ctx)
            split_ord = bool(cur_ctx and not is_dup_ctx and len(ordinals) > 1)
            ctx_ord = " ".join(ordinals[:-1]) if split_ord else ""
            unit_ord = ordinals[-1] if split_ord else " ".join(ordinals)
            if cur_ctx:
                hid_attr = " hidden" if is_dup_ctx else ""
                ctx_html = (
                    f'<div class="oasis-ctx" data-ctx="{esc(cur_ctx)}"{hid_attr}>'
                    + (f'<span class="oasis-ord">{esc(ctx_ord)}</span> ' if ctx_ord else "")
                    + f"{esc(cur_ctx)}</div>"
                )
            else:
                ctx_html = ""
            prev_ctx = cur_ctx

            used_markers: set[int] = set()
            remapped_aligns: dict[tuple[str, str], list[dict[str, Any]]] = {}
            all_row_aligns: list[dict[str, Any]] = []
            span_marks: list[tuple[str, int]] = []
            for o_kind, owner in ([("req", r) for r in linked_reqs] + [("flow", f) for f in linked_flows]):
                o_list: list[dict[str, Any]] = []
                for a in owner.get("alignment") or []:
                    if a.get("sentence_id") != u["id"] or not isinstance(a.get("marker"), int):
                        continue
                    orig_m = int(a["marker"])
                    if orig_m not in used_markers:
                        row_m = orig_m
                    else:
                        row_m = 1
                        while row_m in used_markers:
                            row_m += 1
                    used_markers.add(row_m)
                    a_row = a if row_m == orig_m else {**a, "marker": row_m}
                    o_list.append(a_row)
                    all_row_aligns.append(a_row)
                    if a_row.get("oasis_span"):
                        span_marks.append((str(a_row["oasis_span"]), row_m))
                if o_list:
                    remapped_aligns[(o_kind, owner["id"])] = o_list

            unit_html = render_oasis_unit_text(u, ctx.sentences_display.get(u["id"]), span_marks)
            extra_badges = "".join(
                f'<button class="align-badge" type="button" data-align-id="{a_row["marker"]}" '
                f'title="{esc(_align_title(a_row))}">{marker_glyph(int(a_row["marker"]))}</button>'
                for a_row in all_row_aligns
                if f'data-align-id="{a_row["marker"]}"' not in unit_html
            )

            if linked_reqs:
                disp_attr = f' data-disp="{esc(linked_reqs[0]["disposition"])}"'
            elif linked_flows:
                disp_attr = ' data-disp="walkthrough"'
            else:
                disp_attr = ""
            link_attrs = ""
            if ctx.flows:
                link_attrs = (
                    f' data-has-req="{"1" if linked_reqs else "0"}" data-has-flow="{"1" if linked_flows else "0"}"'
                    f' data-aligned="{"1" if all_row_aligns else "0"}"'
                )
                flow_states = sorted(
                    {
                        str(((f.get("unit_status") or {}).get(u["id"]) or {}).get("state") or "")
                        for f in linked_flows
                    }
                    - {""}
                )
                if flow_states:
                    link_attrs += f' data-flow-state="{esc(" ".join(flow_states))}"'
            ord_html = f'<span class="oasis-ord">{esc(unit_ord)}</span> ' if unit_ord else ""
            row_cls = "sent-row" + (" linked" if has_any else (" required" if u.get("required") else ""))
            rows.append(
                f'<div class="{row_cls}" id="{esc(_sent_anchor(u["id"]))}" data-sid="{esc(u["id"])}"{disp_attr}{link_attrs}>'
                f'<div class="sent-main">'
                f'<div class="oasis-text">{ctx_html}<div>{ord_html}{unit_html}</div></div>'
                f'<div class="sent-links">{extra_badges}{chips}</div>'
                f"</div>"
                + (_sent_expand(u, linked_reqs, linked_flows, remapped_aligns, ctx) if has_any else "")
                + "</div>"
            )
        sec_domains = _oasis_section_domains(sec, sec_linked_reqs, sec_linked_flows)
        sec_layers_set = {_domain_layer(d) for d in sec_domains}
        for item in [*sec_linked_reqs, *sec_linked_flows]:
            sec_layers_set.add(_item_layer(item))
        if _is_chapter5_section(sec.get("number") or sec.get("label") or ""):
            sec_layers_set.discard("other")
            sec_layers_set.add("device")
        sec_layers = sorted(sec_layers_set, key=_layer_sort_key)
        if book is not None:
            sec_book_attrs = book.oasis_sec_attrs(sec_id)
        else:
            sec_book_attrs = _fallback_item_book_attrs(
                [str(sec.get("number") or sec.get("label") or "")],
                file_name=str(sec.get("file") or ""),
            )
        sec_blocks.append(
            f'<div class="sec-block" id="{esc(sec_id)}" data-sec-group="{esc(grp_key)}" '
            f'data-domains="{esc(" ".join(sec_domains))}" data-layers="{esc(" ".join(sec_layers))}"{sec_book_attrs}>'
            f'<h3>{esc(label)} &mdash; {esc(title)} <span class="badge">{esc(kind_label)}</span></h3>'
            f'{"".join(rows)}'
            f"</div>"
        )

    toc_parts: list[str] = []
    for grp_key in toc_groups_order:
        items = toc_group_items[grp_key]
        toc_parts.append(
            f'<details class="toc-group" data-sec-group="{esc(grp_key)}" open>'
            f'<summary class="toc-group-title">'
            f'<span class="toc-group-label">{esc(toc_group_labels[grp_key])}</span>'
            f'<span class="toc-group-count" data-total="{len(items)}">{len(items)}</span>'
            f"</summary>"
            f'<ul class="toc-list">{"".join(items)}</ul>'
            f"</details>"
        )
    toc_html = "".join(toc_parts) or '<div class="toc-group-title">OASIS Sections (0)</div>'
    return toc_html, "".join(sec_blocks)


def render_ambiguities_view(
    trace: dict[str, Any], ctx: RenderCtx | None = None, *, book: BookModel | None = None
) -> tuple[str, str]:
    ctx = ctx or RenderCtx(trace)
    blocks: list[str] = []
    reqs_by_id = {r["id"]: r for r in trace["requirements"]}
    raw_ambs = trace.get("ambiguities") or {}

    # Precompute ambiguity metadata for both policy-matrix filtering and TOC grouping.
    amb_meta_map: dict[str, tuple[list[str], list[str], list[str]]] = {}
    for amb_id, amb in sorted(raw_ambs.items()):
        amb_meta_map[amb_id] = _ambiguity_meta(amb_id, amb, reqs_by_id, ctx)

    for pm_idx, pm in enumerate(ctx.policy_matrices):
        policy_html = render_policy_matrix(ctx, pm)
        if not policy_html:
            continue
        pm_doms: set[str] = set(pm.get("domains") or [])
        pm_secs: list[str] = []
        for s in pm.get("sections") or []:
            gk, _gl = _oasis_section_group({"number": s, "label": s})
            if gk not in pm_secs:
                pm_secs.append(gk)
            pm_doms.update(_section_label_to_domains(s))
        for aid_ref in pm.get("ambiguity_ids") or []:
            if aid_ref in amb_meta_map:
                ad, _al, asg = amb_meta_map[aid_ref]
                pm_doms.update(ad)
                for sg in asg:
                    if sg not in pm_secs:
                        pm_secs.append(sg)
        pm_dom_list = sorted(pm_doms, key=_domain_sort_key)
        pm_layer_list = sorted({_domain_layer(d) for d in pm_dom_list}, key=_layer_sort_key)
        summary_p = f'<p class="amb-summary">{render_prose(pm["summary"])}</p>' if pm.get("summary") else ""
        amb_ref_chips = "".join(
            f'<a class="badge amb" href="#amb-{esc(ref_id.lower())}">{esc(ref_id)}</a>'
            for ref_id in (pm.get("ambiguity_ids") or [])
            if ref_id in raw_ambs
        )
        head_chips = f" {amb_ref_chips}" if amb_ref_chips else ""
        pm_book_attrs = book.pm_attrs(pm_idx) if book is not None else ""
        blocks.append(
            f'<div class="sec-block amb-intro" data-domains="{esc(" ".join(pm_dom_list))}" '
            f'data-layers="{esc(" ".join(pm_layer_list))}" data-sec-groups="{esc(" ".join(pm_secs))}"{pm_book_attrs}>'
            f'<h3>{esc(pm["heading"])}{head_chips}</h3>'
            f"{summary_p}"
            f"{policy_html}</div>"
        )

    toc_by_layer: dict[str, list[str]] = {}
    all_toc_items: list[str] = []
    for amb_id, amb in sorted(raw_ambs.items()):
        aid = f"amb-{amb_id.lower()}"
        adoms, alayers, asecs = amb_meta_map[amb_id]
        toc_li = (
            f'<li><a href="#{esc(aid)}"><span class="toc-text"><span class="toc-id">{esc(amb_id)}</span>'
            f'<span class="toc-title">{render_prose(amb["title"])}</span></span></a></li>'
        )
        all_toc_items.append(toc_li)
        primary_layer = alayers[0] if alayers else "other"
        toc_by_layer.setdefault(primary_layer, []).append(toc_li)

        linked_flows = _ambiguity_linked_flows(amb_id, amb, ctx)
        req_chips = "".join(
            f'<a class="req-chip badge disp-{esc(reqs_by_id[rid]["disposition"])}" href="#{esc(_anchor_id(rid))}">{esc(rid)}</a>'
            for rid in amb.get("linked_requirements", [])
            if rid in reqs_by_id
        )
        flow_chips = "".join(
            f'<a class="flow-chip badge kind-{esc(f["kind"])}" href="#{esc(_flow_anchor_id(f["id"]))}" '
            f'title="{esc(f["title"])}">{esc(f["id"])}</a>'
            for f in linked_flows
        )
        link_groups: list[str] = []
        if req_chips:
            link_groups.append(f'<span class="amb-links-lbl">Requirements</span>{req_chips}')
        if flow_chips:
            link_groups.append(f'<span class="amb-links-lbl">Walkthroughs</span>{flow_chips}')
        links_html = f'<div class="badges amb-links">{"".join(link_groups)}</div>' if link_groups else ""

        explicit_decls = [*(amb.get("declarations") or []), *(amb.get("decls") or [])]
        amb_decls: list[tuple[str, dict[str, Any]]] = []
        seen_names: set[str] = set()
        if explicit_decls:
            # Explicit anchored declarations win exclusively (prevents cross-contamination from shared requirements).
            for raw_d in explicit_decls:
                if isinstance(raw_d, dict) and raw_d.get("name"):
                    d_obj = raw_d
                    d_role = str(raw_d.get("role") or ("ambiguity" if raw_d.get("kind") == "thm" else "definition"))
                elif isinstance(raw_d, str) and raw_d in ctx.symbol_index:
                    d_obj = ctx.symbol_index[raw_d]
                    d_role = "ambiguity" if d_obj.get("kind") == "thm" else "definition"
                else:
                    continue
                if d_obj["name"] not in seen_names:
                    seen_names.add(d_obj["name"])
                    amb_decls.append((d_role, d_obj))
        else:
            for rid in amb.get("linked_requirements", []):
                r = reqs_by_id.get(rid, {})
                for role in ("ambiguity", "interpretation"):
                    for d in r.get("roles", {}).get(role, []):
                        if d["name"] not in seen_names:
                            seen_names.add(d["name"])
                            amb_decls.append((role, d))
            for f in linked_flows:
                for role in ("ambiguity", "interpretation"):
                    for d in (f.get("roles") or {}).get(role, []):
                        if d["name"] not in seen_names:
                            seen_names.add(d["name"])
                            amb_decls.append((role, d))

        decl_boxes_html = "".join(
            _render_decl_box(d, ctx, role=role, tables_first=(role == "ambiguity")) for role, d in amb_decls
        )
        if decl_boxes_html:
            decl_html = (
                f'<details class="role-fold amb-lean-fold" id="{esc(aid)}-lean">'
                f'<summary>Lean formalization &amp; witnesses <span class="count">{len(amb_decls)}</span></summary>'
                f'<div class="fold-body">{decl_boxes_html}</div>'
                f"</details>"
            )
        else:
            decl_html = ""
        detail_rows: list[str] = []
        for fld, lbl in (
            ("spec_gap", "Spec Gap / Contradiction"),
            ("impact", "Practical Impact"),
            ("resolution", "Formalization & Policy"),
        ):
            val = str(amb.get(fld) or "").strip()
            if val:
                detail_rows.append(
                    f'<div class="amb-detail-row">'
                    f'<dt>{esc(lbl)}</dt>'
                    f'<dd>{_render_doc_inline(val)}</dd>'
                    f"</div>"
                )
        details_html = f'<dl class="amb-details">{"".join(detail_rows)}</dl>' if detail_rows else ""
        sec_chips = "".join(f'<span class="sec-chip">{esc(str(s))}</span>' for s in (amb.get("sections") or []))
        issue_slug = str(amb.get("oasis_issue_slug") or "").strip()
        slug_badge = (
            f'<span class="issue-slug-badge" title="Tracked specification ambiguity slug">{esc(issue_slug)}</span>'
            if issue_slug
            else ""
        )
        amb_struct = (
            f'<div class="amb-meta">{sec_chips}{slug_badge}</div>'
            if (sec_chips or slug_badge)
            else ""
        )
        if book is not None:
            amb_book_attrs = book.amb_attrs(amb_id)
        else:
            amb_book_attrs = _fallback_item_book_attrs([str(s) for s in (amb.get("sections") or [])])
        blocks.append(
            f'<div class="sec-block" id="{esc(aid)}" data-amb="{esc(amb_id)}" '
            f'data-domains="{esc(" ".join(adoms))}" data-layers="{esc(" ".join(alayers))}" '
            f'data-sec-groups="{esc(" ".join(asecs))}"{amb_book_attrs}>'
            f'<h3>{esc(amb_id)} &mdash; {render_prose(amb["title"])}</h3>'
            f"{amb_struct}"
            f'<p class="amb-summary">{_render_doc_inline(amb["summary"])}</p>'
            f"{details_html}"
            f"{links_html}"
            f"{decl_html}"
            f"</div>"
        )

    # Dedicated "Walkthrough Specification Defects" section collecting all Walkthrough roles.ambiguity theorems.
    wt_defects = book.wt_defects if book is not None else _collect_walkthrough_defects(ctx)
    wt_toc_items: list[str] = []
    if wt_defects:
        all_wt_doms = sorted({d for wd in wt_defects for d in wd["domains"]}, key=_domain_sort_key)
        all_wt_layers = sorted({ly for wd in wt_defects for ly in wd["layers"]}, key=_layer_sort_key)
        all_wt_secs: list[str] = []
        for wd in wt_defects:
            for sg in wd["sec_groups"]:
                if sg not in all_wt_secs:
                    all_wt_secs.append(sg)
        wt_intro_book_attrs = book.wt_defects_intro_attrs() if book is not None else ""
        blocks.append(
            f'<div class="sec-block amb-section-intro" '
            f'data-domains="{esc(" ".join(all_wt_doms))}" '
            f'data-layers="{esc(" ".join(all_wt_layers))}" '
            f'data-sec-groups="{esc(" ".join(all_wt_secs))}"{wt_intro_book_attrs}>'
            f'<h3>Walkthrough Specification Defects</h3>'
            '<p class="amb-summary">Formal Lean counterexamples demonstrating bugs or contradictions in '
            "OASIS VIRTIO 1.4 walkthrough prose and pseudocode.</p>"
            "</div>"
        )
        for wd in wt_defects:
            d = wd["decl"]
            daid = wd["anchor"]
            short_nm = wd["short_name"]
            sec_chips = "".join(f'<span class="sec-chip">{esc(s)}</span>' for s in wd["sections"])
            meta_html = f'<div class="amb-meta">{sec_chips}</div>' if sec_chips else ""
            doc_summary = first_paragraph(d.get("doc_string") or "")
            summary_html = f'<p class="amb-summary">{render_prose(doc_summary)}</p>' if doc_summary else ""
            jump_parts: list[str] = []
            for occ in wd["occurrences"]:
                fl = occ["flow"]
                fl_aid = _flow_anchor_id(fl["id"])
                jump_parts.append(
                    f'<a class="flow-chip badge kind-{esc(fl["kind"])}" href="#{esc(fl_aid)}" '
                    f'title="{esc(fl["title"])}">{esc(fl["id"])}</a>'
                )
                seen_sec_jumps: set[str] = set()
                for u in occ["sentences"]:
                    slbl = str(u.get("section_label") or "")
                    if slbl and slbl not in seen_sec_jumps:
                        seen_sec_jumps.add(slbl)
                        sslug = _flow_section_slug(slbl)
                        jump_parts.append(
                            f'<a class="sec-chip defect-jump" href="#{esc(fl_aid)}-sec-{esc(sslug)}" '
                            f'title="Jump to aligned walkthrough step in {esc(slbl)}">Step {esc(slbl)} ↗</a>'
                        )
                    jump_parts.append(
                        f'<a class="sec-chip defect-jump" href="#{esc(_sent_anchor(u["id"]))}" '
                        f'title="Open aligned OASIS unit in Verbatim OASIS">OASIS unit ↗</a>'
                    )
                jump_parts.append(
                    f'<a class="badge amb" href="#{esc(fl_aid)}-role-ambiguity" '
                    f'title="Open counterexample inside walkthrough defects drawer">Walkthrough drawer ↗</a>'
                )
            jumps_html = (
                f'<div class="badges amb-links"><span class="amb-links-lbl">Walkthrough</span>{"".join(jump_parts)}</div>'
                if jump_parts
                else ""
            )
            decl_box = _render_decl_box(d, ctx, role="ambiguity", tables_first=True)
            decl_fold = (
                f'<details class="role-fold amb-lean-fold" id="{esc(daid)}-lean">'
                f'<summary>Lean counterexample <span class="count">1</span></summary>'
                f'<div class="fold-body">{decl_box}</div>'
                f"</details>"
            )
            if book is not None:
                def_book_attrs = book.defect_attrs(daid)
            else:
                def_book_attrs = _fallback_item_book_attrs([str(s) for s in (wd.get("sections") or [])])
            blocks.append(
                f'<div class="sec-block amb-defect-card" id="{esc(daid)}" '
                f'data-amb-defect="{esc(d["name"])}" '
                f'data-domains="{esc(" ".join(wd["domains"]))}" '
                f'data-layers="{esc(" ".join(wd["layers"]))}" '
                f'data-sec-groups="{esc(" ".join(wd["sec_groups"]))}"{def_book_attrs}>'
                f'<h3><span class="st-badge st-defect">⚠ OASIS defect</span> <code>{esc(short_nm)}</code></h3>'
                f"{meta_html}{summary_html}{jumps_html}{decl_fold}"
                f"</div>"
            )
            sec_tag = wd["sections"][0] if wd["sections"] else ""
            wt_toc_items.append(
                f'<li><a href="#{esc(daid)}" title="{esc(d["name"])}">'
                f'<span class="toc-text"><span class="toc-id">{esc(sec_tag or "defect")}</span>'
                f'<span class="toc-title">{esc(short_nm)}</span></span></a></li>'
            )

    toc_parts: list[str] = []
    if len(toc_by_layer) > 1:
        for layer in sorted(toc_by_layer.keys(), key=_layer_sort_key):
            items = toc_by_layer[layer]
            toc_parts.append(
                f'<details class="toc-group" data-layer="{esc(layer)}" open>'
                f'<summary class="toc-group-title">'
                f'<span class="toc-group-label">{esc(_layer_label(layer))} Ambiguities</span>'
                f'<span class="toc-group-count" data-total="{len(items)}">{len(items)}</span>'
                f"</summary>"
                f'<ul class="toc-list">{"".join(items)}</ul>'
                f"</details>"
            )
    elif all_toc_items:
        toc_parts.append(
            f'<details class="toc-group" open>'
            f'<summary class="toc-group-title">'
            f'<span class="toc-group-label">Ambiguities</span>'
            f'<span class="toc-group-count" data-total="{len(all_toc_items)}">{len(all_toc_items)}</span>'
            f"</summary>"
            f'<ul class="toc-list">{"".join(all_toc_items)}</ul>'
            f"</details>"
        )
    if wt_toc_items:
        toc_parts.append(
            '<details class="toc-group" data-group="walkthrough-defects" open>'
            '<summary class="toc-group-title">'
            '<span class="toc-group-label">Walkthrough Specification Defects</span>'
            f'<span class="toc-group-count" data-total="{len(wt_toc_items)}">{len(wt_toc_items)}</span>'
            "</summary>"
            f'<ul class="toc-list">{"".join(wt_toc_items)}</ul>'
            "</details>"
        )
    toc_html = "".join(toc_parts) or '<div class="toc-group-title">Ambiguities (0)</div>'
    return toc_html, "".join(blocks)


# ---------------------------------------------------------------------------
# Embedded JSON (symbol index) and glossary
# ---------------------------------------------------------------------------

_SYMBOL_FIELDS = (
    "user_name",
    "kind",
    "file_rel",
    "line_start",
    "line_end",
    "source_snippet",
    "literal",
    "parent",
    "is_projection",
    "is_private",
    "in_trust_surface",
    "axioms",
)


def decode_symbol_index(raw: dict[str, Any]) -> dict[str, dict[str, Any]]:
    """Decode either v2 string-interned `{"_v": 2, "_s": [...], "d": {...}}` or legacy v1
    plain-dict `#symbol-index` JSON payloads into the canonical symbol dictionary."""
    if not isinstance(raw, dict):
        return {}
    if raw.get("_v") != 2 or not isinstance(raw.get("_s"), list) or not isinstance(raw.get("d"), dict):
        return {k: v for k, v in raw.items() if isinstance(v, dict)}
    stab: list[str] = raw["_s"]
    out: dict[str, dict[str, Any]] = {}
    for name, src in raw["d"].items():
        if not isinstance(src, dict):
            continue
        e = dict(src)
        if e.get("user_name") is None:
            e["user_name"] = name
        if isinstance(e.get("file_rel"), int):
            e["file_rel"] = stab[e["file_rel"]]
        if isinstance(e.get("source_snippet"), list):
            e["source_snippet"] = "\n".join(stab[x] if isinstance(x, int) else x for x in e["source_snippet"])
        if isinstance(e.get("parent"), int):
            e["parent"] = stab[e["parent"]]
        if e.get("line_end") is None and e.get("line_start") is not None:
            e["line_end"] = e["line_start"]
        if e.get("pp") is None:
            e["pp"] = ""
        if e.get("doc") is None:
            e["doc"] = ""
        if isinstance(e.get("reqs"), list):
            e["reqs"] = [stab[x] if isinstance(x, int) else x for x in e["reqs"]]
        else:
            e["reqs"] = []
        if isinstance(e.get("flows"), list):
            e["flows"] = [stab[x] if isinstance(x, int) else x for x in e["flows"]]
        if isinstance(e.get("axioms"), list):
            e["axioms"] = [stab[x] if isinstance(x, int) else x for x in e["axioms"]]
        if isinstance(e.get("refs"), list):
            decoded_refs: list[list[Any]] = []
            for r in e["refs"]:
                if not isinstance(r, list) or len(r) < 4:
                    continue
                c = stab[r[0]] if isinstance(r[0], int) else r[0]
                if len(r) == 4:
                    decoded_refs.append([c, r[1], r[2], r[1], r[3]])
                else:
                    decoded_refs.append([c, r[1], r[2], r[3], r[4]])
            e["refs"] = decoded_refs
        out[name] = e
    return out


def render_symbol_index_json(ctx: RenderCtx) -> str:
    """Embed the symbol dictionary once in v2 string-interned compact form (`{"_v": 2, "_s": [...], "d": {...}}`);
    tokens reference it by `data-sym`.

    Compaction rules (decoded transparently alongside legacy v1 plain dicts in `template.html`
    and `decode_symbol_index`):
    - Repeated strings (`refs[*].c`, `file_rel`, `parent`, `reqs[*]`, `flows[*]`, `axioms[*]`)
      are interned into a frequency-sorted string table `_s` and stored as integer indices.
    - Source snippets can be lists of literal lines and interned line indices, joined with LF.
    - Same-line `refs` omit `end_line` (4-tuple `[sym_idx, line, col, end_col]` instead of 5-tuple).
    - Redundant defaults (`user_name == name`, `line_end == line_start`, empty `pp`/`doc`/`reqs`/`axioms`,
      `is_projection == False`) are omitted.
    - Empty `symbol_index` (schema-1 payloads) emits `{}`.
    """
    if not ctx.symbol_index:
        return '<script id="symbol-index" type="application/json">{}</script>'

    expanded: dict[str, dict[str, Any]] = {}
    freq: Counter[str] = Counter()
    source_lines: Counter[str] = Counter()

    for name, d in ctx.symbol_index.items():
        if not isinstance(d, dict):
            continue
        entry: dict[str, Any] = {k: d.get(k) for k in _SYMBOL_FIELDS if d.get(k) is not None}
        if entry.get("is_projection") is False:
            entry.pop("is_projection", None)
        if isinstance(d.get("source_snippet"), str) and d["source_snippet"]:
            clean_src, stripped_nl = _strip_decl_header(d["source_snippet"], (d.get("doc_string") or "").strip())
            entry["source_snippet"] = clean_src
            source_lines.update(clean_src.split("\n"))
            if stripped_nl and isinstance(d.get("line_start"), int):
                entry["code_line"] = d["line_start"] + stripped_nl
        entry["pp"] = d.get("pp_type_short") or d.get("pp_type") or ""
        entry["doc"] = first_paragraph(d.get("doc_string") or "")
        reqs = [
            br.get("req") for br in (d.get("bound_requirements") or []) if isinstance(br, dict) and br.get("req")
        ]
        if not reqs:
            reqs = [rid for rid, _ in ctx.decl_reqs.get(name, [])]
        entry["reqs"] = sorted(set(reqs))
        flows_for_sym = sorted({fid for fid, _ in ctx.decl_flows.get(name, [])})
        if flows_for_sym:
            entry["flows"] = flows_for_sym
        refs = [
            [ref["c"], ref.get("line"), ref.get("col"), ref.get("end_line", ref.get("line")), ref.get("end_col")]
            for ref in (d.get("refs") or [])
            if ref.get("c") in ctx.symbol_index
        ]
        if refs:
            entry["refs"] = refs

        if isinstance(entry.get("file_rel"), str):
            freq[entry["file_rel"]] += 1
        if isinstance(entry.get("parent"), str):
            freq[entry["parent"]] += 1
        for rid in entry.get("reqs") or []:
            freq[rid] += 1
        for fid in entry.get("flows") or []:
            freq[fid] += 1
        for ax in entry.get("axioms") or []:
            freq[str(ax)] += 1
        for r in refs:
            freq[r[0]] += 1
        expanded[name] = entry

    if not expanded:
        return '<script id="symbol-index" type="application/json">{}</script>'

    # Private proofs and their public corollaries often repeat long binders.
    # Short or unique lines cost more to intern than to keep inline.
    for line, count in source_lines.items():
        if count > 1 and len(line) > 12:
            freq[line] += count
    stab = [s for s, _ in freq.most_common()]
    sidx = {s: i for i, s in enumerate(stab)}

    compacted: dict[str, dict[str, Any]] = {}
    for name, e in expanded.items():
        c: dict[str, Any] = {}
        if e.get("user_name") and e["user_name"] != name:
            c["user_name"] = e["user_name"]
        if e.get("kind") is not None:
            c["kind"] = e["kind"]
        if isinstance(e.get("file_rel"), str):
            c["file_rel"] = sidx[e["file_rel"]]
        if e.get("line_start") is not None:
            c["line_start"] = e["line_start"]
        if e.get("line_end") is not None and e["line_end"] != e.get("line_start"):
            c["line_end"] = e["line_end"]
        if e.get("code_line") is not None:
            c["code_line"] = e["code_line"]
        if e.get("source_snippet"):
            src = e["source_snippet"]
            lines = [sidx.get(line, line) for line in src.split("\n")]
            c["source_snippet"] = lines if any(isinstance(x, int) for x in lines) else src
        if e.get("literal") is not None:
            c["literal"] = e["literal"]
        if isinstance(e.get("parent"), str):
            c["parent"] = sidx[e["parent"]]
        if e.get("is_projection"):
            c["is_projection"] = True
        if e.get("is_private"):
            c["is_private"] = True
        if "in_trust_surface" in e:
            c["in_trust_surface"] = e["in_trust_surface"]
        if e.get("axioms"):
            c["axioms"] = [sidx[str(ax)] for ax in e["axioms"]]
        if e.get("pp"):
            c["pp"] = e["pp"]
        if e.get("doc"):
            c["doc"] = e["doc"]
        if e.get("reqs"):
            c["reqs"] = [sidx[r] for r in e["reqs"]]
        if e.get("flows"):
            c["flows"] = [sidx[fl] for fl in e["flows"]]
        if e.get("refs"):
            c["refs"] = [
                [sidx[r[0]], r[1], r[2], r[4]] if r[3] == r[1] else [sidx[r[0]], r[1], r[2], r[3], r[4]]
                for r in e["refs"]
            ]
        compacted[name] = c

    wire = {"_v": 2, "_s": stab, "d": compacted}
    payload = json.dumps(wire, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    return f'<script id="symbol-index" type="application/json">{payload}</script>'


def render_glossary(ctx: RenderCtx) -> str:
    if not ctx.glossary:
        return ""
    rows: list[str] = []
    for g in sorted(ctx.glossary, key=lambda x: str(x.get("term", "")).lower()):
        lean = str(g.get("lean", ""))
        entry = ctx.symbol_index.get(lean, {})
        short = entry.get("user_name") or lean
        sym_attr = f' data-sym="{esc(lean)}"' if lean in ctx.symbol_index else ""
        aliases = ", ".join(str(a) for a in g.get("aliases") or [])
        rows.append(
            f'<li><button type="button" class="gloss-item"{sym_attr} data-term="{esc(str(g.get("term", "")))}" '
            f'data-lean="{esc(short)}" title="{esc(aliases)}">'
            f'<span class="gloss-term">{esc(str(g.get("term", "")))}</span>'
            f'<span class="gloss-kind">{esc(str(g.get("kind", "")))}</span>'
            f'<code class="gloss-lean">{esc(short)}</code></button></li>'
        )
    filter_input = (
        '<input type="search" class="glossary-filter" placeholder="Filter glossary..." '
        'aria-label="Filter glossary terms">'
    )
    return (
        '<details class="glossary" id="glossary"><summary>Glossary <span class="count">'
        f'{len(rows)}</span></summary><div class="glossary-panel">{filter_input}<ul>{"".join(rows)}</ul></div></details>'
    )


# ---------------------------------------------------------------------------
# Pipeline
# ---------------------------------------------------------------------------


def _extract_oasis_notices_text(oasis_dir: Path) -> str:
    title_tex = oasis_dir / "title.tex"
    if not title_tex.is_file():
        return ""
    raw = title_tex.read_text(encoding="utf-8")
    m = re.search(r"\\oasisnoticelabel\{Notices\}(.*?)\\end\{titlepage\}", raw, re.S)
    if not m:
        return ""
    body = m.group(1)
    body = re.sub(r"\\href\{([^}]+)\}\{([^}]+)\}", r"\2 (\1)", body)
    body = re.sub(r"\\url\{([^}]+)\}", r"\1", body)
    body = body.replace("\\\\", "")
    lines = [line.rstrip() for line in body.splitlines()]
    return "\n".join(lines).strip()


_LICENSE_NOTICE_RE = re.compile(
    r"\b(copyright|licen[cs]e|redistribution|permission|spdx|all rights reserved|notice)\b", re.I
)


def _extract_c_file_notice(path: Path) -> str:
    """Extract a leading C block comment only when it contains a license/copyright notice."""
    if not path.is_file():
        return ""
    raw = path.read_text(encoding="utf-8")
    m = re.search(r"/\*(.*?)\*/", raw, re.S)
    if not m:
        return ""
    cleaned = [re.sub(r"^\s*\*\s?", "", line).rstrip() for line in m.group(1).splitlines()]
    text = "\n".join(cleaned).strip()
    if not text or not _LICENSE_NOTICE_RE.search(text):
        return ""
    return text


def _extract_virtio_queue_header_notice(oasis_dir: Path) -> str:
    return _extract_c_file_notice(oasis_dir / "virtio-queue.h")


def render_footer_notices(
    oasis_dir: Path | None = None,
    oasis_meta: dict[str, Any] | None = None,
    sentences_doc: dict[str, Any] | None = None,
) -> str:
    src_dir = oasis_dir if oasis_dir is not None else (PKG_DIR / "third_party" / "virtio-spec")
    meta = oasis_meta if isinstance(oasis_meta, dict) else oasis_tex.OASIS_PIN
    tag = str(meta.get("tag") or "v1.4")
    repo_url = str(meta.get("repository") or "https://github.com/oasis-tcs/virtio-spec").removesuffix(".git")
    repo_label = repo_url.removeprefix("https://github.com/").removeprefix("http://github.com/")

    ordered_files = _ordered_oasis_files(meta, sentences_doc)
    tex_files = [fn for fn, _ in ordered_files if fn.endswith(".tex")]
    c_files = [fn for fn, _ in ordered_files if fn.endswith((".h", ".c"))]

    oasis_notice = _extract_oasis_notices_text(src_dir)
    details_parts: list[str] = []
    notice_sources: list[str] = []
    if oasis_notice:
        notice_sources.append("OASIS VIRTIO 1.4")
        details_parts.append(
            '<h4>OASIS VIRTIO 1.4 Specification Notices</h4>'
            f'<pre class="notice-text">{esc(oasis_notice)}</pre>'
        )
    for c_fname in c_files:
        c_notice = _extract_c_file_notice(src_dir / c_fname)
        if c_notice:
            notice_sources.append(c_fname)
            details_parts.append(
                f"<h4>{esc(c_fname)} Notice</h4>"
                f'<pre class="notice-text">{esc(c_notice)}</pre>'
            )

    details_html = ""
    if details_parts:
        summary_sources = " &amp; ".join(esc(s) for s in notice_sources)
        details_html = (
            '<details class="notice-fold">'
            f"<summary>Third-party notices ({summary_sources})</summary>"
            f'{"".join(details_parts)}'
            "</details>"
        )

    quoted_parts: list[str] = []
    if tex_files:
        tex_codes = ", ".join(f"<code>{esc(fn)}</code>" for fn in tex_files)
        quoted_parts.append(f"specification text ({tex_codes})")
    if c_files:
        c_codes = ", ".join(f"<code>{esc(fn)}</code>" for fn in c_files)
        quoted_parts.append(f"C definitions ({c_codes})")
    quoted_clause = " and ".join(quoted_parts) if quoted_parts else "specification text"

    return (
        '<footer class="site-footer">'
        "<p>"
        "<strong>LeanVirtio</strong> specification, proofs, and viewer: "
        "Copyright 2026 Google LLC, licensed under the "
        '<a href="https://www.apache.org/licenses/LICENSE-2.0" rel="noopener noreferrer">'
        "Apache License, Version 2.0</a>. "
        f"Quoted OASIS VIRTIO 1.4 {quoted_clause} are "
        f"reproduced verbatim from the pinned <code>{esc(repo_label)}</code> "
        f"(<code>{esc(tag)}</code>) specification to comment on and assist in implementation."
        "</p>"
        f"{details_html}"
        "</footer>"
    )


def ensure_trace_payload(pkg_dir: Path = PKG_DIR, *, refresh: bool = False) -> tuple[dict[str, Any], dict[str, Any]]:
    if (pkg_dir / "traceability" / "ledgers").is_dir():
        build_dir = pkg_dir / "build"
        requirements_path = pkg_dir / "traceability" / "ledgers"
    elif (pkg_dir / "requirements").is_dir():
        build_dir = pkg_dir / "build"
        requirements_path = pkg_dir / "requirements"
    else:
        trace_dir = (pkg_dir / "spec" / "trace") if (pkg_dir / "spec" / "trace").is_dir() else (pkg_dir / "trace")
        build_dir = trace_dir / "build"
        requirements_path = trace_dir / "requirements"
    export_path = build_dir / "export.json"
    sentences_path = build_dir / "sentences.json"
    oasis_dir = pkg_dir / "third_party" / "virtio-spec"

    oasis_err = getattr(oasis_tex, "OasisParseError", ValueError)
    try:
        oasis_tex.ensure_sentences_file(oasis_dir, sentences_path)
    except (FileNotFoundError, ValueError, oasis_err) as exc:
        raise BuildError(f"failed to generate {sentences_path}: {exc}") from exc

    if refresh or not export_path.is_file():
        env = os.environ.copy()
        elan_bin = Path.home() / ".elan" / "bin"
        if elan_bin.is_dir():
            env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
        b_res = subprocess.run(
            ["lake", "build"],
            cwd=str(pkg_dir),
            env=env,
            capture_output=True,
            text=True,
        )
        if b_res.returncode != 0:
            raise BuildError(f"`lake build` failed:\n{b_res.stderr}\n{b_res.stdout}")
        res = subprocess.run(
            ["lake", "exe", "trace_export", "--out", str(export_path)],
            cwd=str(pkg_dir),
            env=env,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise BuildError(f"`lake exe trace_export` failed:\n{res.stderr}\n{res.stdout}")

    errors, trace_payload = check_trace.verify_all(
        lean_root=pkg_dir,
        oasis_dir=oasis_dir,
        sentences_path=sentences_path,
        requirements_path=requirements_path,
        export_path=export_path,
    )
    if errors:
        raise BuildError("Traceability validation failed:\n  - " + "\n  - ".join(errors))

    trace_out = build_dir / "trace.json"
    serialized = json.dumps(trace_payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    if not trace_out.is_file() or trace_out.read_text(encoding="utf-8") != serialized:
        trace_out.parent.mkdir(parents=True, exist_ok=True)
        trace_out.write_text(serialized, encoding="utf-8")
    sentences_doc = json.loads(sentences_path.read_text(encoding="utf-8"))
    return sentences_doc, trace_payload


def _assert_domain_registry_parity() -> None:
    """Fail closed if `build_site.py` domain tables drift from `check_trace.CANONICAL_DOMAINS`."""
    expected = set(check_trace.CANONICAL_DOMAINS)
    if set(DOMAIN_ORDER) != expected or set(DOMAIN_META.keys()) != expected:
        raise BuildError(
            "Viewer domain registry drift: "
            f"CANONICAL_DOMAINS={sorted(expected)}, "
            f"DOMAIN_ORDER={sorted(DOMAIN_ORDER)}, "
            f"DOMAIN_META={sorted(DOMAIN_META.keys())}"
        )


def _assert_chapter5_book_coverage(
    sentences_doc: dict[str, Any],
    book: BookModel,
) -> None:
    """Fail closed if any Chapter 5 device section `§5.<k>` present in `sentences_doc` is missing
    from `ch-5` of the rendered Spec-Book model."""
    ch5_dev_nums: set[int] = set()
    for sec in sentences_doc.get("sections", ()):
        num = str(sec.get("number") or sec.get("label") or "").strip().lstrip("§").strip()
        m = re.match(r"^5\.(\d+)(?:\.|$)", num)
        if m:
            ch5_dev_nums.add(int(m.group(1)))
    if not ch5_dev_nums:
        return
    nodes = book.nodes or {}
    ch5 = nodes.get("ch-5")
    if not isinstance(ch5, dict):
        raise BuildError(
            f"Chapter 5 sections {sorted(ch5_dev_nums)} present in sentences_doc but `ch-5` missing from Spec-Book"
        )
    ch5_children = set(ch5.get("children") or ())
    missing = [f"sec-5-{k}" for k in sorted(ch5_dev_nums) if f"sec-5-{k}" not in nodes or f"sec-5-{k}" not in ch5_children]
    if missing:
        raise BuildError(
            f"Chapter 5 device sections missing from Spec-Book navigation: {missing}"
        )


def build_page(
    sentences_doc: dict[str, Any],
    trace_payload: dict[str, Any],
    template_path: Path = TEMPLATE_PATH,
) -> str:
    if not template_path.is_file():
        raise BuildError(f"missing viewer HTML template: {template_path}")

    _assert_domain_registry_parity()
    ctx = RenderCtx(trace_payload)
    book = build_book_model(sentences_doc, trace_payload, ctx)
    _assert_chapter5_book_coverage(sentences_doc, book)
    cards_html = [render_requirement_card(r, ctx, book=book) for r in trace_payload["requirements"]]

    _toc_flows, flows_html = render_flows_view(trace_payload, ctx, book=book)
    _toc_oasis, oasis_html = render_full_oasis_view(sentences_doc, trace_payload, ctx, book=book)
    _toc_ambs, ambs_html = render_ambiguities_view(trace_payload, ctx, book=book)
    book_nav_html = render_book_nav(book)
    book_index_html = render_book_index_json(book)

    page = template_path.read_text(encoding="utf-8")
    replacements = {
        "<!-- HEADER_SUBTITLE -->": render_header_subtitle(sentences_doc, trace_payload),
        "<!-- BOOK_NAV -->": book_nav_html,
        "<!-- REQS_CONTENT -->": "".join(cards_html),
        "<!-- FLOWS_CONTENT -->": flows_html,
        "<!-- OASIS_CONTENT -->": oasis_html,
        "<!-- AMBS_CONTENT -->": ambs_html,
        "<!-- GLOSSARY -->": render_glossary(ctx),
        "<!-- FOOTER_NOTICES -->": render_footer_notices(
            oasis_meta=trace_payload.get("oasis"), sentences_doc=sentences_doc
        ),
        "<!-- SYMBOL_INDEX -->": render_symbol_index_json(ctx),
        "<!-- BOOK_INDEX -->": book_index_html,
    }
    for marker, val in replacements.items():
        if marker not in page:
            raise BuildError(f"template.html missing marker {marker}")
        page = page.replace(marker, val, 1)
    return page


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build the LeanVirtio Specification Viewer.")
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=DEFAULT_OUTPUT_DIR,
        help="output directory for index.html (default: dist)",
    )
    parser.add_argument(
        "--refresh",
        action="store_true",
        help="rebuild Lean targets and regenerate build/export.json even if cached",
    )
    args = parser.parse_args(argv)
    try:
        sentences_doc, trace_payload = ensure_trace_payload(PKG_DIR, refresh=args.refresh)
        page = build_page(sentences_doc, trace_payload, TEMPLATE_PATH)
    except BuildError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    out_dir = args.output_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    out_file = out_dir / "index.html"
    out_file.write_text(page, encoding="utf-8")
    print(f"wrote {out_file}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
