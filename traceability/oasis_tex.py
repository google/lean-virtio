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

"""Deterministic OASIS VIRTIO 1.4 LaTeX / C header parser and sentence extractor.

Reads the pinned OASIS sources in the `third_party/virtio-spec/` git submodule and extracts a
deterministic sentence and definition inventory (`build/sentences.json`) with hierarchical
condition context.
"""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import re
import sys
from dataclasses import dataclass
from html import escape as esc
from pathlib import Path
from typing import Any

TRACEABILITY_DIR = Path(__file__).resolve().parent
PKG_ROOT = TRACEABILITY_DIR.parent
OASIS_DIR = PKG_ROOT / "third_party" / "virtio-spec"
BUILD_DIR = PKG_ROOT / "build"
SENTENCES_PATH = BUILD_DIR / "sentences.json"

OASIS_PIN: dict[str, Any] = {
    "repository": "https://github.com/oasis-tcs/virtio-spec.git",
    "commit": "917e900e0246b7fe21cdde795b0e566dd4f57d8d",
    "tag": "v1.4-cs01",
    "title": "Virtual I/O Device (VIRTIO) Version 1.4",
    "note": (
        "All fourteen pinned OASIS VIRTIO 1.4 CS01 sources are verified by SHA-256 against "
        "the third_party/virtio-spec submodule at commit 917e900e0246b7fe21cdde795b0e566dd4f57d8d."
    ),
    "files": {
        "split-ring.tex": {
            "section": "2.7",
            "sha256": "5aaf9d321d94486b4238407c622680dbb0ad370289f9a741f91b6ff759f2a84b",
        },
        "packed-ring.tex": {
            "section": "2.8",
            "sha256": "bb88229c37989817fff052a20bad15f8015bd4d8b07255c9e6f97a4b278978de",
        },
        "virtio-queue.h": {
            "section": "Appendix A",
            "sha256": "c1af7e32d4d233afed6c7b915c2519801c48ea69627b2b7415b0af1446fb1b88",
        },
        "content.tex": {
            "section": "2.1-2.6, 2.9, 2.11, 3, 4, 6",
            "sha256": "7bc00ec42f630141c99882fb93bc47bbe3383f3fff51075af50520c330c49518",
        },
        "transport-pci.tex": {
            "section": "4.1",
            "sha256": "85461bae3184c716ffe0fe6b4d5aabf85ec16a58ff5f6ee42080eb9e37692232",
        },
        "transport-mmio.tex": {
            "section": "4.2",
            "sha256": "22b28fd435a2b980cba36bf93c0c32cf6147387fc0dc159192826ed2746554aa",
        },
        "notifications-data-le.c": {
            "section": "4.1.5.2",
            "sha256": "407885789d337f7d954d27e95b3617105d7cb4040ee62941d49a2c575f10a5cc",
        },
        "notifications-le.c": {
            "section": "4.2.2, 4.2.3.3",
            "sha256": "e0dc87fbbdde1b66f994ebbdee5519d33b9ecbfdbeffe04056bbd4f6f612026a",
        },
        "device-types/console/description.tex": {
            "section": "5.3",
            "sha256": "531d42f15d5838aafc93e01378e85353016eb4c5d4c571aae887d8b94550a8c2",
        },
        "device-types/console/driver-conformance.tex": {
            "section": "7.2.6",
            "sha256": "ddbfc25fca301478f1fb5ea2472341a80e10c664f96f8063be0edcca5caf22d8",
        },
        "device-types/console/device-conformance.tex": {
            "section": "7.3.6",
            "sha256": "c732638b47437c4c4254848b83ee5c9a42464a6817f20cd3e91da5e34a0b0199",
        },
        "device-types/entropy/description.tex": {
            "section": "5.4",
            "sha256": "2cd8856f502e542d97096cdfd444a633bae773e59055d620d88a9ec658af136c",
        },
        "device-types/entropy/driver-conformance.tex": {
            "section": "7.2.7",
            "sha256": "cefc59e96dcff2c7d191598463237bad0e9646a5c040bbfb69d607d210d082fd",
        },
        "device-types/entropy/device-conformance.tex": {
            "section": "7.3.7",
            "sha256": "e4f69d698075ecfca3d4a19bca5dbc680d43baaccfb6db7f6fb2b7cebf02a86d",
        },
    },
}

RFC2119_RE = re.compile(
    r"\b(MUST NOT|SHOULD NOT|SHALL NOT|MUST|SHOULD|SHALL|MAY|REQUIRED|RECOMMENDED|OPTIONAL)\b"
)
MUST_RFC2119 = frozenset({"MUST", "MUST NOT", "SHALL", "SHALL NOT", "REQUIRED"})
SHOULD_RFC2119 = frozenset({"SHOULD", "SHOULD NOT", "RECOMMENDED"})
MAY_RFC2119 = frozenset({"MAY", "OPTIONAL"})
RFC2119_DIRECTION: dict[str, str] = {
    "MUST": "must",
    "SHALL": "must",
    "REQUIRED": "must",
    "MUST NOT": "must_not",
    "SHALL NOT": "must_not",
    "SHOULD": "should",
    "RECOMMENDED": "should",
    "SHOULD NOT": "should_not",
    "MAY": "may",
    "OPTIONAL": "may",
}
LOWERCASE_SHOULD_RE = re.compile(r"\bshould\b")
DESC_BINDING_RE = re.compile(
    r"\b(must|should|always a power of 2|maximum Queue Size value is 32768|initialized to 1|zero-initialized)\b"
)
SENTENCE_SPLIT_RE = re.compile(r"(?<=[.!?])\s+(?=[A-Z(])")
BLOCK_TAGS = {
    "p",
    "li",
    "br",
    "tr",
    "td",
    "th",
    "dt",
    "dd",
    "div",
    "pre",
    "ul",
    "ol",
    "dl",
    "table",
    "caption",
}
ENTITY_RE = re.compile(r"&(#\d+|#x[0-9a-fA-F]+|[A-Za-z]+);")

HEADING_RE = re.compile(
    r"\\(?:(section|subsection|subsubsection|paragraph|subparagraph)\*?\{"
    r"|(drivernormative|devicenormative)\{\\(section|subsection|subsubsection|paragraph|subparagraph)\}\s*\{"
    r"|conformance\{\\(section|subsection|subsubsection|paragraph|subparagraph)\}\s*\{)"
)
LEVELS = {
    "section": 0,
    "subsection": 1,
    "subsubsection": 2,
    "paragraph": 3,
    "subparagraph": 4,
}

CHAPTER_EVENT_RE = re.compile(
    r"\\(?:(chapter|section|subsection|subsubsection|paragraph|subparagraph)(\*?)\{"
    r"|(drivernormative|devicenormative)\{\\(section|subsection|subsubsection|paragraph|subparagraph)\}\s*\{"
    r"|input\{([^}]+)\})"
)
CHAPTER_LEVELS = {
    "chapter": 0,
    "section": 1,
    "subsection": 2,
    "subsubsection": 3,
    "paragraph": 4,
    "subparagraph": 5,
}
# Chapters in `content.tex` whose contents are skipped (chapter counter still advances).
SKIPPED_CONTENT_CHAPTERS = frozenset({5})  # Chapter 5: Device Types
# Top-level `\section` count inside each `\input{...}` referenced from included chapters of
# `content.tex`. Files in `OASIS_PIN["files"]` stay in their own file entries; out-of-transport
# `\input`s advance counters without emitting sections.
INPUT_SECTION_DELTAS: dict[str, int] = {
    "split-ring.tex": 1,  # §2.7 (pinned separately)
    "packed-ring.tex": 1,  # §2.8 (pinned separately)
    "shared-mem.tex": 1,  # §2.10 (out of transport scope)
    "admin.tex": 2,  # §2.12, §2.13 (out of transport scope)
    "device-parts.tex": 1,  # §2.14 (out of transport scope)
    "transport-pci.tex": 1,  # §4.1 (pinned separately)
    "transport-mmio.tex": 1,  # §4.2 (pinned separately)
    "transport-ccw.tex": 1,  # §4.3 (out of transport scope)
}
# Standalone `.c` listing files pinned for `\lstinputlisting{...}` embedding (not emitted as
# duplicate top-level `c_header` sections).
EMBEDDED_LISTING_FILES = frozenset({"notifications-data-le.c", "notifications-le.c"})

WALK_TOKEN_RE = re.compile(r"\\begin\{|\\lstinputlisting(?:\[[^\]]*\])?\s*\{")
MANDATORY_BRACED_CMDS = frozenset(
    {
        "field",
        "emph",
        "textit",
        "textbf",
        "ref",
        "nameref",
        "label",
        "index",
        "footnote",
        "url",
        "cline",
        "caption",
    }
)
TABULARX_WIDTH_RE = re.compile(
    r"^\s*(?:(?:\d+(?:\.\d+)?)?\\(?:textwidth|linewidth|columnwidth|hsize)|"
    r"\d+(?:\.\d+)?(?:pt|em|ex|in|cm|mm|px))\s*$"
)


class OasisParseError(Exception):
    pass


def norm_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def slugify(s: str) -> str:
    slug = re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")
    return slug or "root"


def read_braced(s: str, i: int) -> tuple[str, int]:
    if i >= len(s) or s[i] != "{":
        raise OasisParseError(f"expected '{{' in LaTeX near: {s[i:i + 40]!r}")
    depth = 0
    j = i
    while j < len(s):
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1 : j], j + 1
        j += 1
    raise OasisParseError("unbalanced braces in LaTeX source")


def strip_tex_comments(text: str) -> str:
    out: list[str] = []
    in_listing = False
    for line in text.split("\n"):
        if "\\begin{lstlisting}" in line:
            in_listing = True
        if not in_listing:
            line = re.sub(r"(?<!\\)%.*$", "", line)
        if "\\end{lstlisting}" in line:
            in_listing = False
        out.append(line)
    return "\n".join(out)


def remove_labels(text: str) -> str:
    out: list[str] = []
    i = 0
    for m in re.finditer(r"\\label\s*\{", text):
        if m.start() < i:
            continue
        out.append(text[i : m.start()])
        _, i = read_braced(text, m.end() - 1)
    out.append(text[i:])
    return "".join(out)


def remove_macro_defs(text: str) -> str:
    """Strip top-level `\\newcommand` / `\\renewcommand` definitions so macro templates never leak."""
    out: list[str] = []
    i = 0
    n = len(text)
    pat = re.compile(r"\\(?:re)?newcommand\*?")
    while i < n:
        m = pat.search(text, i)
        if m is None:
            out.append(text[i:])
            break
        out.append(text[i : m.start()])
        j = m.end()
        while j < n and text[j].isspace():
            j += 1
        if j < n and text[j] == "{":
            _, j = read_braced(text, j)
        elif j < n and text[j] == "\\":
            nm = re.match(r"\\(?:[A-Za-z]+|.)", text[j:])
            if nm is None:
                raise OasisParseError(f"malformed macro name near: {text[j:j + 30]!r}")
            j += len(nm.group(0))
        else:
            raise OasisParseError(f"expected macro name after \\newcommand near: {text[j:j + 30]!r}")
        for _ in range(2):
            while j < n and text[j].isspace():
                j += 1
            if j < n and text[j] == "[":
                end_br = text.find("]", j + 1)
                if end_br < 0:
                    raise OasisParseError("unterminated optional [...] in \\newcommand")
                j = end_br + 1
            else:
                break
        while j < n and text[j].isspace():
            j += 1
        _, i = read_braced(text, j)
    return "".join(out)


def _load_pinned_listing(fname: str, oasis_dir: Path = OASIS_DIR) -> str:
    """Load an external source file referenced by `\\lstinputlisting{...}`, failing closed unless
    the file is pinned in `OASIS_PIN["files"]` and matches its pinned SHA-256 digest."""
    meta = OASIS_PIN["files"].get(fname)
    if meta is None:
        raise OasisParseError(
            f"unpinned \\lstinputlisting{{{fname}}} (must be pinned in OASIS_PIN['files'])"
        )
    path = oasis_dir / fname
    if not path.is_file():
        raise OasisParseError(
            f"missing pinned listing file third_party/virtio-spec/{fname} "
            "(run `git submodule update --init`)"
        )
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != meta["sha256"]:
        raise OasisParseError(
            f"third_party/virtio-spec/{fname}: sha256 {digest} does not match pinned {meta['sha256']}"
        )
    return data.decode("utf-8")


def math_inner(s: str) -> str:
    out: list[str] = []
    i = 0
    while i < len(s):
        c = s[i]
        if c == "^":
            i += 1
            if i < len(s) and s[i] == "{":
                inner, i = read_braced(s, i)
            else:
                inner, i = s[i : i + 1], i + 1
            out.append(f"<sup>{math_inner(inner)}</sup>")
        elif c == "\\":
            m = re.match(r"\\([A-Za-z]+|.)", s[i:])
            assert m is not None
            name = m.group(1)
            i += len(m.group(0))
            if name == "field" and i < len(s) and s[i] == "{":
                arg, i = read_braced(s, i)
                out.append(f"<code>{math_inner(arg)}</code>")
                continue
            out.append(
                {
                    "_": "_",
                    "cdot": "·",
                    "times": "×",
                    "le": "≤",
                    "ge": "≥",
                    "ldots": "…",
                    " ": " ",
                }.get(name, esc(name) if len(name) == 1 else "")
            )
        elif c in "{}":
            i += 1
        else:
            out.append(esc(c))
            i += 1
    return "".join(out)


def render_math(s: str) -> str:
    return f'<span class="math">{math_inner(s)}</span>'


def _skip_optional_bracket(s: str, i: int) -> int:
    n = len(s)
    j = i
    while j < n and s[j] in " \t":
        j += 1
    if j < n and s[j] == "[":
        end_br = s.find("]", j + 1)
        if end_br < 0:
            raise OasisParseError(f"unterminated '[' in LaTeX near: {s[j:j + 40]!r}")
        return end_br + 1
    return i


def render_inline(s: str, *, oasis_dir: Path = OASIS_DIR) -> str:
    out: list[str] = []
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "\\":
            m = re.match(r"\\([A-Za-z]+)\*?|\\(.)", s[i:])
            assert m is not None
            if m.group(2) is not None:
                ch = m.group(2)
                i += 2
                out.append(
                    "<br>" if ch == "\\" else esc(ch) if ch in "&_%#${}" else " " if ch == " " else ""
                )
                continue
            name = m.group(1)
            i += len(m.group(0))
            if name == "multirow":
                # \multirow[vpos]{nrows}[bigstruts]{width}[vmove]{text}
                i = _skip_optional_bracket(s, i)
                while i < n and s[i] in " \t":
                    i += 1
                _, i = read_braced(s, i)  # nrows
                i = _skip_optional_bracket(s, i)
                while i < n and s[i] in " \t":
                    i += 1
                _, i = read_braced(s, i)  # width
                i = _skip_optional_bracket(s, i)
                while i < n and s[i] in " \t":
                    i += 1
                content, i = read_braced(s, i)
                out.append(render_inline(content, oasis_dir=oasis_dir))
                continue
            if name == "lstinputlisting":
                i = _skip_optional_bracket(s, i)
                while i < n and s[i] in " \t":
                    i += 1
                inc_name, i = read_braced(s, i)
                out.append(render_code_block(_load_pinned_listing(inc_name.strip(), oasis_dir)))
                continue
            if name == "hyperref" and i < n and s[i] == "[":
                i = s.index("]", i) + 1
            arg: str | None = None
            if i < n and s[i] == "{":
                arg, i = read_braced(s, i)
            elif name in MANDATORY_BRACED_CMDS:
                ws_i = i
                while ws_i < n and s[ws_i] in " \t":
                    ws_i += 1
                if ws_i < n and s[ws_i] == "{":
                    arg, i = read_braced(s, ws_i)
            if name == "field":
                out.append(f"<code>{render_inline(arg or '', oasis_dir=oasis_dir)}</code>")
            elif name in ("emph", "textit"):
                out.append(f"<em>{render_inline(arg or '', oasis_dir=oasis_dir)}</em>")
            elif name == "em":
                if arg is not None:
                    out.append(f"<em>{render_inline(arg, oasis_dir=oasis_dir)}</em>")
            elif name == "textbf":
                out.append(f"<strong>{render_inline(arg or '', oasis_dir=oasis_dir)}</strong>")
            elif name == "bf":
                if arg is not None:
                    out.append(f"<strong>{render_inline(arg, oasis_dir=oasis_dir)}</strong>")
            elif name == "url":
                out.append(f"<code>{esc(arg or '')}</code>")
            elif name == "newline":
                out.append("<br>")
            elif name == "ref":
                out.append(
                    f'<em class="xref">{esc((arg or "").split(":", 1)[-1].split("/")[-1].strip())}</em>'
                )
            elif name in (
                "nameref",
                "label",
                "index",
                "hline",
                "cline",
                "endfirsthead",
                "endhead",
                "endfoot",
                "endlastfoot",
            ):
                pass
            elif name == "footnote":
                out.append(f'<span class="fn">({render_inline(arg or "", oasis_dir=oasis_dir)})</span>')
            elif name == "ldots":
                out.append("…")
            elif arg is not None:
                out.append(render_inline(arg, oasis_dir=oasis_dir))
        elif c == "{":
            grp_m = re.match(r"\{\s*\\(em|bf)(?![A-Za-z])\s*", s[i:])
            if grp_m:
                grp_body, next_i = read_braced(s, i)
                inner = re.sub(r"^\s*\\(?:em|bf)(?![A-Za-z])\s*", "", grp_body, count=1)
                tag = "em" if grp_m.group(1) == "em" else "strong"
                out.append(f"<{tag}>{render_inline(inner, oasis_dir=oasis_dir)}</{tag}>")
                i = next_i
            else:
                i += 1
        elif c == "}":
            i += 1
        elif c == "$":
            j = s.index("$", i + 1)
            out.append(render_math(s[i + 1 : j]))
            i = j + 1
        elif s.startswith("``", i):
            out.append("“")
            i += 2
        elif s.startswith("''", i):
            out.append("”")
            i += 2
        elif s.startswith("---", i):
            out.append("—")
            i += 3
        elif s.startswith("--", i):
            out.append("–")
            i += 2
        elif c == "~":
            out.append("&nbsp;")
            i += 1
        else:
            out.append(esc(c))
            i += 1
    return "".join(out)


def find_env_end(s: str, start: int) -> tuple[str, int, int]:
    m = re.match(r"\\begin\{([A-Za-z*]+)\}", s[start:])
    assert m is not None
    name = m.group(1)
    body_start = start + len(m.group(0))
    depth = 1
    for t in re.finditer(r"\\(begin|end)\{([A-Za-z*]+)\}", s[body_start:]):
        depth += 1 if t.group(1) == "begin" else -1
        if depth == 0:
            return name, body_start, body_start + t.end()
    raise OasisParseError(f"unterminated \\begin{{{name}}}")


def split_top_level_items(body: str) -> list[str]:
    items: list[str] = []
    depth = 0
    last: int | None = None
    for t in re.finditer(r"\\(begin|end)\{[A-Za-z*]+\}|\\item\b", body):
        tok = t.group(0)
        if tok.startswith("\\begin"):
            depth += 1
        elif tok.startswith("\\end"):
            depth -= 1
        elif depth == 0:
            if last is not None:
                items.append(body[last : t.start()])
            last = t.end()
    if last is not None:
        items.append(body[last:])
    return items


def expand_mmio_table_macros(s: str) -> str:
    """Expand OASIS MMIO `\\mmioreg[5]` and `\\mmiodreg[7]` register-table macros into standard
    two-column LaTeX table rows matching `transport-mmio.tex`."""
    out: list[str] = []
    i = 0
    n = len(s)
    pat = re.compile(r"\\(mmiodreg|mmioreg)(?![A-Za-z])")
    while i < n:
        m = pat.search(s, i)
        if m is None:
            out.append(s[i:])
            break
        out.append(s[i : m.start()])
        macro = m.group(1)
        argc = 7 if macro == "mmiodreg" else 5
        j = m.end()
        args: list[str] = []
        for _ in range(argc):
            while j < n and s[j].isspace():
                j += 1
            arg, j = read_braced(s, j)
            args.append(arg)
        if macro == "mmioreg":
            name, fn, offset, direction, desc = args
            desc_part = f" \\newline {desc}" if desc.strip() else ""
            out.append(
                f"{{\\field{{{name}}}}} \\newline {offset} \\newline {direction} & "
                f"\\textbf{{{fn}}}{desc_part} \\\\"
            )
        else:
            name_hi, name_lo, fn, off_hi, off_lo, direction, desc = args
            desc_part = f" \\newline {desc}" if desc.strip() else ""
            out.append(
                f"{{\\field{{{name_hi}}}}} \\newline {off_hi} \\newline "
                f"{{\\field{{{name_lo}}}}} \\newline {off_lo} \\newline {direction} & "
                f"\\textbf{{{fn}}}{desc_part} \\\\"
            )
        i = j
    return "".join(out)


def render_table_cell(cell: str, *, oasis_dir: Path = OASIS_DIR) -> str:
    """Render a table cell that may contain nested environments (`note`, `description`, `itemize`,
    `enumerate`) or `\\lstinputlisting{...}` alongside inline LaTeX."""
    if "\\begin{" not in cell and "\\lstinputlisting" not in cell:
        return render_inline(norm_ws(cell), oasis_dir=oasis_dir)

    out: list[str] = []
    i = 0
    while True:
        m = WALK_TOKEN_RE.search(cell, i)
        if m is None:
            tail = norm_ws(cell[i:])
            if tail:
                out.append(render_inline(tail, oasis_dir=oasis_dir))
            return "".join(out)
        head = norm_ws(cell[i : m.start()])
        if head:
            out.append(render_inline(head, oasis_dir=oasis_dir))
        j = m.start()
        if cell.startswith("\\lstinputlisting", j):
            inc_name, end = read_braced(cell, m.end() - 1)
            out.append(render_code_block(_load_pinned_listing(inc_name.strip(), oasis_dir)))
            i = end
            continue
        name, body_start, end = find_env_end(cell, j)
        body = cell[body_start : end - len(f"\\end{{{name}}}")]
        if name == "note":
            inner = render_table_cell(body, oasis_dir=oasis_dir)
            if inner:
                out.append(f'<div class="spec-note"><em>Note:</em> {inner}</div>')
        elif name == "description":
            parts: list[str] = []
            for item in split_top_level_items(body):
                dm = re.match(r"\s*\[([^\]]*)\]", item)
                lbl = render_inline(norm_ws(dm.group(1)), oasis_dir=oasis_dir) if dm else ""
                rest = item[dm.end() :] if dm else item
                dd = render_table_cell(rest, oasis_dir=oasis_dir)
                if lbl:
                    parts.append(f"<dt>{lbl}</dt>")
                if dd:
                    parts.append(f"<dd>{dd}</dd>")
            if parts:
                out.append(f'<dl>{"".join(parts)}</dl>')
        elif name in ("itemize", "enumerate"):
            tag = "ul" if name == "itemize" else "ol"
            lis = "".join(
                f"<li>{render_table_cell(item, oasis_dir=oasis_dir)}</li>"
                for item in split_top_level_items(body)
                if item.strip()
            )
            if lis:
                out.append(f"<{tag}>{lis}</{tag}>")
        elif name == "lstlisting":
            out.append(render_code_block(body))
        else:
            out.append(render_table_cell(body, oasis_dir=oasis_dir))
        i = end


def render_tabular(body: str, *, oasis_dir: Path = OASIS_DIR) -> str:
    s = body.strip()
    # Optional table placement specifier (e.g. [t], [c]) before column spec.
    if s.startswith("["):
        end_br = s.find("]")
        if end_br > 0 and s[end_br + 1 :].lstrip().startswith("{"):
            s = s[end_br + 1 :].lstrip()
    # Strip column spec (handles nested braces such as {p{0.2\textwidth}p{0.7\textwidth}},
    # and strips both width + colspec for tabularx{\textwidth}{|X|...|}).
    if s.startswith("{"):
        first_arg, idx = read_braced(s, 0)
        rest = s[idx:].lstrip()
        if TABULARX_WIDTH_RE.match(first_arg) and rest.startswith("{"):
            _, idx2 = read_braced(rest, 0)
            s = rest[idx2:]
        else:
            s = rest

    s = remove_labels(s)
    # Remove repeated continuation headers in longtable (\endfirsthead ... \endhead).
    s = re.sub(r"\\endfirsthead\b.*?\\endhead\b", "", s, flags=re.S)
    s = re.sub(r"\\(?:endfirsthead|endhead|endfoot|endlastfoot)\b", "", s)

    # Extract \caption{...} cleanly into HTML <caption>.
    caption_html = ""
    cap_m = re.search(r"\\caption\s*\{", s)
    if cap_m is not None:
        cap_text, cap_end = read_braced(s, cap_m.end() - 1)
        cap_rendered = render_inline(norm_ws(cap_text), oasis_dir=oasis_dir)
        if cap_rendered:
            caption_html = f"<caption>{cap_rendered}</caption>"
        s = s[: cap_m.start()] + s[cap_end:]

    s = expand_mmio_table_macros(s)

    rows = []
    for row in s.split("\\\\"):
        row = re.sub(r"\\cline\{[^}]*\}", "", row.replace("\\hline", "")).strip()
        if row:
            cells = "".join(
                f"<td>{render_table_cell(c, oasis_dir=oasis_dir)}</td>"
                for c in re.split(r"(?<!\\)&", row)
            )
            rows.append(f"<tr>{cells}</tr>")
    return f'<table class="spec-table">{caption_html}{"".join(rows)}</table>'


def plain_text(h: str) -> str:
    chars: list[str] = []

    def emit(ch: str) -> None:
        if ch.isspace():
            if not chars or chars[-1] == " ":
                return
            ch = " "
        chars.append(ch)

    i = 0
    while i < len(h):
        if h[i] == "<":
            j = h.index(">", i) + 1
            tag = re.match(r"</?([a-zA-Z0-9]+)", h[i:j])
            name = tag.group(1).lower() if tag else ""
            if name == "sup" and h[i + 1] != "/":
                emit("^")
            elif name in BLOCK_TAGS:
                emit(" ")
            i = j
        elif h[i] == "&" and (m := ENTITY_RE.match(h, i)):
            for ch in html.unescape(m.group(0)):
                emit(ch.replace("\xa0", " "))
            i = m.end()
        else:
            emit(h[i])
            i += 1
    while chars and chars[-1] == " ":
        chars.pop()
    return "".join(chars)


def sec_label(number: str) -> str:
    return f"§{number}" if number[:1].isdigit() else number


def _section_sort_key(sec: Section) -> tuple[int, tuple[int, ...], str]:
    if sec.number and sec.number[0].isdigit():
        return (0, tuple(int(p) for p in sec.number.split(".")), sec.file)
    return (1, (), sec.number)


@dataclass
class Section:
    file: str
    number: str
    tex_label: str
    title: str
    line: int
    raw_body: str
    section_kind: str  # "driver_normative" | "device_normative" | "descriptive" | "c_header"

    @property
    def label(self) -> str:
        return sec_label(self.number)


def parse_tex(fname: str, base: str, raw: str) -> list[Section]:
    text = strip_tex_comments(raw)
    heads: list[tuple[int, int, int, str, str, str]] = []
    for m in HEADING_RE.finditer(text):
        if m.group(1):
            level = LEVELS[m.group(1)]
            title, end = read_braced(text, m.end() - 1)
            ws_end = re.compile(r"\s*").match(text, end).end()
            if text.startswith("\\label{", ws_end):
                raw_lbl, end = read_braced(text, ws_end + len("\\label"))
                lbl = slugify(raw_lbl.split("/")[-1])
            else:
                lbl = slugify(plain_text(render_inline(norm_ws(title))))
            kind = "descriptive"
        elif m.group(2):
            level = LEVELS[m.group(3)]
            title, end = read_braced(text, m.end() - 1)
            raw_lbl, end = read_braced(text, re.compile(r"\s*").match(text, end).end())
            is_drv = m.group(2) == "drivernormative"
            actor = "Driver" if is_drv else "Device"
            kind = "driver_normative" if is_drv else "device_normative"
            lbl = ("drv-" if is_drv else "dev-") + slugify(raw_lbl.split("/")[-1])
            title = f"{actor} Requirements: {title}"
        else:
            level = 0
            title, end = read_braced(text, m.end() - 1)
            ws_end = re.compile(r"\s*").match(text, end).end()
            if text.startswith("\\label{", ws_end):
                raw_lbl, end = read_braced(text, ws_end + len("\\label"))
                lbl = slugify(raw_lbl.split("/")[-1])
            else:
                lbl = slugify(plain_text(render_inline(norm_ws(title))))
            kind = "descriptive"
        heads.append((m.start(), end, level, norm_ws(title), kind, lbl))

    sections: list[Section] = []
    counters = [0, 0, 0, 0, 0]
    seen_slugs: dict[str, int] = {}
    for k, (start, end, level, title, kind, lbl) in enumerate(heads):
        counters[level] += 1
        for d in range(level + 1, 5):
            counters[d] = 0
        number = ".".join([base] + [str(c) for c in counters[1 : level + 1]])
        seen_slugs[lbl] = seen_slugs.get(lbl, 0) + 1
        unique_lbl = lbl if seen_slugs[lbl] == 1 else f"{lbl}-{seen_slugs[lbl]}"
        body_end = heads[k + 1][0] if k + 1 < len(heads) else len(text)
        clean_body = remove_macro_defs(remove_labels(text[end:body_end]))
        sections.append(
            Section(
                file=fname,
                number=number,
                tex_label=unique_lbl,
                title=plain_text(render_inline(title)),
                line=text.count("\n", 0, start) + 1,
                raw_body=clean_body,
                section_kind=kind,
            )
        )
    return sections


def parse_content_tex(fname: str, raw: str, *, initial_chapter: int = 1) -> list[Section]:
    """Selectively parse multi-chapter `content.tex` with counter-preserving `\\input{...}` walk.

    Chapter 1 is `introduction.tex`, so `content.tex` starts with `initial_chapter=1` (making its
    first `\\chapter` Chapter 2). Out-of-transport chapters (Chapter 5: Device Types) and `\\input`
    files (`split-ring.tex`, `packed-ring.tex`, `shared-mem.tex`, `admin.tex`, `transport-pci.tex`,
    `transport-mmio.tex`, `transport-ccw.tex`) accurately advance chapter/section counters without
    emitting duplicate or out-of-scope sections under `content.tex`.
    """
    text = strip_tex_comments(raw)
    events: list[tuple[str, int, int, Any]] = []
    for m in CHAPTER_EVENT_RE.finditer(text):
        if m.group(5) is not None:
            events.append(("input", m.start(), m.end(), m.group(5).strip()))
            continue
        if m.group(1) is not None:
            starred = m.group(2) == "*"
            level = CHAPTER_LEVELS[m.group(1)]
            title, end = read_braced(text, m.end() - 1)
            ws_end = re.compile(r"\s*").match(text, end).end()
            if text.startswith("\\label{", ws_end):
                raw_lbl, end = read_braced(text, ws_end + len("\\label"))
                lbl = slugify(raw_lbl.split("/")[-1])
            else:
                lbl = slugify(plain_text(render_inline(norm_ws(title))))
            events.append(("heading", m.start(), end, (level, norm_ws(title), "descriptive", lbl, starred)))
        else:
            level = CHAPTER_LEVELS[m.group(4)]
            title, end = read_braced(text, m.end() - 1)
            raw_lbl, end = read_braced(text, re.compile(r"\s*").match(text, end).end())
            is_drv = m.group(3) == "drivernormative"
            actor = "Driver" if is_drv else "Device"
            kind = "driver_normative" if is_drv else "device_normative"
            lbl = ("drv-" if is_drv else "dev-") + slugify(raw_lbl.split("/")[-1])
            title = f"{actor} Requirements: {title}"
            events.append(("heading", m.start(), end, (level, norm_ws(title), kind, lbl, False)))

    sections: list[Section] = []
    counters = [initial_chapter, 0, 0, 0, 0, 0]
    seen_slugs: dict[str, int] = {}
    for k, (ev_kind, start, end, payload) in enumerate(events):
        body_end = events[k + 1][1] if k + 1 < len(events) else len(text)
        if ev_kind == "input":
            if counters[0] in SKIPPED_CONTENT_CHAPTERS:
                continue
            target = payload if payload.endswith(".tex") else f"{payload}.tex"
            if target not in INPUT_SECTION_DELTAS:
                raise OasisParseError(
                    f"unexpected \\input{{{payload}}} in {fname} (chapter {counters[0]})"
                )
            delta = INPUT_SECTION_DELTAS[target]
            counters[1] += delta
            for d in range(2, 6):
                counters[d] = 0
            if target in OASIS_PIN["files"] and delta == 1:
                expected_sec = f"{counters[0]}.{counters[1]}"
                pinned_sec = OASIS_PIN["files"][target]["section"]
                if expected_sec != pinned_sec:
                    raise OasisParseError(
                        f"{fname}: \\input{{{target}}} landed at §{expected_sec}, "
                        f"expected pinned §{pinned_sec}"
                    )
            trailing = remove_labels(text[end:body_end]).strip()
            if trailing:
                raise OasisParseError(
                    f"{fname}: unexpected prose after \\input{{{payload}}}: {trailing[:60]!r}"
                )
            continue

        level, title, kind, lbl, starred = payload
        if starred:
            continue
        counters[level] += 1
        for d in range(level + 1, 6):
            counters[d] = 0
        if counters[0] in SKIPPED_CONTENT_CHAPTERS:
            continue
        number = ".".join(str(counters[d]) for d in range(level + 1))
        seen_slugs[lbl] = seen_slugs.get(lbl, 0) + 1
        unique_lbl = lbl if seen_slugs[lbl] == 1 else f"{lbl}-{seen_slugs[lbl]}"
        clean_body = remove_macro_defs(remove_labels(text[end:body_end]))
        sections.append(
            Section(
                file=fname,
                number=number,
                tex_label=unique_lbl,
                title=plain_text(render_inline(title)),
                line=text.count("\n", 0, start) + 1,
                raw_body=clean_body,
                section_kind=kind,
            )
        )
    return sections


def parse_c_header(fname: str, label: str, raw: str) -> list[Section]:
    return [
        Section(
            file=fname,
            number=label,
            tex_label="virtio-queue-h",
            title=fname,
            line=1,
            raw_body=raw,
            section_kind="c_header",
        )
    ]


def load_oasis(oasis_dir: Path = OASIS_DIR) -> tuple[dict[str, str], dict[str, list[Section]]]:
    digests: dict[str, str] = {}
    docs: dict[str, list[Section]] = {}
    for fname, meta in OASIS_PIN["files"].items():
        path = oasis_dir / fname
        if not path.exists():
            raise OasisParseError(
                f"missing pinned OASIS file third_party/virtio-spec/{fname} "
                "(run `git submodule update --init`)"
            )
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if digest != meta["sha256"]:
            raise OasisParseError(
                f"third_party/virtio-spec/{fname}: sha256 {digest} does not match pinned {meta['sha256']}"
            )
        digests[fname] = digest
        if fname in EMBEDDED_LISTING_FILES:
            continue
        raw = data.decode("utf-8")
        if fname == "content.tex":
            docs[fname] = parse_content_tex(fname, raw, initial_chapter=1)
        elif fname.endswith(".tex"):
            docs[fname] = parse_tex(fname, meta["section"], raw)
        else:
            docs[fname] = parse_c_header(fname, meta["section"], raw)
    return digests, docs


def _enumerate_label(depth: int, k: int) -> str:
    """LaTeX default `enumerate` label of item `k` (1-based) at nesting `depth` (0-based): `1.` and
    `(a)`. The pinned sources nest `enumerate` two deep; anything deeper fails closed."""
    if depth == 0:
        return f"{k}."
    if depth == 1 and k <= 26:
        return f"({chr(ord('a') + k - 1)})"
    raise OasisParseError(f"unsupported `enumerate` item {k} at nesting depth {depth + 1}")


def _walk_tex_units(
    text: str,
    ctx_stack: tuple[str, ...] = (),
    enum_depth: int = 0,
    *,
    oasis_dir: Path = OASIS_DIR,
) -> list[tuple[str, tuple[str, ...], str, str, tuple[str, ...]]]:
    """Yield `(unit_kind, context_tuple, plain_text, raw_body, ordinals)` from a clean LaTeX body.

    `raw_body` is the untouched LaTeX environment body for `table` / `code` units (used by
    `extract_rich_display_map`) and the empty string for `prose` units. `ordinals` holds the
    `enumerate` item labels that open at this unit, outermost first (`("1.",)`, `("(a)",)`, or
    `("3.", "(a)")` when a nested list opens an item), and is empty otherwise; it is display-only
    and never enters a sentence id or hash.
    """
    units: list[tuple[str, tuple[str, ...], str, str, tuple[str, ...]]] = []
    last_lead: str | None = None

    def flush_paras(chunk: str) -> None:
        nonlocal last_lead
        for p in re.split(r"\n\s*\n", chunk):
            if not p.strip():
                continue
            pt = plain_text(render_inline(norm_ws(p), oasis_dir=oasis_dir))
            if not pt:
                continue
            units.append(("prose", ctx_stack, pt, "", ()))
            last_frag = SENTENCE_SPLIT_RE.split(pt)[-1].strip()
            if pt.endswith(":") or (not pt.endswith((".", "!", "?", ";")) and bool(RFC2119_RE.search(last_frag))):
                last_lead = pt
            else:
                last_lead = None

    i = 0
    while True:
        m = WALK_TOKEN_RE.search(text, i)
        if m is None:
            flush_paras(text[i:])
            return units
        j = m.start()
        flush_paras(text[i:j])
        if text.startswith("\\lstinputlisting", j):
            inc_name, end = read_braced(text, m.end() - 1)
            raw_code = _load_pinned_listing(inc_name.strip(), oasis_dir)
            pt = norm_ws(raw_code)
            if pt:
                units.append(("code", ctx_stack, pt, raw_code, ()))
            last_lead = None
            i = end
            continue
        name, body_start, end = find_env_end(text, j)
        body = text[body_start : end - len(f"\\end{{{name}}}")]
        if name == "enumerate":
            next_ctx = ctx_stack + ((last_lead,) if last_lead else ())
            for k, item in enumerate(split_top_level_items(body), start=1):
                sub = _walk_tex_units(item, next_ctx, enum_depth + 1, oasis_dir=oasis_dir)
                if sub:
                    kind0, ctx0, pt0, raw0, ord0 = sub[0]
                    sub[0] = (kind0, ctx0, pt0, raw0, (_enumerate_label(enum_depth, k),) + ord0)
                units.extend(sub)
            last_lead = None
        elif name == "itemize":
            next_ctx = ctx_stack + ((last_lead,) if last_lead else ())
            for item in split_top_level_items(body):
                units.extend(_walk_tex_units(item, next_ctx, enum_depth, oasis_dir=oasis_dir))
            last_lead = None
        elif name == "description":
            next_ctx = ctx_stack + ((last_lead,) if last_lead else ())
            for item in split_top_level_items(body):
                dm = re.match(r"\s*\[([^\]]*)\]", item)
                lbl = plain_text(render_inline(dm.group(1), oasis_dir=oasis_dir)) if dm else ""
                rest = item[dm.end() :] if dm else item
                item_ctx = next_ctx + ((lbl,) if lbl else ())
                units.extend(_walk_tex_units(rest, item_ctx, enum_depth, oasis_dir=oasis_dir))
            last_lead = None
        elif name == "note":
            units.extend(_walk_tex_units(body, ctx_stack + ("Note:",), enum_depth, oasis_dir=oasis_dir))
            last_lead = None
        elif name in ("tabular", "tabularx", "longtable"):
            pt = plain_text(render_tabular(body, oasis_dir=oasis_dir))
            if pt:
                units.append(("table", ctx_stack, pt, body, ()))
            last_lead = None
        elif name == "lstlisting":
            pt = norm_ws(body)
            if pt:
                units.append(("code", ctx_stack, pt, body, ()))
            last_lead = None
        else:
            units.extend(_walk_tex_units(body, ctx_stack, enum_depth, oasis_dir=oasis_dir))
            last_lead = None
        i = end


def _iter_sentence_records(
    docs: dict[str, list[Section]],
    *,
    oasis_dir: Path = OASIS_DIR,
) -> tuple[list[dict[str, Any]], list[tuple[dict[str, Any], str, tuple[str, ...]]]]:
    """Return `(sections_meta, [(sentence_record, raw_body, ordinals), ...])` in deterministic order.

    `raw_body` is the layout-preserving source of `table` / `code` units and `""` for prose.
    `ordinals` are the display-only `enumerate` labels of the record (see `_walk_tex_units`);
    when the first sentence of an item is not emitted (an un-modal lead-in ending in `:`), its
    labels move to the next emitted record of the same section.
    Sentence ids are assigned here exactly once, so every consumer shares the same ids.
    """
    records: list[tuple[dict[str, Any], str, tuple[str, ...]]] = []
    sections_meta: list[dict[str, Any]] = []
    seen_ids: dict[str, int] = {}

    ordered_sections = sorted(
        (sec for secs in docs.values() for sec in secs),
        key=_section_sort_key,
    )
    for sec in ordered_sections:
        sections_meta.append(
            {
                "file": sec.file,
                "number": sec.number,
                "label": sec.label,
                "tex_label": sec.tex_label,
                "title": sec.title,
                "line": sec.line,
                "section_kind": sec.section_kind,
            }
        )
        if sec.section_kind == "c_header":
            for b_idx, chunk in enumerate(re.split(r"\n\s*\n", sec.raw_body)):
                txt = norm_ws(chunk)
                if not txt or "BSD licensed" in txt:
                    continue
                h_in = f"{sec.file}|{sec.tex_label}|c_block|{b_idx}|{txt}"
                sha = hashlib.sha256(h_in.encode("utf-8")).hexdigest()
                sid = f"{sec.file}:{sec.tex_label}#{sha[:8]}"
                assert sid not in seen_ids, f"collision on {sid}"
                seen_ids[sid] = 1
                records.append(
                    (
                        {
                            "id": sid,
                            "file": sec.file,
                            "section": sec.number,
                            "section_label": sec.label,
                            "section_title": sec.title,
                            "section_kind": sec.section_kind,
                            "unit_kind": "code",
                            "context": "",
                            "text": txt,
                            "sha256": sha,
                            "rfc2119": [],
                            "required": False,
                        },
                        chunk,
                        (),
                    )
                )
            continue

        pending_ord: tuple[str, ...] = ()
        for unit_kind, ctx_tuple, unit_text, raw_body, unit_ord in _walk_tex_units(
            sec.raw_body, oasis_dir=oasis_dir
        ):
            ctx_str = " ".join(ctx_tuple)
            pending_ord += unit_ord
            if unit_kind in ("table", "code"):
                h_in = f"{sec.file}|{sec.tex_label}|{unit_kind}|{ctx_str}|{unit_text}"
                sha = hashlib.sha256(h_in.encode("utf-8")).hexdigest()
                base_id = f"{sec.file}:{sec.tex_label}#{sha[:8]}"
                seen_ids[base_id] = seen_ids.get(base_id, 0) + 1
                sid = base_id if seen_ids[base_id] == 1 else f"{base_id}-{seen_ids[base_id]}"
                records.append(
                    (
                        {
                            "id": sid,
                            "file": sec.file,
                            "section": sec.number,
                            "section_label": sec.label,
                            "section_title": sec.title,
                            "section_kind": sec.section_kind,
                            "unit_kind": unit_kind,
                            "context": ctx_str,
                            "text": unit_text,
                            "sha256": sha,
                            "rfc2119": [],
                            "required": False,
                        },
                        raw_body,
                        pending_ord,
                    )
                )
                pending_ord = ()
                continue

            for raw_sent in SENTENCE_SPLIT_RE.split(unit_text):
                sent = raw_sent.strip()
                if not sent:
                    continue
                kws = RFC2119_RE.findall(sent)
                inherited_kws: list[str] = []
                if not kws and ctx_tuple and "Note:" not in ctx_tuple:
                    inherited_kws = RFC2119_RE.findall(ctx_str)
                eff_kws = kws or inherited_kws
                is_norm_sec = sec.section_kind in ("driver_normative", "device_normative")
                if is_norm_sec:
                    req = bool(eff_kws)
                else:
                    req = bool(eff_kws or DESC_BINDING_RE.search(sent))
                # Exclude lead-in colons that have no RFC-2119 modal keyword of their own
                # (preventing inherited outer list modals from turning inner lead-ins into requirements).
                if sent.endswith(":") and not kws:
                    continue
                h_in = f"{sec.file}|{sec.tex_label}|prose|{ctx_str}|{sent}"
                sha = hashlib.sha256(h_in.encode("utf-8")).hexdigest()
                base_id = f"{sec.file}:{sec.tex_label}#{sha[:8]}"
                seen_ids[base_id] = seen_ids.get(base_id, 0) + 1
                sid = base_id if seen_ids[base_id] == 1 else f"{base_id}-{seen_ids[base_id]}"
                records.append(
                    (
                        {
                            "id": sid,
                            "file": sec.file,
                            "section": sec.number,
                            "section_label": sec.label,
                            "section_title": sec.title,
                            "section_kind": sec.section_kind,
                            "unit_kind": "prose",
                            "context": ctx_str,
                            "text": sent,
                            "sha256": sha,
                            "rfc2119": kws,
                            "required": req,
                        },
                        "",
                        pending_ord,
                    )
                )
                pending_ord = ()
    return sections_meta, records


def extract_sentences_payload(oasis_dir: Path = OASIS_DIR) -> dict[str, Any]:
    digests, docs = load_oasis(oasis_dir)
    sections_meta, records = _iter_sentence_records(docs, oasis_dir=oasis_dir)
    sentences = [rec for rec, _raw, _ord in records]

    norm_req = sum(
        1
        for s in sentences
        if s["required"] and s["section_kind"] in ("driver_normative", "device_normative")
    )
    desc_req = sum(
        1 for s in sentences if s["required"] and s["section_kind"] == "descriptive"
    )
    return {
        "schema_version": 1,
        "oasis": OASIS_PIN,
        "file_digests": digests,
        "counts": {
            "total_units": len(sentences),
            "required_total": norm_req + desc_req,
            "required_normative": norm_req,
            "required_descriptive": desc_req,
        },
        "sections": sections_meta,
        "sentences": sentences,
    }


def extract_inherited_rfc2119(sentence: dict[str, Any]) -> list[str]:
    """Return RFC 2119 keywords inherited from the trailing list lead-in sentence of `context`.

    Only applies when the unit carries no explicit RFC 2119 keyword and is not inside a `Note:`
    context. Using the trailing sentence avoids pulling unrelated enclosing obligations (for
    example §2.2.1's preceding sentence before the list lead-in).
    """
    if sentence.get("rfc2119"):
        return []
    ctx = str(sentence.get("context") or "")
    if not ctx or "Note:" in ctx:
        return []
    lead = SENTENCE_SPLIT_RE.split(ctx)[-1].strip()
    return RFC2119_RE.findall(lead)


def extract_sentence_modal_spans(sentence: dict[str, Any]) -> list[dict[str, Any]]:
    """Classify explicit and inherited RFC 2119 modal spans for a single sentence record.

    Each entry is a dict with `keyword`, `direction` (`must`, `must_not`, `should`, `should_not`,
    `may`), `strength` (`must`, `should`, `may`), `source` (`explicit` or `inherited`), `role`
    (`duty`, `qualifying_may`, or `permission`), and `(start, end)` offsets in `text` (`None` for
    inherited spans). A `MAY` / `OPTIONAL` keyword in a sentence that also has a `must` or
    `should` span is classified as `qualifying_may` rather than a standalone duty.
    """
    text = str(sentence.get("text") or "")
    explicit_matches = list(RFC2119_RE.finditer(text))
    if explicit_matches:
        raw: list[tuple[str, str, int | None, int | None]] = [
            (m.group(0), "explicit", m.start(), m.end()) for m in explicit_matches
        ]
    else:
        raw = [(kw, "inherited", None, None) for kw in extract_inherited_rfc2119(sentence)]

    has_duty = any(kw in MUST_RFC2119 or kw in SHOULD_RFC2119 for kw, _, _, _ in raw)
    spans: list[dict[str, Any]] = []
    for kw, source, start, end in raw:
        if kw in MUST_RFC2119:
            strength, role = "must", "duty"
        elif kw in SHOULD_RFC2119:
            strength, role = "should", "duty"
        else:
            strength = "may"
            role = "qualifying_may" if has_duty else "permission"
        spans.append(
            {
                "keyword": kw,
                "direction": RFC2119_DIRECTION[kw],
                "strength": strength,
                "source": source,
                "role": role,
                "start": start,
                "end": end,
            }
        )
    return spans


def is_lowercase_should_unit(sentence: dict[str, Any]) -> bool:
    """Return True for descriptive prose units using lowercase `should` without RFC 2119 keywords.

    Keeps non-RFC-2119 prose recommendations (e.g. §2.8.6, §2.8.10) distinct from uppercase
    RFC 2119 `SHOULD` obligations and avoids matching subjunctive English inside normative clauses.
    """
    if sentence.get("section_kind") != "descriptive":
        return False
    if sentence.get("rfc2119") or extract_inherited_rfc2119(sentence):
        return False
    return bool(LOWERCASE_SHOULD_RE.search(str(sentence.get("text") or "")))


def render_code_block(raw: str) -> str:
    """Render a verbatim code body as `<pre class="oasis-code-block"><code>…</code></pre>`.

    Original newlines and relative indentation are preserved; common leading indentation is
    removed and leading/trailing blank lines are stripped. The content is HTML-escaped so that
    `plain_text(render_code_block(raw)) == norm_ws(raw)` holds.
    """
    lines = raw.replace("\r\n", "\n").replace("\t", "    ").split("\n")
    while lines and not lines[0].strip():
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    indents = [len(ln) - len(ln.lstrip(" ")) for ln in lines if ln.strip()]
    cut = min(indents) if indents else 0
    body = "\n".join(ln[cut:].rstrip() for ln in lines)
    return f'<pre class="oasis-code-block"><code>{esc(body, quote=False)}</code></pre>'


def extract_rich_display_map(oasis_dir: Path = OASIS_DIR) -> dict[str, str]:
    """Return {sentence_id: display_html} for table and code units only.

    Prose units are never included. Ids are the very same ids emitted by
    `extract_sentences_payload` (both walk `_iter_sentence_records`), and for every entry
    `plain_text(display_html) == sentence["text"]` holds (layout-only enrichment).
    """
    _digests, docs = load_oasis(oasis_dir)
    _sections_meta, records = _iter_sentence_records(docs, oasis_dir=oasis_dir)
    out: dict[str, str] = {}
    for rec, raw, _ord in records:
        kind = rec["unit_kind"]
        if kind == "table":
            out[rec["id"]] = render_tabular(raw, oasis_dir=oasis_dir)
        elif kind == "code":
            out[rec["id"]] = render_code_block(raw)
    return out


def extract_list_ordinals(oasis_dir: Path = OASIS_DIR) -> dict[str, list[str]]:
    """Return {sentence_id: enumerate labels, outermost first} for the first emitted unit of
    every `enumerate` item (`["1."]`, `["(a)"]`, `["5.", "(a)"]`).

    Display-only: the labels are derived from the pinned LaTeX structure, are not part of
    `sentences.json`, and never enter a sentence id or hash.
    """
    _digests, docs = load_oasis(oasis_dir)
    _sections_meta, records = _iter_sentence_records(docs, oasis_dir=oasis_dir)
    return {rec["id"]: list(ordinals) for rec, _raw, ordinals in records if ordinals}


def verify_upstream_dir(upstream_dir: Path, oasis_dir: Path = OASIS_DIR) -> list[str]:
    """Verify that pinned files in `oasis_dir` are byte-for-byte identical to `upstream_dir`
    and match the pinned SHA-256 digests in `OASIS_PIN`."""
    errors: list[str] = []
    if not upstream_dir.is_dir():
        return [f"upstream OASIS directory does not exist: {upstream_dir}"]
    for fname, meta in sorted(OASIS_PIN["files"].items()):
        pinned_path = oasis_dir / fname
        up_path = upstream_dir / fname
        if not pinned_path.is_file():
            errors.append(f"missing pinned OASIS file: {pinned_path}")
            continue
        if not up_path.is_file():
            errors.append(f"missing upstream OASIS file: {up_path}")
            continue
        pinned_sha = hashlib.sha256(pinned_path.read_bytes()).hexdigest()
        up_sha = hashlib.sha256(up_path.read_bytes()).hexdigest()
        expected_sha = meta["sha256"]
        if pinned_sha != expected_sha:
            errors.append(
                f"{fname}: pinned sha256 {pinned_sha} != OASIS_PIN sha256 {expected_sha}"
            )
        if up_sha != pinned_sha:
            errors.append(
                f"{fname}: upstream sha256 {up_sha} != pinned sha256 {pinned_sha}"
            )
    return errors


def ensure_sentences_file(
    oasis_dir: Path = OASIS_DIR,
    sentences_path: Path = SENTENCES_PATH,
) -> Path:
    """Ensure `sentences_path` exists and matches deterministic extraction from `oasis_dir`."""
    payload = extract_sentences_payload(oasis_dir)
    rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    if not sentences_path.is_file() or sentences_path.read_text(encoding="utf-8") != rendered:
        sentences_path.parent.mkdir(parents=True, exist_ok=True)
        sentences_path.write_text(rendered, encoding="utf-8")
    return sentences_path


def main() -> int:
    ap = argparse.ArgumentParser(description="Extract deterministic OASIS sentence inventory.")
    ap.add_argument("--write", action="store_true", help="Write build/sentences.json")
    ap.add_argument("--check", action="store_true", help="Verify build/sentences.json is up to date")
    ap.add_argument(
        "--verify-upstream-submodule",
        type=Path,
        default=None,
        help="Verify third_party/virtio-spec/* are byte-identical to an upstream OASIS checkout directory",
    )
    args = ap.parse_args()

    if args.verify_upstream_submodule is not None:
        up_errs = verify_upstream_dir(args.verify_upstream_submodule)
        if up_errs:
            for e in up_errs:
                print(f"ERROR: {e}", file=sys.stderr)
            return 1
        print(
            f"OK: third_party/virtio-spec/* verified byte-identical to upstream checkout ({len(OASIS_PIN['files'])} files)."
        )
        if not args.write and not args.check:
            return 0

    payload = extract_sentences_payload()
    rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"

    if args.write:
        SENTENCES_PATH.parent.mkdir(parents=True, exist_ok=True)
        SENTENCES_PATH.write_text(rendered, encoding="utf-8")
        c = payload["counts"]
        print(
            f"Wrote {SENTENCES_PATH.relative_to(PKG_ROOT)}: "
            f"{c['required_normative']} normative + {c['required_descriptive']} descriptive-binding "
            f"= {c['required_total']} required sentences ({c['total_units']} total units)."
        )
        return 0

    if args.check:
        if not SENTENCES_PATH.exists():
            print(
                f"ERROR: missing {SENTENCES_PATH} (run `python3 -B traceability/oasis_tex.py --write`)",
                file=sys.stderr,
            )
            return 1
        if SENTENCES_PATH.read_text(encoding="utf-8") != rendered:
            print(f"ERROR: {SENTENCES_PATH} is out of date with third_party/virtio-spec/*", file=sys.stderr)
            return 1
        print("OK: build/sentences.json matches pinned OASIS sources.")
        return 0

    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main())
