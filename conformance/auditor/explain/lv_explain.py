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

"""lv-explain: cite the OASIS VIRTIO 1.4 clause behind every oracle verdict.

`lv_explain` joins four sources that already ship in this repository into one
all-layer citation catalog:

* the oracle's queue clause catalog (`clauseCatalog`, ids `0 .. 63`) and its
  fault / reason encodings, parsed from `LeanVirtio/Oracle/Virtqueue/{Clauses,Session}.lean`;
* the transport and device error tags emitted by
  `LeanVirtio/Oracle/{Transport,Device}/Eval.lean`;
* the requirement ledgers `traceability/ledgers/*.toml` (requirement ids, sentence ids,
  ambiguity records);
* the verbatim OASIS sentence inventory produced by `traceability/oasis_tex.py`
  from the pinned `third_party/virtio-spec` sources.

Every mapping carries an explicit `mapping` basis:

* `exact`          the oracle clause name is a ledger requirement id;
* `prefix`         the longest dotted prefix of the clause name is a ledger requirement id;
* `section`        no requirement is named; the oracle-declared OASIS section is cited and
                   ledger requirements with sentences in that section are listed as
                   `candidates` (never silently chosen);
* `ledger-mention` an error constructor or wire tag is named verbatim in a ledger record;
* `unmapped`       nothing derivable; reported honestly, never guessed.

The catalog is Lean-free and oracle-free. When `--oracle` is passed, the queue clause
catalog (ids, names, oracle sections) comes from the running oracle's `CLAUSE_CATALOG`
command instead of `Clauses.lean`; `catalog --verify-oracle` cross-checks the two.

Requires Python 3.11+ (`tomllib`). Oracle quirk helpers shared with the auditor
(`resolve_oracle`, notification clause, zero-length policy stand-in, constants) live in
`conformance/auditor/audit/lv_audit.py` and are imported from there.

Library use::

    import lv_explain
    lv_explain.explain({"layer": "queue", "ring": "split", "outcome": 3,
                        "clauses": [22, 6, 63, 51], "err": 32,
                        "reason": "used_len_exceeds_writable_cap"})
    lv_explain.explain_clause(22)
"""

from __future__ import annotations

import argparse
import collections
import functools
import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Iterable

if sys.version_info < (3, 11):  # `tomllib`
    if __name__ == "__main__":
        sys.stderr.write("lv_explain.py: Python 3.11+ is required\n")
        sys.exit(2)
    raise ImportError("lv_explain requires Python 3.11+ (tomllib)")

import tomllib  # noqa: E402

SCHEMA = "lv-explain-catalog-v1"
EXPLANATION_SCHEMA = "lv-explain-v1"

EXPLAIN_DIR = Path(__file__).resolve().parent
AUDITOR_DIR = EXPLAIN_DIR.parent
REPO_ROOT = EXPLAIN_DIR.parents[2]
AUDIT_DIR = AUDITOR_DIR / "audit"


def _load_audit_module() -> Any:
    """Import `conformance/auditor/audit/lv_audit.py` without double-loading when it is `__main__`."""
    main_mod = sys.modules.get("__main__")
    main_file = getattr(main_mod, "__file__", None)
    if main_file:
        try:
            if Path(main_file).resolve() == (AUDIT_DIR / "lv_audit.py").resolve():
                return main_mod
        except OSError:
            pass
    if str(AUDIT_DIR) not in sys.path:
        sys.path.insert(0, str(AUDIT_DIR))
    import lv_audit  # noqa: E402
    return lv_audit


# The auditor is the canonical home of the oracle client and of the oracle quirk fixes
# (clause 63 / notification clause, fault 20 stand-in, confinement clauses); never keep a
# second copy here.
_audit = _load_audit_module()

DEFAULT_ORACLE = _audit.DEFAULT_ORACLE
CONFINEMENT_CLAUSE_NAMES = _audit.CONFINEMENT_CLAUSE_NAMES

SENTENCES_UNAVAILABLE_HINT = (
    "OASIS sentence text unavailable; run 'git submodule update --init' to enable verbatim "
    "citations")


class ExplainError(ValueError):
    """Malformed input or an unusable oracle (CLI exit code 2)."""

LEDGERS: tuple[tuple[str, str], ...] = (
    ("virtqueue", "queue"),
    ("transport", "transport"),
    ("device_console", "device"),
    ("device_entropy", "device"),
)

CLAUSE_EMPTY = _audit.CLAUSE_EMPTY
OUTCOME_NAMES = _audit.OUTCOME_NAMES

OUTCOME_TEXT = {
    0: "conformant step",
    1: "the driver violated the protocol and the device tolerated it",
    2: "the device's observable behaviour violates a normative OASIS rule",
    3: "the device broke a host-safety or consumer contract (memory confinement, used.len, or notification)",
    4: "the oracle could not interpret the step (protocol / encoding error)",
}

RFC2119_ORDER = ("MUST NOT", "MUST", "SHALL NOT", "SHALL", "REQUIRED", "SHOULD NOT", "SHOULD",
                 "RECOMMENDED", "MAY", "OPTIONAL")

MODALITY_TO_RFC2119 = {
    "must": "MUST",
    "must_not": "MUST NOT",
    "should": "SHOULD",
    "should_not": "SHOULD NOT",
    "may": "MAY",
    "descriptive": "",
}

# Mapping-basis vocabulary (documented in SCORECARD_FORMAT.md).
MAPPING_EXACT = "exact"
MAPPING_PREFIX = "prefix"
MAPPING_SECTION = "section"
MAPPING_LEDGER = "ledger-mention"
MAPPING_UNMAPPED = "unmapped"


# --------------------------------------------------------------------------------------
# Viewer anchors (mirrors the deterministic anchor helpers of `tools/viewer/build_site.py`).
# --------------------------------------------------------------------------------------


def req_anchor(req_id: str) -> str:
    return "#req-" + re.sub(r"[^a-zA-Z0-9_-]", "-", req_id)


def flow_anchor(flow_id: str) -> str:
    return "#flow-" + re.sub(r"[^a-zA-Z0-9_-]", "-", flow_id)


def sent_anchor(sentence_id: str) -> str:
    return "#sent-" + re.sub(r"[^a-zA-Z0-9_-]", "-", sentence_id.rsplit("#", 1)[-1])


def sec_anchor(section: str) -> str:
    raw = section.strip().lstrip("\u00a7").strip()
    slug = re.sub(r"[^a-z0-9]+", "-", raw.lower()).strip("-") or "sec"
    return f"#oasis-sec-{slug}"


def amb_anchor(amb_id: str) -> str:
    return f"#amb-{amb_id.lower()}"


def norm_section(sec: str) -> str:
    return sec.strip().lstrip("\u00a7").strip()


def section_label(sec: str) -> str:
    s = norm_section(sec)
    return f"\u00a7{s}" if s else ""


def _is_ascii_digits(s: str) -> bool:
    return bool(s) and s.isascii() and s.isdigit()


def validate_viewer_base(url: str) -> str:
    """Validate a Spec-Book Viewer URL prefix (`--viewer-base` / `LV_VIEWER_BASE`).

    Accepts `""`, `https://...`, `http://...`, or a relative path with no `:` before the
    first `/`, `?`, or `#`. Rejects whitespace, ASCII control characters, `)`, and any
    other URL scheme (e.g. `javascript:`, `data:`) with `ExplainError` (`ValueError`).
    """
    if not isinstance(url, str):
        raise ExplainError(f"invalid viewer_base: expected string, got {type(url).__name__}")
    if url == "":
        return ""
    if any(ch.isspace() or ord(ch) < 0x20 or ord(ch) == 0x7F for ch in url):
        raise ExplainError(
            f"invalid viewer_base {url!r}: whitespace and control characters are not allowed")
    if ")" in url:
        raise ExplainError(f"invalid viewer_base {url!r}: ')' is not allowed")
    prefix = re.split(r"[/?#]", url, maxsplit=1)[0]
    if ":" in prefix:
        low = url.lower()
        if low.startswith("https://"):
            rest = url[len("https://"):]
        elif low.startswith("http://"):
            rest = url[len("http://"):]
        else:
            raise ExplainError(
                f"invalid viewer_base {url!r}: only https://, http://, or relative paths are allowed")
        if not rest or rest.startswith("/"):
            raise ExplainError(f"invalid viewer_base {url!r}: missing host after URL scheme")
    return url


def _section_key(sec: str) -> tuple[int, tuple[int, ...], str]:
    """Numeric OASIS section order (`§2.7.10` after `§2.7.9`; appendices last)."""
    s = norm_section(sec)
    if s and all(_is_ascii_digits(p) for p in s.split(".")):
        return (0, tuple(int(p) for p in s.split(".")), "")
    return (1, (), s)


# --------------------------------------------------------------------------------------
# Source loaders
# --------------------------------------------------------------------------------------


def _read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def load_sentences(repo_root: Path = REPO_ROOT) -> tuple[dict[str, dict[str, Any]], dict[str, Any], str]:
    """Return ({sentence_id: record}, oasis_pin, source) for the pinned OASIS inventory.

    Prefers a generated `build/sentences.json`; otherwise runs the deterministic
    extractor of `traceability/oasis_tex.py` in-process (no file is written). Returns an empty
    map with source `"unavailable"` when the OASIS submodule is not checked out.
    """
    built = repo_root / "build" / "sentences.json"
    payload: dict[str, Any] | None = None
    source = "unavailable"
    if built.is_file():
        try:
            payload = json.loads(_read(built))
            source = "build/sentences.json"
        except (OSError, ValueError):
            payload = None
    if payload is None:
        tool = repo_root / "traceability" / "oasis_tex.py"
        oasis_dir = repo_root / "third_party" / "virtio-spec"
        if tool.is_file() and oasis_dir.is_dir() and any(oasis_dir.iterdir()):
            spec = importlib.util.spec_from_file_location("_lv_oasis_tex", tool)
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules[spec.name] = mod  # dataclasses resolve their module via sys.modules
                try:
                    spec.loader.exec_module(mod)
                    payload = mod.extract_sentences_payload(oasis_dir)
                    source = "traceability/oasis_tex.py"
                except Exception:  # noqa: BLE001 - degrade to "unavailable"
                    payload = None
                finally:
                    sys.modules.pop(spec.name, None)
    if not payload:
        return {}, {}, "unavailable"
    sentences = {s["id"]: s for s in payload.get("sentences", [])}
    pin = payload.get("oasis", {})
    return sentences, {"tag": pin.get("tag", ""), "commit": pin.get("commit", ""),
                       "title": pin.get("title", "")}, source


def load_ledgers(repo_root: Path = REPO_ROOT) -> list[tuple[str, str, dict[str, Any]]]:
    out = []
    for name, layer in LEDGERS:
        path = repo_root / "traceability" / "ledgers" / f"{name}.toml"
        with path.open("rb") as fh:
            out.append((name, layer, tomllib.load(fh)))
    return out


_CLAUSE_ENTRY_RE = re.compile(
    r'\{\s*id\s*:=\s*(\d+)\s*,\s*name\s*:=\s*"([^"]+)"\s*,\s*specSection\s*:=\s*"([^"]+)"\s*\}'
)


def parse_clause_catalog(repo_root: Path = REPO_ROOT) -> list[dict[str, Any]]:
    """Parse `clauseCatalog` from `LeanVirtio/Oracle/Virtqueue/Clauses.lean`."""
    src = _read(repo_root / "LeanVirtio" / "Oracle" / "Virtqueue" / "Clauses.lean")
    start = src.index("def clauseCatalog")
    end = src.index("\n]", start)
    body = src[start:end]
    out = [
        {"id": int(m.group(1)), "name": m.group(2), "oracle_section": m.group(3)}
        for m in _CLAUSE_ENTRY_RE.finditer(body)
    ]
    out.sort(key=lambda e: e["id"])
    return out


def _function_body(src: str, name: str) -> str:
    m = re.search(rf"^def {re.escape(name)}\b.*$", src, re.M)
    if not m:
        raise ValueError(f"definition `{name}` not found")
    rest = src[m.end():]
    stop = re.search(r"\n\s*\n", rest)
    return rest[: stop.start()] if stop else rest


_ARM_RE = re.compile(r"^(\s*)\|\s*(?:some\s+)?\(?\s*\.(\w+)[^=]*=>\s*(.*?)\s*$")


def parse_match_arms(src: str, name: str) -> dict[tuple[str | None, str], str]:
    """Parse `| .ctor .. => rhs` arms of a Lean definition, tracking one level of nested
    `match e with` blocks. Keys are `(parent_ctor | None, ctor)`; values are raw RHS text."""
    arms: dict[tuple[str | None, str], str] = {}
    parent: str | None = None
    parent_indent = -1
    for line in _function_body(src, name).splitlines():
        m = _ARM_RE.match(line)
        if not m:
            continue
        indent, ctor, rhs = len(m.group(1)), m.group(2), m.group(3)
        if parent is not None and indent <= parent_indent:
            parent = None
        if rhs == "" or rhs.startswith("match "):
            parent, parent_indent = ctor, indent
            continue
        arms[(parent, ctor)] = rhs
    return arms


def _tag_of_rhs(rhs: str) -> str:
    m = re.match(r's?!?"([^"{]*)', rhs)
    return m.group(1).rstrip(":") if m else rhs


def parse_fault_table(repo_root: Path = REPO_ROOT) -> list[dict[str, Any]]:
    """Fault-code (`fault=` in VERDICT) decode table with oracle clause mapping."""
    sess = _read(repo_root / "LeanVirtio" / "Oracle" / "Virtqueue" / "Session.lean")
    clauses = _read(repo_root / "LeanVirtio" / "Oracle" / "Virtqueue" / "Clauses.lean")
    codes = parse_match_arms(sess, "faultReasonToU8")
    tokens = parse_match_arms(sess, "faultReasonToken")
    split_c = parse_match_arms(clauses, "splitFaultClauseId")
    packed_c = parse_match_arms(clauses, "packedFaultClauseId")
    split_sub = parse_match_arms(sess, "splitIndirectErrorToU8")
    packed_sub = parse_match_arms(sess, "packedIndirectErrorToU8")

    def num(s: str | None) -> int | None:
        return int(s) if s is not None and _is_ascii_digits(s.strip()) else None

    out = []
    for (_p, ctor), code in sorted(codes.items(), key=lambda kv: int(kv[1])):
        entry: dict[str, Any] = {
            "code": int(code),
            "constructor": ctor,
            "token": _tag_of_rhs(tokens.get((None, ctor), "")) or None,
            "split_clause": num(split_c.get((None, ctor))),
            "packed_clause": num(packed_c.get((None, ctor))),
            "sub_errors": [],
        }
        subs = split_sub if ctor == "splitChainError" else packed_sub if ctor == "packedChainError" else None
        if subs is not None:
            for (_q, sctor), scode in sorted(subs.items(), key=lambda kv: int(kv[1])):
                entry["sub_errors"].append({
                    "err": int(scode),
                    "constructor": sctor,
                    "token": _tag_of_rhs(tokens.get((ctor, sctor), "")) or None,
                    "split_clause": num(split_c.get((ctor, sctor), split_c.get((None, ctor)))),
                    "packed_clause": num(packed_c.get((ctor, sctor), packed_c.get((None, ctor)))),
                })
        out.append(entry)
    return out


_RECORD_CLAUSES_RE = re.compile(r"clauses\s*:=\s*\(")
_RECORD_REASON_RE = re.compile(r'reason\s*:=\s*(?:"([a-z0-9_]+)"|(faultReasonToken)\b)')
_RECORD_ERR_RE = re.compile(r"\berr\s*:=\s*(\d+)")


def _split_top_level(s: str) -> list[str]:
    parts, depth, cur = [], 0, []
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur).strip())
    return parts


def parse_reason_sites(repo_root: Path = REPO_ROOT) -> dict[str, dict[str, Any]]:
    """Derive `reason -> violation-site literal clauses` from verdict record literals in
    `Session.lean`. Only integer literals in a record's `clauses := (...)` tuple are kept
    (identifiers such as carried-over coverage slots are ignored). The fault-token family is
    keyed `<fault>`."""
    src = _read(repo_root / "LeanVirtio" / "Oracle" / "Virtqueue" / "Session.lean")
    sites: dict[str, dict[str, Any]] = {}
    for rm in _RECORD_REASON_RE.finditer(src):
        reason = rm.group(1) or "<fault>"
        window_start = max(src.rfind("outcome", 0, rm.start()), 0)
        window = src[window_start:rm.start()]
        cm = None
        for cm in _RECORD_CLAUSES_RE.finditer(window):
            pass
        if cm is None:
            continue
        depth, i = 1, cm.end()
        while i < len(window) and depth:
            depth += {"(": 1, ")": -1}.get(window[i], 0)
            i += 1
        items = _split_top_level(window[cm.end(): i - 1])
        em = None
        for em in _RECORD_ERR_RE.finditer(window):
            pass
        entry = sites.setdefault(reason, {"reason": reason, "err": set(), "slot_literals": set()})
        if em is not None:
            entry["err"].add(int(em.group(1)))
        for slot, item in enumerate(items[:4]):
            if _is_ascii_digits(item):
                entry["slot_literals"].add((slot, int(item)))
    return {
        k: {"reason": k, "err": sorted(v["err"]),
            "slot_literals": [list(x) for x in sorted(v["slot_literals"])]}
        for k, v in sorted(sites.items())
    }


def zero_len_standins(repo_root: Path = REPO_ROOT) -> dict[str, int]:
    """Slot-0 clause the oracle reports for fault 20 (`policyZeroLenDescriptor`) per ring
    (`lv_audit.zero_len_standin_clause`). That clause is never cited for fault 20."""
    out: dict[str, int] = {}
    for ring in ("split", "packed"):
        try:
            out[ring] = _audit.zero_len_standin_clause(ring, repo_root=repo_root)
        except TypeError:
            try:
                out[ring] = _audit.zero_len_standin_clause(ring, repo_root)
            except TypeError:
                out[ring] = _audit.zero_len_standin_clause(ring)
    return out


_TAG_FUNCS: tuple[tuple[str, str, str, str], ...] = (
    ("transport", "lifecycle", "Transport", "statusErrTag"),
    ("transport", "lifecycle", "Transport", "lifecycleErrTag"),
    ("transport", "pci", "Transport", "pciErrTag"),
    ("transport", "mmio", "Transport", "mmioErrTag"),
    ("device", "device", "Device", "deviceFaultTag"),
    ("device", "entropy", "Device", "entropyRequestErrTag"),
)


_INLINE_TAG_RE = re.compile(r'(?<![{\w])"E:([A-Z][A-Z0-9_]*)"|s?!?"(D_QFAULT|EF_QFAULT|B_INVALID)\b')


def parse_error_tags(repo_root: Path = REPO_ROOT) -> list[dict[str, Any]]:
    """Collect transport/device rejection tags (`E:<TAG>`, `D_DFAULT:<TAG>`, `EF_FAULT:<TAG>`)."""
    by_tag: dict[tuple[str, str], dict[str, Any]] = {}
    for layer, family, sub, func in _TAG_FUNCS:
        src = _read(repo_root / "LeanVirtio" / "Oracle" / sub / "Eval.lean")
        for (_p, ctor), rhs in parse_match_arms(src, func).items():
            if not rhs.startswith(('"', 's!"')):
                continue  # delegates to another tag function (e.g. `statusErrTag err`)
            tag = _tag_of_rhs(rhs)
            if tag == "OK":
                continue
            e = by_tag.setdefault((layer, tag), {"layer": layer, "tag": tag, "families": set(),
                                                 "constructors": set()})
            e["families"].add(family)
            e["constructors"].add(ctor)
    # Tags written inline (not through a `*ErrTag` function), e.g. `"E:BAD_NOTIFY_BAR"` or
    # the device queue-fault tags `s!"D_QFAULT:C{..}"`.
    for sub, layer in (("Transport", "transport"), ("Device", "device")):
        src = _read(repo_root / "LeanVirtio" / "Oracle" / sub / "Eval.lean")
        for m in _INLINE_TAG_RE.finditer(src):
            tag = m.group(1) or m.group(2)
            tag_layer = "device" if tag.endswith("QFAULT") else layer
            if any(t == tag for (_l, t) in by_tag):
                continue  # already produced by a tag function
            e = by_tag.setdefault((tag_layer, tag), {"layer": tag_layer, "tag": tag,
                                                     "families": set(), "constructors": set()})
            e["families"].add("inline")
    return [
        {"layer": e["layer"], "tag": e["tag"], "families": sorted(e["families"]),
         "constructors": sorted(e["constructors"])}
        for _k, e in sorted(by_tag.items())
    ]


# --------------------------------------------------------------------------------------
# Catalog
# --------------------------------------------------------------------------------------


def _sentence_view(sid: str, sentences: dict[str, dict[str, Any]]) -> dict[str, Any]:
    s = sentences.get(sid)
    if s is None:
        return {"id": sid, "section": None, "text": None, "rfc2119": [], "required": None,
                "anchor": sent_anchor(sid), "available": False}
    return {
        "id": sid,
        "section": s.get("section_label") or section_label(s.get("section", "")),
        "section_kind": s.get("section_kind"),
        "unit_kind": s.get("unit_kind", "prose"),
        "text": s.get("text", ""),
        "context": s.get("context", ""),
        "rfc2119": list(s.get("rfc2119", [])),
        "required": bool(s.get("required")),
        "anchor": sent_anchor(sid),
        "available": True,
    }


def _strongest_keyword(keywords: Iterable[str]) -> str:
    ks = set(keywords)
    for k in RFC2119_ORDER:
        if k in ks:
            return k
    return ""


_ALIGNMENT_SNIPPET_KEYS = frozenset({"line_text", "start_line_text", "end_line_text", "in_decl"})


def _strip_alignment_snippets(obj: Any) -> Any:
    """Drop raw Lean source alignment snippet fields before error-tag text matching."""
    if isinstance(obj, dict):
        return {k: _strip_alignment_snippets(v) for k, v in obj.items()
                if k not in _ALIGNMENT_SNIPPET_KEYS}
    if isinstance(obj, list):
        return [_strip_alignment_snippets(x) for x in obj]
    return obj


class Catalog:
    """Unified all-layer citation catalog."""

    def __init__(self, repo_root: Path = REPO_ROOT,
                 live_clauses: list[tuple[int, str, str]] | None = None) -> None:
        self.repo_root = Path(repo_root)
        # `live_clauses`: (id, name, oracle section) from the oracle's CLAUSE_CATALOG; when
        # given it is preferred over parsing `Clauses.lean`.
        self.clause_source = "oracle CLAUSE_CATALOG" if live_clauses is not None else "Clauses.lean"
        self.sentences, self.oasis, self.sentence_source = load_sentences(self.repo_root)
        self.requirements: dict[str, dict[str, Any]] = {}
        self.ambiguities: dict[str, dict[str, Any]] = {}
        self.flows: dict[str, dict[str, Any]] = {}
        self._req_text: dict[str, str] = {}
        self._sec_to_reqs: dict[str, set[str]] = collections.defaultdict(set)
        self._sec_to_sents: dict[str, list[str]] = collections.defaultdict(list)
        for sid, s in self.sentences.items():
            self._sec_to_sents[norm_section(s.get("section", ""))].append(sid)
        for ledger, layer, doc in load_ledgers(self.repo_root):
            self._ingest_ledger(ledger, layer, doc)
        self.queue_clauses = self._build_queue_clauses(live_clauses)
        self._clauses_by_id: dict[int, dict[str, Any]] = {c["id"]: c for c in self.queue_clauses}
        # Oracle sub-clauses that only ever name a violation (by catalog name, not by number):
        # the needs-reset latch (`*.fault.needs_reset_latched`) and consumer contracts.
        self.contract_subclauses = {c["id"] for c in self.queue_clauses
                                    if c["name"].startswith("consumer.contract.")}
        self.violation_subclauses = self.contract_subclauses | {
            c["id"] for c in self.queue_clauses if ".fault." in c["name"]}
        for c in self.queue_clauses:
            for rid in ([c["requirement"]] if c["requirement"] else []):
                self.requirements[rid]["queue_clause_ids"].append(c["id"])
        self.faults = parse_fault_table(self.repo_root)
        self.reason_sites = parse_reason_sites(self.repo_root)
        self.zero_len_standin = zero_len_standins(self.repo_root)
        self.error_tags = self._build_error_tags()

    # -- ledgers ------------------------------------------------------------------------

    def _ingest_ledger(self, ledger: str, layer: str, doc: dict[str, Any]) -> None:
        for amb_id, amb in sorted(doc.get("ambiguities", {}).items()):
            self.ambiguities[amb_id] = {
                "id": amb_id,
                "ledger": ledger,
                "layer": layer,
                "title": amb.get("title", ""),
                "sections": list(amb.get("sections", [])),
                "summary": amb.get("summary", ""),
                "linked_requirements": list(amb.get("linked_requirements", [])),
                "anchor": amb_anchor(amb_id),
            }
        for fl in doc.get("flows", []):
            self.flows[fl["id"]] = {"id": fl["id"], "ledger": ledger, "title": fl.get("title", ""),
                                    "sentence_ids": list(fl.get("sentence_ids", [])),
                                    "anchor": flow_anchor(fl["id"])}
        for r in doc.get("requirements", []):
            rid = r["id"]
            sents = [_sentence_view(sid, self.sentences) for sid in r.get("sentence_ids", [])]
            secs = []
            for s in sents:
                if s["section"] and s["section"] not in secs:
                    secs.append(s["section"])
            for s in sents:
                if s["section"]:
                    self._sec_to_reqs[norm_section(s["section"])].add(rid)
            keywords = [k for s in sents for k in s["rfc2119"]]
            self.requirements[rid] = {
                "id": rid,
                "layer": layer,
                "ledger": ledger,
                "title": r.get("title", ""),
                "actor": r.get("actor", ""),
                "modality": r.get("modality", ""),
                "rfc2119": MODALITY_TO_RFC2119.get(r.get("modality", ""), "")
                or _strongest_keyword(keywords),
                "disposition": r.get("disposition", ""),
                "feature_gate": r.get("feature_gate", ""),
                "ambiguity_ids": list(r.get("ambiguity_ids", [])),
                "sections": secs,
                "sentences": sents,
                "viewer_anchor": req_anchor(rid),
                "queue_clause_ids": [],
            }
            self._req_text[rid] = json.dumps(_strip_alignment_snippets(r), sort_keys=True)
        # Ambiguities also declare linked requirements; mirror that link onto the requirement.
        for amb in self.ambiguities.values():
            for rid in amb["linked_requirements"]:
                req = self.requirements.get(rid)
                if req is not None and amb["id"] not in req["ambiguity_ids"]:
                    req["ambiguity_ids"].append(amb["id"])

    # -- queue clauses ------------------------------------------------------------------

    def _build_queue_clauses(self, live: list[tuple[int, str, str]] | None = None) -> list[dict[str, Any]]:
        out = []
        entries = ([{"id": i, "name": n, "oracle_section": s} for i, n, s in live] if live is not None
                   else parse_clause_catalog(self.repo_root))
        for e in entries:
            name = e["name"]
            requirement: str | None = None
            mapping = MAPPING_UNMAPPED
            if name in self.requirements:
                requirement, mapping = name, MAPPING_EXACT
            else:
                parts = name.split(".")
                for n in range(len(parts) - 1, 1, -1):
                    cand = ".".join(parts[:n])
                    if cand in self.requirements:
                        requirement, mapping = cand, MAPPING_PREFIX
                        break
            candidates: list[str] = []
            if requirement is None:
                candidates = sorted(self._sec_to_reqs.get(norm_section(e["oracle_section"]), set()))
                if candidates or self._sec_to_sents.get(norm_section(e["oracle_section"])):
                    mapping = MAPPING_SECTION
            ring = name.split(".", 1)[0]
            oracle_sec = section_label(e["oracle_section"])
            req_secs = self.requirements[requirement]["sections"] if requirement else []
            out.append({
                "id": e["id"],
                "name": name,
                "ring": ring if ring in ("split", "packed") else "any",
                "oracle_section": oracle_sec,
                # Display section, identical in every output: the cited requirement's first
                # OASIS section (from the sentence inventory), else the oracle's section.
                "section": req_secs[0] if req_secs else oracle_sec,
                "requirement": requirement,
                "mapping": mapping,
                "candidates": candidates,
            })
        return out

    def clause(self, cid: int) -> dict[str, Any] | None:
        return self._clauses_by_id.get(cid)

    def section_sentences(self, section: str, required_only: bool = True) -> list[dict[str, Any]]:
        """Verbatim sentences of one OASIS section: the required (normative or binding) ones,
        or every unit of the section when it has no required sentence (descriptive section)."""
        sids = self._sec_to_sents.get(norm_section(section), [])
        views = [_sentence_view(sid, self.sentences) for sid in sids]
        req = [v for v in views if v["required"]]
        return req if (req or not views) and required_only else views

    def section_flows(self, section: str) -> list[dict[str, Any]]:
        """Walkthrough flows citing at least one sentence of `section` (context only)."""
        sids = set(self._sec_to_sents.get(norm_section(section), []))
        return [{"id": f["id"], "title": f["title"], "viewer_anchor": f["anchor"]}
                for _k, f in sorted(self.flows.items()) if sids.intersection(f["sentence_ids"])]

    # -- error tags ---------------------------------------------------------------------

    def _build_error_tags(self) -> list[dict[str, Any]]:
        out = []
        for e in parse_error_tags(self.repo_root):
            reqs: set[str] = set()
            needles = [re.compile(rf"(?<![A-Za-z0-9_]){re.escape(c)}(?![A-Za-z0-9_])")
                       for c in e["constructors"]]
            needles.append(re.compile(rf"(?<![A-Za-z0-9_]){re.escape(e['tag'])}(?![A-Za-z0-9_])"))
            tag_transports = set(e["families"]) & {"pci", "mmio"} if e["layer"] == "transport" else set()
            for rid, text in self._req_text.items():
                req = self.requirements[rid]
                if req["layer"] != e["layer"] and not (e["layer"] == "device" and req["layer"] == "queue"):
                    continue
                if tag_transports == {"pci"} and rid.startswith("mmio."):
                    continue
                if tag_transports == {"mmio"} and rid.startswith("pci."):
                    continue
                if any(n.search(text) for n in needles):
                    reqs.add(rid)
            e = dict(e)
            e["requirements"] = sorted(reqs)
            e["mapping"] = MAPPING_LEDGER if reqs else MAPPING_UNMAPPED
            out.append(e)
        return out

    def error_tag(self, layer: str, tag: str, transport: str = "") -> dict[str, Any] | None:
        found: dict[str, Any] | None = None
        for e in self.error_tags:
            if e["tag"] == tag and (layer in ("", e["layer"])):
                found = e
                break
        if found is None:
            for e in self.error_tags:
                if e["tag"] == tag:
                    found = e
                    break
        if found is not None and transport in ("pci", "mmio") and found["layer"] == "transport":
            other = "mmio." if transport == "pci" else "pci."
            reqs = [rid for rid in found["requirements"] if not rid.startswith(other)]
            return {**found, "requirements": reqs,
                    "mapping": MAPPING_LEDGER if reqs else MAPPING_UNMAPPED}
        return found

    def fault(self, code: int) -> dict[str, Any] | None:
        for f in self.faults:
            if f["code"] == code:
                return f
        return None

    # -- export -------------------------------------------------------------------------

    def to_json(self) -> dict[str, Any]:
        reqs = [self.requirements[k] for k in sorted(self.requirements)]
        return {
            "schema": SCHEMA,
            "oasis": self.oasis,
            "sentence_source": self.sentence_source,
            "clause_source": self.clause_source,
            "outcomes": [{"code": k, "name": v, "meaning": OUTCOME_TEXT[k]} for k, v in OUTCOME_NAMES.items()],
            "queue_clauses": [self._clause_export(c) for c in self.queue_clauses],
            "faults": self.faults,
            "session_reasons": list(self.reason_sites.values()),
            "error_tags": self.error_tags,
            "requirements": reqs,
            "ambiguities": [self.ambiguities[k] for k in sorted(self.ambiguities)],
            "counts": {
                "queue_clauses": len(self.queue_clauses),
                "queue_clauses_by_mapping": dict(sorted(collections.Counter(
                    c["mapping"] for c in self.queue_clauses).items())),
                "requirements": len(reqs),
                "requirements_by_layer": dict(sorted(collections.Counter(
                    r["layer"] for r in reqs).items())),
                "error_tags": len(self.error_tags),
                "error_tags_by_mapping": dict(sorted(collections.Counter(
                    e["mapping"] for e in self.error_tags).items())),
                "ambiguities": len(self.ambiguities),
            },
        }

    def _clause_export(self, c: dict[str, Any]) -> dict[str, Any]:
        out = dict(c)
        out["viewer_anchor"] = (req_anchor(c["requirement"]) if c["requirement"]
                                else sec_anchor(c["oracle_section"]))
        return out


@functools.lru_cache(maxsize=4)
def load_catalog(repo_root: str | os.PathLike[str] | None = None,
                 oracle: str | os.PathLike[str] | None = None) -> Catalog:
    """Cached catalog. With `oracle`, queue clauses come from its live CLAUSE_CATALOG
    (raises `ExplainError` when the oracle cannot be run)."""
    live = oracle_clause_catalog(Path(oracle)) if oracle else None
    return Catalog(Path(repo_root) if repo_root else REPO_ROOT, live_clauses=live)


# --------------------------------------------------------------------------------------
# Explanations
# --------------------------------------------------------------------------------------


def _ambiguity_views(cat: Catalog, ids: Iterable[str]) -> list[dict[str, Any]]:
    out = []
    for a in ids:
        amb = cat.ambiguities.get(a)
        if amb:
            out.append({"id": a, "title": amb["title"], "anchor": amb["anchor"]})
    return out


def _requirement_citation(cat: Catalog, rid: str, mapping: str) -> dict[str, Any]:
    r = cat.requirements[rid]
    sents = [s for s in r["sentences"]]
    return {
        "kind": "requirement",
        "id": rid,
        "name": r["title"],
        "layer": r["layer"],
        "requirement": rid,
        "mapping": mapping,
        "actor": r["actor"],
        "disposition": r["disposition"],
        "oasis_section": r["sections"][0] if r["sections"] else "",
        "oasis_sections": r["sections"],
        "rfc2119": r["rfc2119"],
        "sentences": sents,
        "viewer_anchor": r["viewer_anchor"],
        "ambiguities": _ambiguity_views(cat, r["ambiguity_ids"]),
        "candidates": [],
    }


def _clause_citation(cat: Catalog, cid: int) -> dict[str, Any]:
    c = cat.clause(cid)
    if c is None:
        return {"kind": "clause", "id": cid, "name": None, "layer": "queue", "requirement": None,
                "mapping": MAPPING_UNMAPPED, "oasis_section": "", "rfc2119": "", "sentences": [],
                "viewer_anchor": "", "ambiguities": [], "candidates": []}
    if c["requirement"]:
        cit = _requirement_citation(cat, c["requirement"], c["mapping"])
        cit.update({"kind": "clause", "id": cid, "name": c["name"],
                    "requirement_title": cat.requirements[c["requirement"]]["title"],
                    "oracle_section": c["oracle_section"]})
        if not cit["oasis_sections"] and c["oracle_section"]:
            cit["oasis_section"] = c["oracle_section"]
            cit["oasis_sections"] = [c["oracle_section"]]
        return cit
    sents = cat.section_sentences(c["oracle_section"]) if c["mapping"] == MAPPING_SECTION else []
    ambs: list[str] = []
    for rid in c["candidates"]:
        for a in cat.requirements[rid]["ambiguity_ids"]:
            if a not in ambs:
                ambs.append(a)
    return {
        "kind": "clause",
        "id": cid,
        "name": c["name"],
        "layer": "queue",
        "requirement": None,
        "mapping": c["mapping"],
        "oracle_section": c["oracle_section"],
        "oasis_section": c["oracle_section"],
        "oasis_sections": [c["oracle_section"]],
        "rfc2119": _strongest_keyword(k for s in sents for k in s["rfc2119"]),
        "sentences": sents,
        "viewer_anchor": sec_anchor(c["oracle_section"]),
        "ambiguities": _ambiguity_views(cat, sorted(ambs)),
        "candidates": [{"id": rid, "title": cat.requirements[rid]["title"],
                        "viewer_anchor": req_anchor(rid)} for rid in c["candidates"]],
        "flows": cat.section_flows(c["oracle_section"]),
    }


def _rule_citation(rule_id: str, kind: str, note: str, layer: str,
                   requirement_cit: dict[str, Any] | None = None) -> dict[str, Any]:
    """Citation for an lv_audit rule id that names no OASIS clause by itself."""
    if requirement_cit is not None:
        cit = dict(requirement_cit)
        cit.update({"kind": kind, "id": rule_id, "name": rule_id, "note": note})
        return cit
    return {"kind": kind, "id": rule_id, "name": rule_id, "layer": layer, "requirement": None,
            "mapping": MAPPING_UNMAPPED, "oasis_section": "", "oasis_sections": [],
            "rfc2119": "", "sentences": [], "viewer_anchor": "", "ambiguities": [],
            "candidates": [], "note": note}


RECORDER_INCOMPLETE_RULE = "recorder.incomplete_trace"
_READ_VALUE_RE = re.compile(r"^(pci\.common|mmio\.regs)\.read_value\.([A-Za-z0-9_]+)$")


def _synthesized_rule(cat: Catalog, rid: str, finding: dict[str, Any] | None = None) -> dict[str, Any] | None:
    """Explain the rule ids lv_audit synthesizes when no requirement applies."""
    if rid == POLICY_ZERO_LEN_ID:
        cit = _policy_citation()
        cit.pop("role", None)
        return cit
    if rid == SPURIOUS_NO_COMPLETION_RULE:
        cit = _spurious_contract_citation()
        cit.pop("role", None)
        return cit
    if rid == RECORDER_INCOMPLETE_RULE:
        return _rule_citation(rid, "recorder", (
            "The recorder reported (an `lv-rec:` note) that it could not capture everything; "
            "some steps are missing from the trace. This is an evidence gap, not an OASIS "
            "violation."), "recorder")
    m = _READ_VALUE_RE.match(rid)
    if m:
        transport = "pci" if m.group(1) == "pci.common" else "mmio"
        reg = m.group(2)
        exp = _as_int(finding.get("expected")) if finding else None
        obs = _as_int(finding.get("observed")) if finding else None
        if exp is not None and obs is not None:
            req = _audit.read_value_requirement(transport, reg, exp, obs)
        else:
            req = _audit.read_value_requirement(transport, reg, 1, 1)
        note = (f"Value read from the {transport.upper()} register `{reg}` differs from the "
                "transport model. ")
        if req and req in cat.requirements:
            return _rule_citation(rid, "rule", note + f"Governed by `{req}`.", "transport",
                                  _requirement_citation(cat, req, MAPPING_LEDGER))
        return _rule_citation(rid, "rule", note + (
            "No ledger sentence states the value the device must present for this register, "
            "so no requirement is cited."), "transport")
    if rid.startswith("clause.") and _is_ascii_digits(rid[len("clause."):]):
        return _clause_citation(cat, int(rid[len("clause."):]))
    if rid.startswith("transport."):
        tag = cat.error_tag("transport", rid[len("transport."):].upper())
        if tag is not None:
            return _tag_citation(cat, tag)
    if rid.startswith("queue.init."):
        return _rule_citation(rid, "rule", (
            f"The auditor could not open a queue session (`{rid[len('queue.init.'):]}`)."), "queue")
    return None


def explain_clause(cid: int | str, catalog: Catalog | None = None) -> dict[str, Any]:
    """Explain a queue clause id (`0 .. 63`), a ledger requirement id, an error tag, or a
    rule id synthesized by lv_audit (`mmio.regs.read_value.<reg>`, `clause.<n>`, ...)."""
    cat = catalog or load_catalog()
    if isinstance(cid, str) and not _is_ascii_digits(cid.strip()):
        rid = cid.strip()
        if rid in cat.requirements:
            return _requirement_citation(cat, rid, MAPPING_EXACT)
        tag = cat.error_tag("", _tag_token(rid))
        if tag is not None:
            return _tag_citation(cat, tag)
        syn = _synthesized_rule(cat, rid)
        if syn is not None:
            return syn
        return {"kind": "unknown", "id": rid, "mapping": MAPPING_UNMAPPED, "requirement": None,
                "sentences": [], "ambiguities": [], "candidates": []}
    return _clause_citation(cat, int(cid))


def _tag_citation(cat: Catalog, tag: dict[str, Any]) -> dict[str, Any]:
    if len(tag["requirements"]) == 1:
        cit = _requirement_citation(cat, tag["requirements"][0], MAPPING_LEDGER)
        cit.update({"kind": "tag", "id": tag["tag"], "constructors": tag["constructors"]})
        return cit
    cands = [{"id": rid, "title": cat.requirements[rid]["title"], "viewer_anchor": req_anchor(rid)}
             for rid in tag["requirements"]]
    sents: list[dict[str, Any]] = []
    ambs: list[str] = []
    secs: list[str] = []
    for rid in tag["requirements"]:
        r = cat.requirements[rid]
        sents.extend(r["sentences"])
        secs.extend(s for s in r["sections"] if s not in secs)
        ambs.extend(a for a in r["ambiguity_ids"] if a not in ambs)
    return {
        "kind": "tag",
        "id": tag["tag"],
        "name": tag["tag"],
        "layer": tag["layer"],
        "constructors": tag["constructors"],
        "requirement": None,
        "mapping": tag["mapping"],
        "oasis_section": secs[0] if secs else "",
        "oasis_sections": secs,
        "rfc2119": _strongest_keyword(k for s in sents for k in s["rfc2119"]),
        "sentences": sents,
        "viewer_anchor": cands[0]["viewer_anchor"] if cands else "",
        "ambiguities": _ambiguity_views(cat, ambs),
        "candidates": cands,
    }




def _tag_token(raw: str) -> str:
    raw = raw.strip()
    for prefix in ("E:", "D_DFAULT:", "EF_FAULT:"):
        if raw.startswith(prefix):
            return raw[len(prefix):].split(":", 1)[0]
    return raw.split(":", 1)[0]


def _as_int(v: Any) -> int | None:
    if v is None or isinstance(v, bool):
        return None
    if isinstance(v, int):
        return v
    if not isinstance(v, str) or len(v) > 64:
        return None
    try:
        return int(v, 0)
    except ValueError:
        return None


def clause_list(finding: dict[str, Any]) -> list[Any]:
    """The finding's `clauses` slots; a non-list value is malformed (never iterated)."""
    raw = finding.get("clauses")
    if raw is None:
        return []
    if not isinstance(raw, list):
        raise ExplainError(f"`clauses` must be a list of clause ids, not {type(raw).__name__}")
    return raw


_STR_FIELDS = ("layer", "ring", "reason", "tag", "requirement", "rule_id", "actor", "transport",
               "device", "severity", "message", "section")


def validate_finding(finding: Any) -> dict[str, Any]:
    """Reject malformed finding records with `ExplainError` (CLI exit code 2)."""
    if not isinstance(finding, dict):
        raise ExplainError(f"a finding must be a JSON object, not {type(finding).__name__}")
    for key in _STR_FIELDS:
        v = finding.get(key)
        if v is not None and not isinstance(v, str):
            raise ExplainError(f"`{key}` must be a string or null, not {type(v).__name__}")
    outcome = finding.get("outcome")
    if outcome is not None and (isinstance(outcome, bool) or not isinstance(outcome, int)
                                or outcome not in OUTCOME_NAMES):
        raise ExplainError(f"`outcome` must be an integer in 0..4 or null, not {outcome!r}")
    line = finding.get("line")
    if line is not None and (isinstance(line, bool) or not isinstance(line, int)):
        raise ExplainError(f"`line` must be an integer or null, not {type(line).__name__}")
    clauses = clause_list(finding)
    for c in clauses:
        if not (c is None or (isinstance(c, (int, str)) and not isinstance(c, bool))):
            raise ExplainError(f"`clauses` entries must be integers, not {type(c).__name__}")
    focus = finding.get("sentence_focus")
    if focus is not None and not (isinstance(focus, list) and all(isinstance(k, str) for k in focus)):
        raise ExplainError("`sentence_focus` must be a list of strings")
    return finding


# Used-buffer notification verdicts. The oracle reports both in slot 3 as the generic
# consumer-contract clause 63 (`consumer.contract.used_len_or_irq_violation`, catalog
# section §2.7.8.2), which overwrites the ring's notification clause. For
# `missed_must_irq`, the broken rule is the ring's used-buffer notification requirement;
# `spurious_must_not_irq` is only the zero-progress oracle contract (clause 63).
#   packed                      -> 35 packed.notify.event_suppression_protocol (§2.8.10)
#   split, VIRTIO_F_EVENT_IDX   -> 20 split.notify.dev_used_event_idx          (§2.7.7.2)
#   split, no VIRTIO_F_EVENT_IDX-> 19 split.notify.dev_used_no_event_idx       (§2.7.7.2)
#   split, EVENT_IDX unknown    -> 51 split.notify.dev_used_suppressed         (§2.7.7.2,
#                                  section-level citation listing both 19 and 20)
NOTIFY_IRQ_REASONS = _audit.NOTIFY_IRQ_REASONS
NOTIFY_MUST_IRQ_REASON = _audit.NOTIFY_MUST_IRQ_REASON
NOTIFY_SPURIOUS_IRQ_REASON = _audit.NOTIFY_SPURIOUS_IRQ_REASON
SPURIOUS_NO_COMPLETION_RULE = _audit.SPURIOUS_NO_COMPLETION_RULE
VIRTIO_F_EVENT_IDX = _audit.VIRTIO_F_EVENT_IDX
CLAUSE_SPLIT_NOTIFY_NO_EVENT_IDX = _audit.CLAUSE_SPLIT_NOTIFY_NO_EVENT_IDX
CLAUSE_SPLIT_NOTIFY_EVENT_IDX = _audit.CLAUSE_SPLIT_NOTIFY_EVENT_IDX
CLAUSE_PACKED_NOTIFY = _audit.CLAUSE_PACKED_NOTIFY
CLAUSE_SPLIT_NOTIFY_SUPPRESSED = 51
# Clause slots that can only appear when VIRTIO_F_EVENT_IDX is (or is not) negotiated.
_EVENT_IDX_CLAUSES = frozenset({17, 20, 26, 28, 50})
_NO_EVENT_IDX_CLAUSES = frozenset({16, 19, 25, 27})
_PACKED_ONLY_CLAUSES = frozenset(range(30, 50)) | frozenset(range(55, 62))


def finding_ring(finding: dict[str, Any]) -> str:
    """Ring layout of a queue finding: its `ring`, else inferred from packed-only clauses."""
    ring = str(finding.get("ring") or "")
    if ring in ("split", "packed"):
        return ring
    cids = {_as_int(c) for c in clause_list(finding)}
    return "packed" if cids & _PACKED_ONLY_CLAUSES else "split"


def finding_event_idx(finding: dict[str, Any]) -> bool | None:
    """Whether VIRTIO_F_EVENT_IDX was negotiated for the finding's queue (None: unknown).

    Uses the explicit `event_idx` field written by lv_audit, then a negotiated feature
    mask (`features` / `driver_features`), then EVENT_IDX-specific clause slots.
    """
    ev = finding.get("event_idx")
    if isinstance(ev, bool):
        return ev
    for key in ("features", "driver_features"):
        feat = _as_int(finding.get(key))
        if feat is not None:
            return bool(feat >> VIRTIO_F_EVENT_IDX & 1)
    cids = {_as_int(c) for c in clause_list(finding)}
    if cids & _EVENT_IDX_CLAUSES:
        return True
    if cids & _NO_EVENT_IDX_CLAUSES:
        return False
    return None


def notification_clause(finding: dict[str, Any]) -> int | None:
    """Notification requirement clause violated by a `missed_must_irq` verdict, else None
    (`lv_audit.notify_clause`, or section-level clause 51 when EVENT_IDX is unknown).

    Zero-progress `spurious_must_not_irq` is an oracle no-progress contract (clause 63),
    not a violation of an OASIS notification requirement."""
    if str(finding.get("reason") or "") != NOTIFY_MUST_IRQ_REASON:
        return None
    if _as_int(finding.get("outcome")) not in (2, 3):
        return None
    ring = finding_ring(finding)
    ev = finding_event_idx(finding) if ring == "split" else False
    if ev is None:
        return CLAUSE_SPLIT_NOTIFY_SUPPRESSED
    return _audit.notify_clause(ring, ev)


def violation_clauses(finding: dict[str, Any], catalog: Catalog | None = None) -> list[int]:
    """Clause ids that a non-OK queue verdict attributes to the violation itself.

    The four VERDICT clause slots are coverage attribution; only some of them name the
    violation. Derivation (all from `Session.lean` verdict record literals, see
    SCORECARD_FORMAT.md):
    * for `missed_must_irq`, first the ring's used-buffer notification requirement clause
      chosen by `notification_clause()` (the verdict's slot 3 then holds the generic
      consumer-contract clause 63 instead);
    * for zero-progress `spurious_must_not_irq`, only the oracle contract sub-clause 63
      (never a notification requirement or OASIS SHOULD NOT / MUST sentence);
    * slot 0 when the reason is a fault token (slot 0 is then `splitFaultClauseId` /
      `packedFaultClauseId` of the fault) or when the reason's record hard-codes slot 0;
    * the dedicated fault / consumer-contract sub-clauses (needs-reset latch 53/60,
      dirty-outside-writable 62, used.len-or-IRQ 63) when the reason's record hard-codes
      them and the verdict carries them, and 62 / 63 whenever present;
    * unknown reasons: every non-empty slot (coarse attribution).
    """
    cat = catalog or load_catalog()
    outcome = _as_int(finding.get("outcome"))
    if outcome not in (2, 3):
        return []
    if is_zero_len_policy(finding):
        # Oracle policy rejection (zero-length descriptor): no OASIS rule is violated.
        return []
    slots = [(_as_int(c) if _as_int(c) is not None else CLAUSE_EMPTY) for c in clause_list(finding)]
    slots = (slots + [CLAUSE_EMPTY] * 4)[:4]
    reason = str(finding.get("reason") or "")
    fault_tokens = {f["token"] for f in cat.faults} | {s["token"] for f in cat.faults for s in f["sub_errors"]}
    # A reason can be both a literal record reason and a fault token (fault 15's token is
    # `used_len_exceeds_writable_cap`): a verdict carrying a non-zero `fault` code then
    # comes from either record, so the slot literals of both are honoured.
    is_fault = reason in fault_tokens and (reason not in cat.reason_sites
                                           or bool(_as_int(finding.get("fault"))))
    keys = [k for k in (("<fault>" if is_fault else None),
                        (reason if reason in cat.reason_sites else None)) if k]
    sites = [cat.reason_sites[k] for k in keys if k in cat.reason_sites]
    lits = {tuple(x) for site in sites for x in site["slot_literals"]}
    lit_vals = {v for _s, v in lits}
    picked: list[int] = []
    notify = notification_clause(finding)
    if notify is not None:
        picked.append(notify)
    if slots[0] != CLAUSE_EMPTY and (is_fault or (0, slots[0]) in lits) and slots[0] not in picked:
        picked.append(slots[0])
    for val in slots:
        if val in cat.violation_subclauses and val not in picked and (
            val in lit_vals or val in cat.contract_subclauses
        ):
            picked.append(val)
    if not picked and not sites:
        picked = [c for c in slots if c != CLAUSE_EMPTY]
    return picked


FAULT_POLICY_ZERO_LEN = _audit.FAULT_POLICY_ZERO_LEN
POLICY_ZERO_LEN_ID = _audit.POLICY_ZERO_LEN_RULE
POLICY_ZERO_LEN_TEXT = (
    "The oracle rejected a chain with a zero-length buffer descriptor because the trace "
    "policy disallows them (lv-trace-v1 header `policy.allow_zero_len_desc` is false; "
    "`SESSION_INIT` policy bit 2). OASIS VIRTIO 1.4 states no rule against "
    "zero-length descriptors, so this is a policy finding, not an OASIS violation; set "
    "`allow_zero_len_desc` to accept them.")


def is_zero_len_policy(finding: dict[str, Any]) -> bool:
    """Whether a queue verdict is the oracle's zero-length descriptor policy fault (20)."""
    return (_as_int(finding.get("fault")) == FAULT_POLICY_ZERO_LEN
            or finding.get("rule_id") == POLICY_ZERO_LEN_ID)


SPURIOUS_NO_COMPLETION_TEXT = (
    "The oracle reported `spurious_must_not_irq` (obligation `must_not`) because a "
    "used-buffer notification was sent with zero new descriptor completions since the "
    "previous check. This is an oracle no-progress contract (clause 63), not active "
    "OASIS notification suppression and not a violation of an OASIS SHOULD NOT or MUST "
    "sentence.")


def is_spurious_no_completion(finding: dict[str, Any]) -> bool:
    """Whether a queue verdict is the oracle's zero-progress spurious-IRQ contract."""
    return (str(finding.get("reason") or "") == NOTIFY_SPURIOUS_IRQ_REASON
            or finding.get("rule_id") == SPURIOUS_NO_COMPLETION_RULE)


def _spurious_contract_citation() -> dict[str, Any]:
    return {"kind": "contract", "id": SPURIOUS_NO_COMPLETION_RULE,
            "name": "spurious_must_not_irq", "layer": "queue", "requirement": None,
            "mapping": MAPPING_UNMAPPED, "oasis_section": "", "oasis_sections": [],
            "rfc2119": "", "sentences": [], "viewer_anchor": "", "ambiguities": [],
            "candidates": [], "note": SPURIOUS_NO_COMPLETION_TEXT, "role": "violated"}


def _policy_citation() -> dict[str, Any]:
    return {"kind": "policy", "id": POLICY_ZERO_LEN_ID, "name": "policyZeroLenDescriptor",
            "layer": "queue", "requirement": None, "mapping": MAPPING_UNMAPPED,
            "policy": "allow_zero_len_desc", "oasis_section": "", "oasis_sections": [],
            "rfc2119": "", "sentences": [], "viewer_anchor": "", "ambiguities": [],
            "candidates": [], "note": POLICY_ZERO_LEN_TEXT, "role": "violated"}


def _fault_view(cat: Catalog, code: int | None, err: int | None, ring: str) -> dict[str, Any] | None:
    if not code:
        return None
    if code == FAULT_POLICY_ZERO_LEN:
        return {"code": code, "constructor": "policyZeroLenDescriptor", "token": None,
                "clause": None, "policy": "allow_zero_len_desc", "note": POLICY_ZERO_LEN_TEXT}
    f = cat.fault(code)
    if f is None:
        return {"code": code, "constructor": None, "token": None, "clause": None}
    view = {"code": code, "constructor": f["constructor"], "token": f["token"],
            "clause": f["packed_clause"] if ring == "packed" else f["split_clause"]}
    if f["sub_errors"] and err:
        for s in f["sub_errors"]:
            if s["err"] == err:
                view["sub_error"] = {"err": err, "constructor": s["constructor"], "token": s["token"]}
                view["clause"] = s["packed_clause"] if ring == "packed" else s["split_clause"]
    return view


def is_listing(s: dict[str, Any]) -> bool:
    """OASIS unit that is a C listing or a table (`unit_kind`), not a prose sentence."""
    return s.get("unit_kind") in ("code", "table")


def cited_sentences(sents: Iterable[dict[str, Any]], focus: Iterable[str] | None = None) -> list[dict[str, Any]]:
    """Sentences to quote for a citation, best first: sentences matching `focus` (see
    `finding_focus`), RFC 2119 prose, other prose, and C listings / tables only when
    nothing else is available."""
    sents = [s for s in sents if s.get("text")]
    prose = [s for s in sents if not is_listing(s)]
    ranked = ([s for s in prose if s.get("rfc2119")] + [s for s in prose if not s.get("rfc2119")]
              or sents)
    hits = focus_sentences(prose or sents, focus or [])
    return hits + [s for s in ranked if s not in hits]


def _first_sentence(cit: dict[str, Any], focus: list[str] | None = None) -> str:
    best = cited_sentences(cit.get("sentences", []), focus)
    return best[0]["text"] if best else ""


# Default `sentence_focus` per oracle reason when the finding carries none: lowercase
# phrases naming the sentence(s) of the cited requirement that the reason breaks.
REASON_FOCUS: dict[str, list[str]] = {
    "missed_must_irq": ["must send a notification"],
    "used_len_exceeds_writable_cap": ["must write at least len bytes", "device-writable"],
    "dirty_outside_writable": ["must not write to a device-readable"],
}


def finding_focus(finding: dict[str, Any]) -> list[str]:
    """Lowercase phrases naming the violated sentence(s): the finding's `sentence_focus`,
    else the default for its oracle reason (`REASON_FOCUS`)."""
    f = finding.get("sentence_focus")
    if isinstance(f, list):
        out = [k.strip().lower() for k in f if isinstance(k, str) and k.strip()]
        if out:
            return out
    return list(REASON_FOCUS.get(str(finding.get("reason") or ""), []))


def focus_sentences(sents: Iterable[dict[str, Any]], focus: Iterable[str]) -> list[dict[str, Any]]:
    """Sentences whose text contains one of the `focus` phrases (case-insensitive)."""
    keys = [k.lower() for k in focus if k]
    if not keys:
        return []
    return [s for s in sents if s.get("text") and any(k in s["text"].lower() for k in keys)]


def _message(layer: str, outcome: int | None, primary: dict[str, Any] | None,
             finding: dict[str, Any]) -> str:
    bits = []
    if outcome is not None and layer == "queue":
        if primary and primary.get("kind") == "policy":
            bits.append(f"{OUTCOME_NAMES.get(outcome, outcome)}: the oracle rejected the step under "
                        "the trace policy, not under an OASIS rule.")
        elif primary and primary.get("kind") == "contract":
            bits.append(f"{OUTCOME_NAMES.get(outcome, outcome)}: the oracle flagged the step under "
                        "its no-progress contract, not under an OASIS suppression rule.")
        else:
            bits.append(f"{OUTCOME_NAMES.get(outcome, outcome)}: {OUTCOME_TEXT.get(outcome, '')}.")
    reason = finding.get("reason")
    if reason:
        bits.append(f"Oracle reason `{reason}`.")
    if finding.get("tag"):
        bits.append(f"Oracle tag `{finding['tag']}`.")
    ulen, wcap = _as_int(finding.get("used_len")), _as_int(finding.get("writable_cap"))
    if ulen is not None and wcap is not None and ulen > wcap:
        bits.append(f"Reported used.len={ulen} exceeds the chain's device-writable capacity {wcap}.")
    if primary:
        where = primary.get("oasis_section") or ""
        label = primary.get("requirement") or primary.get("name") or primary.get("id")
        kw = primary.get("rfc2119") or ""
        head = f"Cites {label}" + (f" ({where}{', ' + kw if kw else ''})" if where or kw else "")
        if primary.get("mapping") == MAPPING_SECTION:
            head += " — no single ledger requirement is named; section-level citation"
        elif primary.get("mapping") == MAPPING_UNMAPPED:
            head += " — no derivable OASIS mapping (unmapped)"
        bits.append(head + ".")
        if primary.get("actor_note"):
            bits.append(f"Note: {primary['actor_note']}.")
        if (primary.get("kind") in ("policy", "contract") or primary.get("role") == "note") and primary.get("note"):
            bits.append(primary["note"])
        text = _first_sentence(primary, finding_focus(finding))
        if text:
            bits.append(f"OASIS: \u201c{text}\u201d")
    if finding.get("message") and not bits:
        bits.append(str(finding["message"]))
    return " ".join(bits)


def explain(finding: dict[str, Any], catalog: Catalog | None = None) -> dict[str, Any]:
    """Explain one oracle verdict / lv-audit finding record.

    Recognised keys (all optional except `layer`): `layer`, `line`, `ring`, `outcome`,
    `clauses`, `fault`, `err`, `reason`, `transport`, `tag`, `device`, `requirement`,
    `rule_id`, `used_len`, `writable_cap`, `sentence_focus`. Unknown keys are ignored.
    Raises `ExplainError` on a malformed record (e.g. a non-list `clauses`).
    """
    cat = catalog or load_catalog()
    validate_finding(finding)
    layer = str(finding.get("layer") or ("queue" if finding.get("clauses") is not None else ""))
    outcome = _as_int(finding.get("outcome"))
    ring = finding_ring(finding)
    citations: list[dict[str, Any]] = []
    violated: list[int] = []
    fault = None
    if layer != "queue" and finding.get("requirement") in cat.requirements:
        # Queue verdicts are cited through their clause ids (which already resolve to the
        # requirement); an explicit requirement is only used for transport / device findings.
        citations.append(_requirement_citation(cat, finding["requirement"], MAPPING_EXACT))
    if layer == "queue":
        violated = violation_clauses(finding, cat)
        raw = [_as_int(c) for c in clause_list(finding)]
        if is_zero_len_policy(finding):
            # Cite the policy, never the oracle's slot-0 stand-in (writable-after-readable).
            standin = cat.zero_len_standin.get(ring)
            if raw and raw[0] == standin:
                raw = raw[1:]
            citations.append(_policy_citation())
        elif is_spurious_no_completion(finding):
            # Oracle zero-progress contract (clause 63): never cite §2.7.7.2,
            # §2.7.8.2, or §2.8.10 OASIS sentences as primary.
            citations.append(_spurious_contract_citation())
        ordered = violated + [c for c in raw if c is not None and c != CLAUSE_EMPTY and c not in violated]
        seen: set[int] = set()
        for cid in ordered:
            if cid in seen:
                continue
            seen.add(cid)
            cit = _clause_citation(cat, cid)
            cit["role"] = "violated" if cid in violated else "context"
            citations.append(cit)
        fault = _fault_view(cat, _as_int(finding.get("fault")), _as_int(finding.get("err")), ring)
        if not citations and finding.get("requirement") in cat.requirements:
            # Queue findings without oracle clauses (e.g. the auditor's queue-service gate,
            # or a `--note-should-not` note) cite their explicit requirement.
            cit = _requirement_citation(cat, finding["requirement"], MAPPING_EXACT)
            if finding.get("severity") == "note":
                cit["role"] = "note"
                if (finding.get("reason") == "notification_under_suppression"
                        and ring == "packed"):
                    cit["rfc2119"] = ""
                    cit["note"] = (
                        "OASIS §2.8.10 describes suppression without an explicit SHOULD NOT.")
            else:
                cit["role"] = "violated"
            citations.append(cit)
    elif finding.get("tag") and not citations:
        tok = _tag_token(str(finding["tag"]))
        tag = cat.error_tag(layer, tok, transport=str(finding.get("transport") or ""))
        syn = _synthesized_rule(cat, str(finding.get("rule_id") or ""), finding)
        if tag is not None:
            citations.append(_tag_citation(cat, tag))
        elif syn is not None:
            citations.append(syn)
        else:
            # Not a rejection tag (e.g. a read value `R:<v>`): name the finding's rule.
            label = str(finding.get("rule_id") or finding["tag"])
            citations.append({"kind": "tag", "id": label, "name": label, "layer": layer,
                              "tag": str(finding["tag"]),
                              "requirement": None, "mapping": MAPPING_UNMAPPED, "oasis_section": "",
                              "rfc2119": "", "sentences": [], "viewer_anchor": "",
                              "ambiguities": [], "candidates": []})
    elif not citations and finding.get("rule_id"):
        syn = _synthesized_rule(cat, str(finding["rule_id"]), finding)
        if syn is not None:
            citations.append(syn)
    primary = citations[0] if citations else None
    f_actor = str(finding.get("actor") or "")
    for c in citations:
        req = cat.requirements.get(c.get("requirement") or "")
        if req and f_actor and req["actor"] not in ("invariant", "", f_actor):
            c["actor_note"] = (f"cited requirement binds the {req['actor']}; this finding concerns "
                               f"the {f_actor}")
    non_context = [c for c in citations if c.get("role") != "context"]
    ambs: list[dict[str, Any]] = []
    for c in (non_context or citations):
        for a in c.get("ambiguities", []):
            if a not in ambs:
                ambs.append(a)
    f_ambs = finding.get("ambiguity_ids")
    for a in _ambiguity_views(cat, [x for x in f_ambs if isinstance(x, str)]
                              if isinstance(f_ambs, list) else []):
        if a not in ambs:
            ambs.append(a)
    focus = finding_focus(finding)
    return {
        "schema": EXPLANATION_SCHEMA,
        "layer": layer or None,
        "line": finding.get("line"),
        "outcome": outcome,
        "outcome_name": OUTCOME_NAMES.get(outcome) if outcome is not None else None,
        "violated_clauses": violated,
        "fault": fault,
        "primary": primary,
        "related": citations[1:],
        "ambiguities": ambs,
        "sentence_focus": focus,
        "focused_sentence_ids": [s["id"] for s in focus_sentences(
            (primary or {}).get("sentences") or [], focus)],
        "message": _message(layer, outcome, primary, finding),
    }


# --------------------------------------------------------------------------------------
# Oracle cross-check
# --------------------------------------------------------------------------------------


def resolve_oracle(path: str | None) -> Path:
    """Oracle binary path (`--oracle`, `$LEAN_VIRTIO_ORACLE`, then the repo default),
    always absolute so a relative `./x` never resolves through `$PATH`."""
    return Path(_audit.resolve_oracle(path or None)).expanduser().resolve()


def _run_oracle(oracle: Path, requests: list[str], timeout: float) -> list[str]:
    oracle = Path(oracle).expanduser().resolve()
    if not oracle.is_file() or not os.access(oracle, os.X_OK):
        raise ExplainError(f"oracle not found or not executable: {oracle}")
    try:
        proc = subprocess.run([str(oracle)], input="".join(r + "\n" for r in requests),
                              capture_output=True, text=True, encoding="utf-8",
                              errors="replace", timeout=timeout, check=True)
    except subprocess.TimeoutExpired as exc:
        raise ExplainError(f"oracle {oracle} timed out after {timeout:g}s") from exc
    except subprocess.CalledProcessError as exc:
        raise ExplainError(f"oracle {oracle} exited {exc.returncode}") from exc
    except OSError as exc:  # PermissionError, exec format error, ...
        raise ExplainError(f"cannot run oracle {oracle}: {exc}") from exc
    return proc.stdout.splitlines()


def oracle_clause_catalog(oracle: Path, timeout: float = 60.0) -> list[tuple[int, str, str]]:
    """Live queue clause catalog `(id, name, oracle section)` from the oracle's
    `CLAUSE_CATALOG` command (one process, one request line per clause)."""
    lines = _run_oracle(oracle, ["CLAUSE_CATALOG"], timeout)
    head = next((ln for ln in lines if ln.startswith("CLAUSES ")), None)
    if head is None:
        raise ExplainError(f"oracle {oracle}: unexpected CLAUSE_CATALOG response")
    names: list[tuple[int, str]] = []
    for tok in head[len("CLAUSES "):].split(","):
        i, sep, name = tok.partition(":")
        if not sep or not _is_ascii_digits(i.strip()):
            raise ExplainError(f"oracle {oracle}: malformed CLAUSE_CATALOG entry {tok[:60]!r}")
        names.append((int(i), name.strip()))
    sections: dict[int, str] = {}
    for ln in _run_oracle(oracle, [f"CLAUSE_CATALOG {i}" for i, _n in names], timeout):
        parts = ln.split()
        if len(parts) == 4 and parts[0] == "CLAUSE" and _is_ascii_digits(parts[1]):
            sections[int(parts[1])] = parts[3]
    return [(i, n, sections.get(i, "")) for i, n in sorted(names)]


def verify_against_oracle(cat: Catalog, oracle: Path) -> list[str]:
    errs = []
    live = [(i, n, norm_section(s)) for i, n, s in oracle_clause_catalog(oracle)]
    parsed = [(c["id"], c["name"], norm_section(c["oracle_section"]))
              for c in parse_clause_catalog(cat.repo_root)]
    if live != parsed:
        errs.append(f"oracle CLAUSE_CATALOG ({len(live)} entries) differs from parsed Clauses.lean "
                    f"({len(parsed)} entries)")
    return errs


# --------------------------------------------------------------------------------------
# Markdown rendering
# --------------------------------------------------------------------------------------


def _md_escape(s: str) -> str:
    text = re.sub(r"(?:\r\n|\r|\n)+", " ", s or "")
    return re.sub(r"(\\*)\|", lambda m: m.group(1) * 2 + r"\|", text)


def _link(text: str, anchor: str, viewer_base: str) -> str:
    """Markdown link into the Spec-Book Viewer, or plain inline code when no viewer base
    URL is configured (a bare `#req-...` fragment would be a dead link on GitHub/Gerrit)."""
    viewer_base = validate_viewer_base(viewer_base)
    if viewer_base and anchor:
        return f"[{text}]({viewer_base}{anchor})"
    return text


def catalog_markdown(doc: dict[str, Any], viewer_base: str = "") -> str:
    viewer_base = validate_viewer_base(viewer_base)
    L = ["# lean-virtio explain catalog", ""]
    o = doc.get("oasis") or {}
    if doc.get("sentence_source") == "unavailable" or not o.get("tag"):
        L.append(f"OASIS VIRTIO 1.4 ({SENTENCES_UNAVAILABLE_HINT}).")
    else:
        L.append(f"OASIS: {o.get('title', '')} `{o.get('tag', '')}` (sentences from `{doc['sentence_source']}`).")
    L.append("")
    L.append(f"## Queue clauses (source: {doc.get('clause_source', 'Clauses.lean')})")
    L.append("")
    L.append("| id | clause | OASIS § | oracle § | mapping | requirement / candidates |")
    L.append("|---:|---|---|---|---|---|")
    for c in doc["queue_clauses"]:
        target = c["requirement"] or ", ".join(c["candidates"]) or "—"
        osec = c["oracle_section"] if c["oracle_section"] != c.get("section") else ""
        L.append(f"| {c['id']} | `{c['name']}` | {c.get('section') or '—'} | {osec} | {c['mapping']} | "
                 f"{_link(_md_escape(target), c['viewer_anchor'], viewer_base)} |")
    L.append("")
    L.append("## Transport / device error tags")
    L.append("")
    L.append("| layer | tag | constructors | mapping | requirements |")
    L.append("|---|---|---|---|---|")
    for e in doc["error_tags"]:
        L.append(f"| {e['layer']} | `{e['tag']}` | {', '.join(e['constructors'])} | {e['mapping']} | "
                 f"{', '.join(e['requirements']) or '—'} |")
    L.append("")
    L.append("## Requirements")
    for layer in ("queue", "transport", "device"):
        L.append("")
        L.append(f"### {layer}")
        L.append("")
        L.append("| requirement | actor | RFC 2119 | disposition | § | AMB | sentences |")
        L.append("|---|---|---|---|---|---|---:|")
        for r in doc["requirements"]:
            if r["layer"] != layer:
                continue
            L.append(f"| {_link('`' + r['id'] + '`', r['viewer_anchor'], viewer_base)} | {r['actor']} | {r['rfc2119'] or '—'} | "
                     f"{r['disposition']} | {', '.join(r['sections'])} | {', '.join(r['ambiguity_ids']) or '—'} | "
                     f"{len(r['sentences'])} |")
    L.append("")
    return "\n".join(L)


def explanation_text(ex: dict[str, Any], viewer_base: str = "",
                     sentences_available: bool | None = None) -> str:
    """Render an `explain()` result or a bare citation (`explain_clause()`) as text.

    C listings and tables are omitted when the citation has prose sentences; a missing
    OASIS sentence inventory prints one hint instead of empty quotes."""
    viewer_base = validate_viewer_base(viewer_base)
    L = []
    p = ex.get("primary") if "primary" in ex else ex
    p = p or {}
    head = f"{p.get('kind', '?')} {p.get('id')}"
    if p.get("name") and p.get("name") != p.get("id"):
        head += f" `{p['name']}`"
    L.append(head)
    if p.get("requirement"):
        L.append(f"  requirement : {p['requirement']} ({p.get('mapping')})")
    else:
        L.append(f"  requirement : none ({p.get('mapping')})")
        for c in p.get("candidates", []):
            L.append(f"  candidate   : {c['id']}  {viewer_base}{c['viewer_anchor']}".rstrip())
        for f in p.get("flows", []):
            L.append(f"  walkthrough : {f['id']}  {viewer_base}{f['viewer_anchor']}".rstrip())
    if p.get("kind") == "policy" and p.get("note"):
        L.append(f"  policy      : {p['note']}")
    elif p.get("note"):
        L.append(f"  note        : {p['note']}")
    secs = p.get("oasis_sections") or ([p["oasis_section"]] if p.get("oasis_section") else [])
    sec_line = ", ".join(secs) or "—"
    if p.get("oracle_section") and not secs:
        sec_line = f"{p['oracle_section']} (oracle catalog)"
    elif p.get("oracle_section") and p["oracle_section"] not in secs[:1]:
        sec_line += f" (oracle catalog: {p['oracle_section']})"
    L.append(f"  OASIS §     : {sec_line}")
    if p.get("rfc2119"):
        L.append(f"  RFC 2119    : {p['rfc2119']}")
    if p.get("viewer_anchor"):
        L.append(f"  viewer      : {viewer_base}{p['viewer_anchor']}")
    for a in ex.get("ambiguities") or p.get("ambiguities") or []:
        L.append(f"  ambiguity   : {a['id']} {a['title']}")
    sents = p.get("sentences") or []
    subclause_missing = (p.get("kind") == "clause" and bool(p.get("oracle_section"))
                         and not sents and (sentences_available is False
                                            or p.get("mapping") == MAPPING_UNMAPPED))
    if (sents and not any(s.get("text") for s in sents)) or subclause_missing:
        L.append(f"  ({SENTENCES_UNAVAILABLE_HINT})")
    else:
        shown = cited_sentences(sents, ex.get("sentence_focus") or [])
        if any(not is_listing(s) for s in shown):
            shown = [s for s in shown if not is_listing(s)]
        for s in shown:
            kw = "/".join(s.get("rfc2119") or []) or "-"
            L.append(f"  [{s.get('section') or '?'} {kw}] {s.get('text')}")
        omitted = len([s for s in sents if s.get("text")]) - len(shown)
        if omitted > 0:
            L.append(f"  ({omitted} C listing / table unit(s) omitted; see --format json)")
    if ex.get("message") and ex.get("schema") == EXPLANATION_SCHEMA:
        L.append(f"  message     : {ex['message']}")
    return "\n".join(L)


# --------------------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="lv_explain.py", description=__doc__.split("\n", 1)[0])
    ap.add_argument("--repo-root", default=None, help="lean-virtio checkout (default: this file's repo)")
    ap.add_argument("--oracle", default=None,
                    help="oracle binary (default: $LEAN_VIRTIO_ORACLE or <repo>/.lake/build/bin/lean_virtio_oracle)")
    ap.add_argument("--viewer-base", default=os.environ.get("LV_VIEWER_BASE", ""),
                    help="prefix for viewer anchors, e.g. the URL of a built Spec-Book Viewer")
    sub = ap.add_subparsers(dest="cmd", required=True)
    pc = sub.add_parser("catalog", help="dump the unified all-layer catalog")
    pc.add_argument("--format", choices=("json", "md"), default="json")
    pc.add_argument("--out", default=None)
    pc.add_argument("--verify-oracle", action="store_true",
                    help="cross-check queue clauses against the oracle's CLAUSE_CATALOG")
    pe = sub.add_parser("clause", help="explain a queue clause id, requirement id, or error tag")
    pe.add_argument("id")
    pe.add_argument("--format", choices=("text", "json"), default="text")
    pf = sub.add_parser("finding", help="explain a JSON finding record (file path or '-' for stdin)")
    pf.add_argument("path")
    pf.add_argument("--format", choices=("text", "json"), default="text")
    args = ap.parse_args(argv)
    try:
        return _run(args)
    except ExplainError as exc:
        print(f"lv_explain: {exc}", file=sys.stderr)
        return 2


def read_json_input(path: str) -> Any:
    """Read one JSON document from a file or `-` (stdin); `ExplainError` on any failure."""
    try:
        if path == "-":
            raw = sys.stdin.buffer.read().decode("utf-8")
        else:
            raw = Path(path).read_bytes().decode("utf-8")
    except OSError as exc:
        raise ExplainError(f"cannot read {path}: {exc.strerror or exc}") from exc
    except UnicodeDecodeError as exc:
        raise ExplainError(f"{path}: not valid UTF-8 ({exc.reason} at byte {exc.start})") from exc
    try:
        return json.loads(raw)
    except RecursionError as exc:
        raise ExplainError(f"{path}: JSON nested too deeply") from exc
    except ValueError as exc:  # JSONDecodeError, int too large
        raise ExplainError(f"{path}: invalid JSON: {exc}") from exc


def _run(args: argparse.Namespace) -> int:
    viewer_base = validate_viewer_base(args.viewer_base)
    oracle = resolve_oracle(args.oracle) if args.oracle else None
    try:
        cat = load_catalog(args.repo_root, str(oracle) if oracle else None)
    except ExplainError:
        raise
    except (OSError, ValueError) as exc:  # includes tomllib.TOMLDecodeError
        raise ExplainError(f"cannot build catalog: {exc}") from exc
    sents_avail = cat.sentence_source != "unavailable"

    if args.cmd == "catalog":
        if args.verify_oracle:
            errs = verify_against_oracle(cat, oracle or resolve_oracle(None))
            for e in errs:
                print(f"lv_explain: {e}", file=sys.stderr)
            if errs:
                return 1
        doc = cat.to_json()
        text = (json.dumps(doc, indent=2, ensure_ascii=False, sort_keys=False) + "\n"
                if args.format == "json" else catalog_markdown(doc, viewer_base))
        if args.out:
            try:
                Path(args.out).write_text(text, encoding="utf-8")
            except OSError as exc:
                raise ExplainError(f"cannot write {args.out}: {exc.strerror or exc}") from exc
        else:
            sys.stdout.write(text)
        return 0

    if args.cmd == "clause":
        try:
            ex = explain_clause(args.id, cat)
        except ValueError as exc:  # e.g. a 5000-digit clause id
            raise ExplainError(f"invalid clause id: {exc}") from exc
        if ex.get("kind") == "unknown" or (ex.get("mapping") == MAPPING_UNMAPPED and ex.get("name") is None):
            print(f"lv_explain: unknown id {args.id!r}", file=sys.stderr)
            if args.format == "json":
                print(json.dumps(ex, indent=2, ensure_ascii=False))
            return 1
        print(json.dumps(ex, indent=2, ensure_ascii=False) if args.format == "json"
              else explanation_text(ex, viewer_base, sentences_available=sents_avail))
        return 0

    rec = read_json_input(args.path)
    ex = explain(rec, cat)
    print(json.dumps(ex, indent=2, ensure_ascii=False) if args.format == "json"
          else explanation_text(ex, viewer_base, sentences_available=sents_avail))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BrokenPipeError:  # e.g. `| head`
        sys.stderr.close()
        sys.exit(0)
