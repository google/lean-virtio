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

"""Convert an existing text log into an `lv-trace-v1` trace with regex rules.

Zero-code path for device implementations that already log register accesses
and queue activity as text: write a small rule file instead of instrumenting
the device. See `conformance/auditor/recorder/README.md` ("Zero-code path") and
`examples/example_rules.json` / `examples/example_device.log`.

Rule file (JSON or TOML; requires Python 3.11+, standard library only):

    {
      "format": "lv-convert-rules-v1",
      "header": { ...static lv-trace-v1 header record... },        (optional)
      "values": { "<group>": { "<log text>": <json value>, ... } }, (optional)
      "rules": [
        {"match": "<python regex with (?P<name>...) groups>",
         "emit":   { ...record template... }}          -> write one record now
        {"match": "...", "header": { ...template... }} -> header from the log
        {"match": "...", "key": "{q}", "begin": {...}} -> start a pending record
        {"match": "...", "key": "{q}", "append": {"<list field>": <item template>}}
                                                 (the list field name may be a template)
        {"match": "...", "key": "{q}", "set": {...}}   -> merge fields into it
        {"match": "...", "key": "{q}", "set": {...}, "end": true} -> write it
      ]
    }

Templates: a string that is exactly "{name}" becomes the (mapped, typed) value
of group `name`; decimal strings become integers, "true"/"false" booleans,
everything else stays a string (lv-trace-v1 accepts "0x..." integers). A
field whose group did not participate in the match is omitted. Strings with
embedded "{name}" are formatted as text. `values` maps raw group text to JSON
values (globally or per rule). The first matching rule wins; unmatched lines
are ignored. Input logs are read as UTF-8; undecodable bytes become U+FFFD.

A line whose rule cannot be applied (template error, append/set/end without
a pending record) produces no output; it is counted as `dropped` in
`--stats` and reported as a problem. A log in which no line matched any rule,
or that produced no record besides the header, is also a problem: that is
what a log-format drift looks like, and it must not pass as an empty but
conformant trace.

Exit codes: 0 success, 1 problems under --strict, 2 bad rule file, unreadable
input or I/O error.
"""

from __future__ import annotations

import argparse
import copy
import io
import json
import re
import sys
import tomllib
from pathlib import Path
from typing import Any, Iterable, TextIO

RULES_FORMAT = "lv-convert-rules-v1"
_TOP_KEYS = frozenset({"format", "header", "values", "rules", "comment", "_license"})
_PLACEHOLDER = re.compile(r"\{([A-Za-z_][A-Za-z0-9_]*)\}")
_DEC = re.compile(r"^[0-9]+$")
_INT_MAX_DIGITS = 48


class RuleError(Exception):
    """Malformed rule file."""


class Rule:
    def __init__(self, idx: int, raw: dict[str, Any], global_values: dict[str, Any]) -> None:
        if not isinstance(raw, dict) or "match" not in raw:
            raise RuleError(f"rule {idx}: must be an object with a 'match' regex")
        known = {"name", "match", "emit", "header", "begin", "append", "set", "end", "key",
                 "values", "comment"}
        unknown = set(raw) - known
        if unknown:
            raise RuleError(f"rule {idx}: unknown keys {sorted(unknown)}")
        name_raw = raw.get("name", f"rule{idx}")
        if not isinstance(name_raw, str):
            raise RuleError(f"rule {idx}: 'name' must be a string")
        self.name = name_raw
        if not isinstance(raw["match"], str):
            raise RuleError(f"rule {self.name}: 'match' must be a regex string")
        try:
            self.regex = re.compile(raw["match"])
        except (re.error, RecursionError, OverflowError) as exc:
            raise RuleError(f"rule {self.name}: bad regex: {exc}") from exc
        self.emit = raw.get("emit")
        self.header = raw.get("header")
        self.begin = raw.get("begin")
        self.append = raw.get("append")
        self.set = raw.get("set")
        end_raw = raw.get("end", False)
        if not isinstance(end_raw, bool):
            raise RuleError(f"rule {self.name}: 'end' must be a boolean")
        self.end = end_raw
        key_raw = raw.get("key", "")
        if not isinstance(key_raw, str):
            raise RuleError(f"rule {self.name}: 'key' must be a string")
        self.key = key_raw
        if self.append is not None and not isinstance(self.append, dict):
            raise RuleError(f"rule {self.name}: 'append' must map list fields to item templates")
        for fld in ("emit", "header", "begin", "set"):
            val = getattr(self, fld)
            if val is not None and not isinstance(val, dict):
                raise RuleError(f"rule {self.name}: '{fld}' must be an object template")
        actions = [self.emit is not None, self.header is not None,
                   any(x is not None for x in (self.begin, self.append, self.set)) or self.end]
        if sum(actions) != 1:
            raise RuleError(f"rule {self.name}: use exactly one of emit / header / "
                            "begin|append|set|end")
        values = dict(global_values)
        values.update(_check_values(raw.get("values"), f"rule {self.name}: 'values'"))
        self.values = values


def _check_values(vals: Any, where: str) -> dict[str, dict[str, Any]]:
    """`values` must map group names to objects (raw log text -> JSON value)."""
    if vals is None:
        return {}
    if not isinstance(vals, dict):
        raise RuleError(f"{where} must be an object mapping group names to objects")
    for grp, vmap in vals.items():
        if not isinstance(vmap, dict):
            raise RuleError(f"{where}: group '{grp}' must map raw log text to JSON values")
    return vals


def _coerce(text: str) -> Any:
    if len(text) <= _INT_MAX_DIGITS and _DEC.match(text):
        try:
            return int(text)
        except ValueError:
            return text
    low = text.lower()
    if low == "true":
        return True
    if low == "false":
        return False
    return text


_MISSING = object()


def _str_fields_for(rec: dict[str, Any]) -> frozenset[str]:
    """Fields that lv-trace-v1 requires to remain strings even if numeric/boolean text."""
    fields: set[str] = set()
    typ = rec.get("type")
    if typ == "note":
        fields.add("text")
    elif typ == "header":
        fields.add("producer")
    if rec.get("event") == "config_change":
        fields.add("data")
    return frozenset(fields)


def _render(tmpl: Any, groups: dict[str, str | None], values: dict[str, Any], *,
            coerce: bool = True, string_fields: frozenset[str] = frozenset()) -> Any:
    if isinstance(tmpl, str):
        whole = _PLACEHOLDER.fullmatch(tmpl)
        if whole:
            name = whole.group(1)
            if name not in groups:
                raise RuleError(f"template references unknown group '{name}'")
            raw = groups[name]
            if raw is None:
                return _MISSING
            vmap = values.get(name)
            if isinstance(vmap, dict) and raw in vmap:
                return copy.deepcopy(vmap[raw])
            return _coerce(raw) if coerce else raw

        missing = False

        def sub(m: re.Match[str]) -> str:
            nonlocal missing
            name = m.group(1)
            if name not in groups:
                raise RuleError(f"template references unknown group '{name}'")
            val = groups[name]
            if val is None:
                missing = True
                return ""
            return val

        rendered = _PLACEHOLDER.sub(sub, tmpl)
        return _MISSING if missing else rendered
    if isinstance(tmpl, list):
        out = [_render(x, groups, values) for x in tmpl]
        return _MISSING if any(x is _MISSING for x in out) else out
    if isinstance(tmpl, dict):
        res: dict[str, Any] = {}
        for k in ("type", "event"):
            if k in tmpl:
                r = _render(tmpl[k], groups, values)
                if r is not _MISSING:
                    res[k] = r
        eff_str_fields = string_fields | _str_fields_for(res)
        for k, v in tmpl.items():
            if k in ("type", "event"):
                continue
            r = _render(v, groups, values, coerce=(k not in eff_str_fields))
            if r is not _MISSING:
                res[k] = r
        return res
    return copy.deepcopy(tmpl)


def load_rules(path: Path) -> dict[str, Any]:
    try:
        raw = path.read_bytes()
    except OSError as exc:
        raise RuleError(f"{path}: cannot read rule file: {exc.strerror or exc}") from exc
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise RuleError(f"{path}: rule file is not valid UTF-8: {exc}") from exc
    try:
        if path.suffix.lower() == ".toml":
            try:
                data = tomllib.loads(text)
            except tomllib.TOMLDecodeError as exc:
                raise RuleError(f"{path}: invalid TOML: {exc}") from exc
        else:
            try:
                data = json.loads(text)
            except json.JSONDecodeError as exc:
                raise RuleError(f"{path}: invalid JSON: {exc}") from exc
    except (RecursionError, ValueError) as exc:  # nesting depth, huge integers
        raise RuleError(f"{path}: unreadable rule file: {exc}") from exc
    if not isinstance(data, dict) or data.get("format") != RULES_FORMAT:
        raise RuleError(f"{path}: expected an object with \"format\": \"{RULES_FORMAT}\"")
    unknown_top = set(data) - _TOP_KEYS
    if unknown_top:
        raise RuleError(f"{path}: unknown top-level keys {sorted(unknown_top)}")
    if not isinstance(data.get("rules"), list) or not data["rules"]:
        raise RuleError(f"{path}: 'rules' must be a non-empty list")
    return data


class Converter:
    """Streaming log -> lv-trace-v1 converter."""

    def __init__(self, rules_doc: dict[str, Any]) -> None:
        if not isinstance(rules_doc, dict) or rules_doc.get("format") != RULES_FORMAT:
            raise RuleError(f"expected an object with \"format\": \"{RULES_FORMAT}\"")
        unknown_top = set(rules_doc) - _TOP_KEYS
        if unknown_top:
            raise RuleError(f"unknown top-level keys {sorted(unknown_top)}")
        if not isinstance(rules_doc.get("rules"), list) or not rules_doc["rules"]:
            raise RuleError("'rules' must be a non-empty list")
        gvals = _check_values(rules_doc.get("values"), "'values'")
        self.rules = [Rule(i, r, gvals) for i, r in enumerate(rules_doc["rules"])]
        self.static_header = rules_doc.get("header")
        if self.static_header is not None and not isinstance(self.static_header, dict):
            raise RuleError("'header' must be an object")
        self.header_done = False
        self._warned_no_header = False
        self.pending: dict[str, dict[str, Any]] = {}
        self.stats = {"lines": 0, "matched": 0, "records": 0, "dropped": 0}
        self.problems: list[str] = []
        self.out: list[dict[str, Any]] = []

    def _write(self, rec: dict[str, Any], lineno: int | None = None) -> None:
        if not self.header_done:
            if rec.get("type") == "header":
                self.header_done = True
            elif self.static_header is not None:
                self._emit_header(copy.deepcopy(self.static_header))
            elif not self._warned_no_header:
                self._warned_no_header = True
                where = f"line {lineno}: " if lineno is not None else "end of log: "
                self.problems.append(f"{where}record before any header (add a static 'header' "
                                     "or a header rule)")
        self.out.append(rec)
        self.stats["records"] += 1

    def _emit_header(self, fields: dict[str, Any]) -> None:
        hdr: dict[str, Any] = {"type": "header", "format": "lv-trace-v1"}
        hdr.update(fields)
        self.header_done = True
        self.out.append(hdr)
        self.stats["records"] += 1

    def feed(self, lineno: int, line: str) -> None:
        self.stats["lines"] += 1
        line = line.rstrip("\r\n")
        for rule in self.rules:
            m = rule.regex.search(line)
            if not m:
                continue
            self.stats["matched"] += 1
            groups = m.groupdict()
            try:
                self._apply(rule, groups, lineno)
            except RuleError as exc:
                self.stats["dropped"] += 1
                self.problems.append(f"line {lineno}: rule {rule.name}: {exc} (line dropped)")
            return

    def _apply(self, rule: Rule, groups: dict[str, str | None], lineno: int) -> None:
        vals = rule.values
        if rule.header is not None:
            if self.header_done:
                self.problems.append(f"line {lineno}: duplicate header ignored")
                return
            rendered_hdr = _render(rule.header, groups, vals,
                                   string_fields=frozenset({"producer"}))
            hdr = copy.deepcopy(self.static_header) if self.static_header is not None else {}
            hdr.update(rendered_hdr)
            self._emit_header(hdr)
            return
        if rule.emit is not None:
            rendered = _render(rule.emit, groups, vals)
            self._write(rendered, lineno=lineno)
            return

        key_val = _render(rule.key, groups, vals) if rule.key else ""
        key = "" if key_val is _MISSING else str(key_val)

        # Render all templates and check target types before mutating any state.
        begin_rec: dict[str, Any] | None = None
        if rule.begin is not None:
            begin_rec = _render(rule.begin, groups, vals)

        base_rec = begin_rec if begin_rec is not None else self.pending.get(key)
        if base_rec is None:
            self.stats["dropped"] += 1
            self.problems.append(f"line {lineno}: rule {rule.name}: no pending record for "
                                 f"key '{key}' (missing begin rule?); line dropped")
            return

        appends: list[tuple[str, Any]] = []
        if rule.append is not None:
            for fld_tmpl, item_tmpl in rule.append.items():
                fld = _render(fld_tmpl, groups, vals)  # field names may be templates too
                item = _render(item_tmpl, groups, vals)
                if fld is _MISSING or item is _MISSING:
                    continue
                fld_str = str(fld)
                if fld_str in base_rec and not isinstance(base_rec[fld_str], list):
                    raise RuleError(f"cannot append to non-list field '{fld_str}'")
                appends.append((fld_str, item))

        set_fields: dict[str, Any] | None = None
        if rule.set is not None:
            set_fields = _render(rule.set, groups, vals,
                                 string_fields=_str_fields_for(base_rec))

        # Commit mutations atomically.
        if begin_rec is not None:
            if key in self.pending:
                self.problems.append(f"line {lineno}: rule {rule.name}: previous pending "
                                     f"record for key '{key}' flushed without an end rule")
                self._write(self.pending.pop(key), lineno=lineno)
            self.pending[key] = begin_rec
            rec = begin_rec
        else:
            rec = self.pending[key]

        for fld_str, item in appends:
            target = rec.setdefault(fld_str, [])
            if not isinstance(target, list):
                raise RuleError(f"cannot append to non-list field '{fld_str}'")
            target.append(item)
        if set_fields is not None:
            rec.update(set_fields)
        if rule.end:
            self._write(self.pending.pop(key), lineno=lineno)

    def finish(self) -> list[dict[str, Any]]:
        for key, rec in list(self.pending.items()):
            self.problems.append(f"end of log: pending record for key '{key}' had no end "
                                 "rule; flushed")
            self._write(rec, lineno=None)
        self.pending.clear()
        if not self.header_done and self.static_header is not None:
            self._emit_header(copy.deepcopy(self.static_header))
        if self.stats["matched"] == 0:
            self.problems.append(f"no log line matched any rule ({self.stats['lines']} line(s) "
                                 "read); check the rule regexes against the log format")
        elif not any(r.get("type") != "header" for r in self.out):
            self.problems.append("no record besides the header was produced")
        return self.out


def convert(rules_doc: dict[str, Any], lines: Iterable[str]) -> tuple[list[dict[str, Any]], Converter]:
    conv = Converter(rules_doc)
    for i, line in enumerate(lines, start=1):
        conv.feed(i, line)
    return conv.finish(), conv


def write_jsonl(records: list[dict[str, Any]], fp: TextIO) -> None:
    for rec in records:
        fp.write(json.dumps(rec, separators=(",", ":"), allow_nan=False) + "\n")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Convert a text log into an lv-trace-v1 trace using regex rules.")
    ap.add_argument("rules", type=Path, help="rule file (JSON or TOML)")
    ap.add_argument("log", help="input log file, or - for stdin")
    ap.add_argument("-o", "--out", help="output trace (default: stdout)")
    ap.add_argument("--strict", action="store_true",
                    help="exit 1 on any problem: a dropped line, an unterminated record, "
                         "no matching line, or no record besides the header")
    ap.add_argument("--stats", action="store_true",
                    help="print line/match/record/dropped counts to stderr")
    args = ap.parse_args(argv)
    try:
        rules_doc = load_rules(args.rules)
        if args.log == "-":
            if hasattr(sys.stdin, "buffer"):
                stdin = io.TextIOWrapper(sys.stdin.buffer, encoding="utf-8", errors="replace")
                try:
                    records, conv = convert(rules_doc, stdin)
                finally:
                    stdin.detach()  # leave sys.stdin usable
            else:
                records, conv = convert(rules_doc, sys.stdin)
        else:
            with open(args.log, encoding="utf-8", errors="replace") as fp:
                records, conv = convert(rules_doc, fp)
    except (RuleError, OSError, UnicodeError, RecursionError) as exc:
        print(f"convert_log: error: {exc}", file=sys.stderr)
        return 2
    try:
        if args.out:
            with open(args.out, "w", encoding="utf-8") as fp:
                write_jsonl(records, fp)
        else:
            write_jsonl(records, sys.stdout)
    except (OSError, TypeError, ValueError) as exc:
        print(f"convert_log: error: {exc}", file=sys.stderr)
        return 2
    for p in conv.problems:
        print(f"convert_log: warning: {p}", file=sys.stderr)
    if args.stats:
        s = conv.stats
        print(f"convert_log: {s['lines']} line(s), {s['matched']} matched, "
              f"{s['records']} record(s), {s['dropped']} dropped", file=sys.stderr)
    return 1 if (args.strict and conv.problems) else 0


if __name__ == "__main__":
    sys.exit(main())
