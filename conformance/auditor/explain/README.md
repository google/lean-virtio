<!--
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-->

# `conformance/auditor/explain`: OASIS Citations & Compliance Scorecard

Two Lean-free, stdlib-only Python 3.11+ tools (using `tomllib`) in the
**LeanVirtio Conformance Suite**:

- **`lv_explain.py`** — Maps any oracle verdict (queue clause IDs `0..63`, fault
  codes, verdict reasons, or transport/device error tags) to its OASIS VIRTIO 1.4
  requirement, verbatim normative sentence(s), ambiguity records (`AMB-*`), and
  [Specification Viewer](https://google.github.io/lean-virtio/) deep link.
- **`scorecard.py`** — Aggregates one or more `lv_audit.py` results (or `.jsonl`
  traces) into a deterministic **Spec Compliance Scorecard**: `scorecard.json`,
  `scorecard.md`, and a self-contained `scorecard.html`.

Catalog lookups need neither Lean nor the oracle binary: they read directly from
`LeanVirtio/Oracle/`, `traceability/ledgers/*.toml`, and the pinned OASIS spec
in `third_party/virtio-spec/` (if the submodule is absent, citations still work
without verbatim sentence quotes).

## Quickstart

```bash
# Look up an oracle clause ID, requirement ID, transport/device tag, or lv_audit rule ID
python3 -B conformance/auditor/explain/lv_explain.py clause 22
python3 -B conformance/auditor/explain/lv_explain.py clause NOTIFY_BEFORE_DRIVER_OK
python3 -B conformance/auditor/explain/lv_explain.py clause console.emerg.allow_unconfigured_write
python3 -B conformance/auditor/explain/lv_explain.py clause mmio.regs.read_value.SHMLenLow

# Dump the full citation catalog (or cross-check against the live oracle)
python3 -B conformance/auditor/explain/lv_explain.py catalog --format md > /tmp/catalog.md
python3 -B conformance/auditor/explain/lv_explain.py catalog --format json --verify-oracle

# Explain a single lv-audit finding / oracle verdict JSON record
echo '{"layer":"queue","ring":"split","outcome":3,"clauses":[22,6,63,51],"fault":15,"err":32,
       "reason":"used_len_exceeds_writable_cap"}' \
    | python3 -B conformance/auditor/explain/lv_explain.py finding -

# Generate a scorecard from traces (invokes lv_audit + oracle) or from lv-audit JSON reports
python3 -B conformance/auditor/explain/scorecard.py \
    conformance/auditor/audit/examples/*.jsonl \
    --viewer-base https://google.github.io/lean-virtio/ \
    --out-dir /tmp/sc --fail-on-violation
```

`lv_audit.py audit --explain` calls `lv_explain.explain()` automatically for every finding.

### Common Options

- `--oracle PATH` (or `$LEAN_VIRTIO_ORACLE`): oracle binary for `.jsonl` inputs,
  `catalog --verify-oracle`, or live `CLAUSE_CATALOG` loading (see
  [oracle discovery](../README.md#oracle-discovery)).
- `--viewer-base URL` (or `$LV_VIEWER_BASE`): URL prefix for Specification Viewer
  links (`https://`, `http://`, or relative paths). Without it, IDs render as
  plain inline code so reports have no dead links.
- `--no-text` (`scorecard.py`): omit verbatim OASIS sentence text and quotes from
  all output formats (`scorecard.json`, `scorecard.md`, `scorecard.html`).
- `--subject {device,driver}` (`scorecard.py`): choose which actor is judged;
  rules binding only the peer actor are reported separately rather than failing
  the subject.
- `--fail-on-violation` (`scorecard.py`): exit `1` when `summary.verdict.result`
  is `fail` (violated subject requirements/clauses, unattributed error findings,
  or audit errors). Policy findings and evidence gaps never fail the verdict.
- `--repo-root DIR`: override repository root detection.

### Exit Codes

| Code | Meaning |
| :---: | :--- |
| `0` | Success. |
| `1` | Unknown `clause` ID, `--verify-oracle` mismatch, or `FAIL` scorecard with `--fail-on-violation`. |
| `2` | Unusable input (malformed JSON/UTF-8, invalid `--viewer-base` scheme, aborted audit) or missing/failed oracle. |

## Python Library API

```python
import sys
sys.path.insert(0, "conformance/auditor/explain")
import lv_explain

ex = lv_explain.explain(verdict_record)      # lv-explain-v1 dict
lv_explain.explain_clause(22)                # citation for clause ID / req ID / tag
lv_explain.violation_clauses(verdict_record) # violated VERDICT clause slots
cat = lv_explain.load_catalog()              # cached Catalog; cat.to_json() dumps all
```

## Mapping Honesty & Scorecard Schema

Every citation carries a `mapping` basis (`exact`, `prefix`, `section`,
`ledger-mention`, or `unmapped`) so the tool never guesses a requirement link.
Scorecards classify each requirement, sentence, and queue clause into five
statuses (`violated`, `interpretation-dependent`, `conformant-exercised`,
`not-observable-for-actor`, `unexercised`).

See [`SCORECARD_FORMAT.md`](SCORECARD_FORMAT.md) for the exact schemas,
status precedence rules, and Specification Viewer anchor conventions.

For a synthetic demo walkthrough using the bundled example traces, see
[`examples/demo/README.md`](examples/demo/README.md).

## Tests

```bash
python3 -B conformance/auditor/explain/tests/test_lv_explain.py -v [--oracle PATH]
python3 -B run_tests.py -s conformance/auditor/explain
```

Oracle-dependent checks skip when the binary is absent; sentence-text checks skip
when `third_party/virtio-spec` is not checked out.
