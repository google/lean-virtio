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

# `conformance/auditor/explain`: OASIS citations and Spec Compliance Scorecard

Two Lean-free, stdlib-only Python 3.11+ tools in the **LeanVirtio Conformance Suite** (they use `tomllib`):

- **`lv_explain.py`** builds one citation catalog across every oracle layer. It maps
  every oracle verdict (queue clause ids `0 .. 63`, fault codes, verdict reasons, and
  transport/device error tags) to its OASIS VIRTIO 1.4 requirement, the OASIS section,
  the **verbatim** normative sentence or sentences with their RFC 2119 keywords, the
  related ambiguity records (`AMB-*`), and a Spec-Book Viewer deep link.
- **`scorecard.py`** turns one or more Offline Trace Auditor (`lv_audit.py`) results into
  a per-requirement, per-sentence and per-clause **Spec Compliance Scorecard**:
  `scorecard.json`, `scorecard.md` (verdict, violations table and coverage bars first)
  and a self-contained `scorecard.html` (no external assets; light/dark theme; status and
  layer filters).

Neither tool needs Lean, and neither needs the oracle to build the catalog. All data comes
from files in this repository:

- `LeanVirtio/Oracle/Virtqueue/{Clauses,Session}.lean`: the clause catalog, fault and reason
  encodings, and verdict records
- `LeanVirtio/Oracle/{Transport,Device}/Eval.lean`: the error tags
- `traceability/ledgers/*.toml`: requirements, sentence ids, and `AMB-*` records
- the pinned OASIS sources in `third_party/virtio-spec`, read through
  `traceability/oasis_tex.py`. A generated `build/sentences.json` is used when it
  exists. Otherwise the tool extracts sentences in-process and writes nothing. Without the
  submodule (e.g. a source tarball) the tools still run; citations then print
  `(OASIS sentence text unavailable; run 'git submodule update --init' ...)`.

The oracle quirk fixes shared with the auditor (notification clause behind clause 63,
the fault-20 stand-in clause, `resolve_oracle`) are imported from
`conformance/auditor/audit/lv_audit.py`; there is no second copy here.

## Quickstart

```bash
# Explain an oracle clause id, a requirement id, or a transport/device tag
python3 -B conformance/auditor/explain/lv_explain.py clause 22
python3 -B conformance/auditor/explain/lv_explain.py clause 63
python3 -B conformance/auditor/explain/lv_explain.py clause NOTIFY_BEFORE_DRIVER_OK
python3 -B conformance/auditor/explain/lv_explain.py clause console.emerg.allow_unconfigured_write
python3 -B conformance/auditor/explain/lv_explain.py clause mmio.regs.read_value.SHMLenLow   # lv_audit rule ids too

# Dump the whole catalog
python3 -B conformance/auditor/explain/lv_explain.py catalog --format md > /tmp/catalog.md
python3 -B conformance/auditor/explain/lv_explain.py catalog --format json --verify-oracle   # cross-checks CLAUSE_CATALOG

# Explain one lv-audit finding / oracle verdict record
echo '{"layer":"queue","ring":"split","outcome":3,"clauses":[22,6,63,51],"fault":15,"err":32,
       "reason":"used_len_exceeds_writable_cap"}' | python3 -B conformance/auditor/explain/lv_explain.py finding -

# Scorecard straight from traces (runs the Offline Trace Auditor, needs the oracle) or from lv-audit JSON
python3 -B conformance/auditor/explain/scorecard.py conformance/auditor/audit/examples/*.jsonl --out-dir /tmp/sc
python3 -B conformance/auditor/audit/lv_audit.py audit my_trace.jsonl --format json --out /tmp/a.json
python3 -B conformance/auditor/explain/scorecard.py /tmp/a.json --out-dir /tmp/sc --fail-on-violation
# Open /tmp/sc/scorecard.html in a browser; link rule ids into the published Spec-Book Viewer:
python3 -B conformance/auditor/explain/scorecard.py /tmp/a.json --out-dir /tmp/sc \
    --viewer-base https://google.github.io/lean-virtio/
# Omit verbatim OASIS sentence text and quotes from all outputs (JSON, Markdown, and HTML):
python3 -B conformance/auditor/explain/scorecard.py /tmp/a.json --out-dir /tmp/sc --no-text
# Judge the driver instead of the device (only rules binding the subject can be violated)
python3 -B conformance/auditor/explain/scorecard.py /tmp/a.json --out-dir /tmp/sc-driver --subject driver
```

`lv_audit.py audit --explain` attaches `lv_explain.explain()` to every finding.

Global options:

- `--oracle PATH`: the oracle binary. The default is `$LEAN_VIRTIO_ORACLE`, then
  `<repo>/.lake/build/bin/lean_virtio_oracle`; a relative path is resolved against the
  current directory, never through `$PATH`. When given explicitly, the queue clause
  catalog comes from the oracle's live `CLAUSE_CATALOG` instead of `Clauses.lean`. It is
  also used by `catalog --verify-oracle` and by `.jsonl` scorecard inputs.
- `--viewer-base URL`: a Spec-Book Viewer URL prefix for links (e.g.
  `https://google.github.io/lean-virtio/`). You can also set `LV_VIEWER_BASE`. Only
  `https://`, `http://`, or relative paths (with no `:` scheme before the first `/`, `?`,
  or `#`) are accepted; invalid or unsafe URL schemes exit with code 2. Without it,
  `scorecard.md`/`.html` and `catalog --format md` emit plain inline code instead of
  links, so a file viewed on a code host has no dead links.
- `--repo-root DIR`

Exit codes (both tools): `0` success; `1` an unknown `clause` id, a `--verify-oracle`
mismatch, or (scorecard) a FAIL verdict with `--fail-on-violation`; `2` unusable input:
unreadable or non-UTF-8 files, malformed JSON or field types, an aborted audit
(`"verdict": "error"`), or an oracle that is missing, crashes or times out.

### `--fail-on-violation`

The scorecard verdict (`summary.verdict.result`) is **FAIL** when any of these is
non-zero: violated subject requirements, violated queue clauses (including the
section-mapped sub-clauses 50..63 such as `consumer.contract.dirty_outside_writable`),
audit errors in the inputs, inputs whose audit verdict is `violations`, or error findings
without a derivable requirement (unmapped tags such as `E:BAD_QSIZE`, read-value
mismatches with no ledger requirement, protocol errors). Oracle policy findings
(zero-length descriptors) and evidence gaps (`confinement_unobserved`,
`incomplete_notes`, `recorder.incomplete_trace`) are reported but never fail the verdict.

### Library

```python
import sys; sys.path.insert(0, "conformance/explain")
import lv_explain
ex = lv_explain.explain(verdict_record)      # lv-explain-v1 dict
lv_explain.explain_clause(22)                # citation for a clause id / requirement id / tag
lv_explain.violation_clauses(verdict_record) # which VERDICT clause slots name the violation
cat = lv_explain.load_catalog()              # cached Catalog; cat.to_json() is the full catalog
```

## Honest mapping

Every citation carries a `mapping` basis. The tool never invents a link:

| `mapping` | When |
|---|---|
| `exact` | The oracle clause name is a ledger requirement id. This covers clause ids 0..49. |
| `prefix` | The longest dotted prefix of the clause name is a ledger requirement id. |
| `section` | Fine-grained oracle sub-clauses such as `consumer.contract.*`, `*.fault.needs_reset_latched` and the event-suppression branches. They cite the verbatim sentences of the oracle-declared OASIS section. Requirements and walkthroughs from the same section are listed as `candidates` and never chosen for you. |
| `ledger-mention` | A transport or device error constructor or tag is named in a ledger record. |
| `unmapped` | Nothing could be derived. The tool reports exactly that. |

`lv_explain.py catalog` prints the current counts. Most transport/device error tags are
`unmapped` today, because the ledgers do not name the error constructors. Linking them
needs a ledger change, not a guess.

## Scorecard

There are five statuses (in `status_order` precedence): `violated`,
`interpretation-dependent`, `conformant-exercised`, `not-observable-for-actor`, and
`unexercised`. [`SCORECARD_FORMAT.md`](SCORECARD_FORMAT.md) defines them exactly, and
also gives:

- the JSON schema
- how violated clauses are derived from verdict record literals in `Session.lean`
- the viewer anchor scheme, so a future Spec-Book Viewer overlay can consume
  `scorecard.json` without changes here

Demo scorecards are **generated on demand** (into `/tmp/sc`, never committed to the
repository) from the four synthetic example traces in `conformance/auditor/audit/examples/`, one
of which is a mutated reference device that over-reports `used.len`. See
[`examples/demo/README.md`](examples/demo/README.md) or run:

```bash
python3 -B conformance/auditor/explain/scorecard.py conformance/auditor/audit/examples/*.jsonl \
    --out-dir /tmp/sc \
    --viewer-base https://google.github.io/lean-virtio/
```

Pass `--no-text` to omit verbatim OASIS sentence text and quotes from all generated
formats (`scorecard.json`, `scorecard.md`, and `scorecard.html`):

```bash
python3 -B conformance/auditor/explain/scorecard.py conformance/auditor/audit/examples/*.jsonl \
    --no-text --out-dir /tmp/sc \
    --viewer-base https://google.github.io/lean-virtio/
```

## Tests

```bash
python3 -B conformance/auditor/explain/tests/test_lv_explain.py -v [--oracle PATH]
python3 -B run_tests.py -s conformance/auditor/explain
```

Tests that need the oracle skip cleanly when the binary is missing. These are the live
`CLAUSE_CATALOG` cross-check and the demo scorecard generation/determinism check.
Sentence-text checks skip when `third_party/virtio-spec` is not checked out.
