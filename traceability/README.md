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

# OASIS VIRTIO 1.4 ↔ LeanVirtio Traceability

`traceability/` owns the machine-checked mapping between the pinned OASIS VIRTIO 1.4 CS01 specification (`third_party/virtio-spec/`) and the Lean 4 formalization (`LeanVirtio/`).

## Pipeline Overview

```text
third_party/virtio-spec/*.tex,.h,.c ──oasis_tex.py──────▶ build/sentences.json
LeanVirtio/ (with @[oasis] tags)    ──lake exe trace_export─▶ build/export.json
traceability/ledgers/*.toml         ──────────┐
                                              ▼
                                      check_trace.py (R1–R13) ──▶ build/trace.json
                                                                      │
                                              tools/viewer/build_site.py ──▶ dist/index.html
```

## Layout

- `ledgers/` — Hand-written TOML ledgers (`virtqueue.toml`, `transport.toml`, `device_console.toml`, `device_entropy.toml`).
- `oasis_tex.py` — Deterministic LaTeX/C parser extracting SHA-256-pinned OASIS sentences into `build/sentences.json`.
- `check_trace.py` — Fail-closed traceability verifier enforcing rules R1–R13 and emitting `build/trace.json`.
- `tests/` — Positive and negative unit tests for extraction, rich display parity, alignment rules, and R1–R13 verification.

Two Lean components complete the pipeline inside `LeanVirtio/`:
- `LeanVirtio/Trace/Attr.lean` — Precompiled `@[oasis]` and `@[oasis_condition]` environment attributes.
- `LeanVirtio/Tools/TraceExport/` — `lake exe trace_export` kernel environment exporter writing `build/export.json`.

## Ledger Schema (`ledgers/*.toml`)

Each ledger file sets `schema_version = 1` and contains four top-level tables:

- `[[requirements]]` — Normative clause records with `id`, `sentence_ids` (from `build/sentences.json`), `actor` (`driver` / `device` / `invariant`), `modality` (`must`, `must_not`, `should`, `should_not`, `may`, `descriptive`), `disposition` (`formalized`, `implied`, `interpretation`, `gap`, `out-of-scope`), bound Lean declarations, positive/negative witnesses, and optional `[[requirements.alignments]]` phrase-to-Lean anchors.
- `[ambiguities.<AMB-ID>]` — Specification ambiguity entries (`AMB-*`, `AMB-CON-*`, `AMB-ENT-*`) linking OASIS sections, summaries, related Lean declarations, and `linked_requirements`.
- `[[flows]]` — Protocol and algorithm walkthroughs used by the Spec Viewer, with `sentence_ids`, operational `declarations`, `related_requirements`, `[[flows.alignments]]`, `[[flows.unaligned]]` reasons, and `[[flows.state_map]]`.
- `[[glossary]]` — Term-to-declaration mappings resolved against the pinned OASIS text.

A ledger row can cover several obligations. Each `@[oasis "…" obligation]`
theorem states one of them. Mark public helpers with `@[oasis_helper]`.
Helpers can supply `refinement` evidence, as can private `@[model_check "…"]`
proofs. Neither counts toward obligation coverage. A `witness` may be a private
example or a public `@[oasis_helper]` theorem, never an `obligation`. The
exporter records helper status in `isHelper` and Lean visibility in `isPrivate`,
and keeps private proofs available by their unique source names.

## Verification Rules (R1–R13)

`check_trace.py` fails closed on any violation across thirteen rules:

| Rule | Check |
| :--- | :--- |
| **R1 (Pin)** | All 14 pinned OASIS source files in `third_party/virtio-spec/` match their SHA-256 digests and `build/sentences.json`. |
| **R2 (Exhaustive)** | 100% of required sentences (`required == true`) are classified in `ledgers/*.toml` with zero orphan IDs or unmapped `@[oasis]` tags. |
| **R3 (Roles)** | Each authored public theorem outside `LeanVirtio.RC11` has either exactly one `obligation` binding or `@[oasis_helper]`, never both. A `witness` may be private or public (`@[oasis_helper]`), and cannot also claim an `obligation`. Each `formalized` / `implied` requirement has `definition`, `refinement`, and `witness` declarations; every `interpretation` requirement has an `interpretation` declaration. |
| **R4 (Conditions)** | Every feature-gated requirement reaches its `@[oasis_condition]` projection in the kernel dependency graph. |
| **R5 (Hygiene)** | Every exported Lean declaration depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `native_decide`, `partial`, `unsafe`, `extern`, or `implemented_by`. |
| **R6 (Resolution)** | Every `§x.y...` citation across Lean sources, `README.md`, and `ledgers/*.toml` resolves in the OASIS section table. |
| **R7 (Ambiguities)** | Bidirectional consistency between `[[requirements]]` and `[ambiguities.*]`. |
| **R8 (Alignment)** | Every `[[requirements.alignments]]` entry resolves its sentence, unique `oasis_span`, and Lean target (declaration, field projection, or `.ilean` usage line), and every test vector in `tests/oracle/vectors/*.json` names exported Lean declarations. |
| **R9 (Display)** | Layout-preserving table/code `display_html` round-trips identically to `sentence.text` via `oasis_tex.plain_text`. |
| **R10 (Glossary)** | Every `[[glossary]]` entry names an exported Lean declaration and a term present in the pinned OASIS text. |
| **R11 (Flows)** | Every `[[flows]]` walkthrough resolves its `sentence_ids`, declarations, witnesses, `related_requirements`, alignments, and `state_map`. |
| **R12 (Coverage)** | Every unit in a flow's `sentence_ids` is aligned, covered by a normative requirement, or carries an explicit `[[flows.unaligned]]` reason. |
| **R13 (Temporal)** | Sequential temporal/causal protocol steps in `[[flows]]` satisfy witness closure (`tools/lint/spec_structure.py`). |

## Usage & Outputs

```bash
lake exe trace_export --out build/export.json
python3 -B traceability/oasis_tex.py --write
python3 -B traceability/oasis_tex.py --check
python3 -B traceability/check_trace.py
```

Generated artifacts live in `build/` (gitignored):
- `build/sentences.json` — Deterministic OASIS sentence inventory (`oasis_tex.py`).
- `build/export.json` — Kernel environment reflection payload (`trace_export`).
- `build/trace.json` — Validated OASIS ↔ Lean traceability graph consumed by `tools/viewer/build_site.py`.
