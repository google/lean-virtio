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

# Structural & Build Hygiene Linters (`tools/lint/`)

`tools/lint/` provides two deterministic, fail-closed linters:

1. **`spec_structure.py` (Rules S1–S5)** — audits `LeanVirtio/Spec/` for
   structural specification blind spots (config knobs or boolean state flags
   that compile cleanly in Lean 4 but never constrain executable behavior,
   missing device artifacts/certificates, or unguarded protocol ordering
   clauses). Consumes `build/export.json`, `build/sentences.json`,
   `traceability/ledgers/`, and [`allowlist.toml`](allowlist.toml).
2. **`build_hygiene.py` (Rules B1–B4)** — protects Lean 4.35 clean and
   incremental build performance against `import all` regressions, cross-layer
   import DAG coupling, depth creep, and `.olean.private` artifact bloat, and
   renders a Markdown build summary for `$GITHUB_STEP_SUMMARY` from
   `lake --no-ansi build` logs.

## Structural Rules (S1–S5)

| Rule | Name | What it enforces |
| :--- | :--- | :--- |
| **S1** | Zero Dead Knobs | Every field on `*Config`, `*Policy`, `*Profile`, or `*Features` structs must be used by executable spec logic (`execSemantic = true`). Never allowlistable. |
| **S2a** | Zero Ghost State Flags | Every `Bool` field on an active `*State` or `*World` struct must be `execSemantic = true` (prevents write-only readiness/open flags). Never allowlistable. |
| **S2b** | Complete Field Accounting | Every other non-`execSemantic` field must appear in `allowlist.toml` with a valid category (`observable_*`, `diagnostic_output`, `result_output`, `ring_register_shadow`, `legacy_superseded`), and observable/output fields must actually be read in a Lean proof or `LeanVirtio/Oracle/`. |
| **S3** | No Stale Allowlist | Every entry in `allowlist.toml` must match an existing non-`execSemantic` field in `build/export.json`. |
| **S4** | Per-Device Symmetry | Every concrete device `<Dev>` under `LeanVirtio/Spec/Device/` must provide mirrored `Spec/`, `Proofs/`, and `Proofs/Witnesses/` modules (`S4a`), non-zero `S*`/`P*`/`M*` mutants in `tools/mutation/device.py` (`S4b`), 100% constructor theorem coverage in `Protocol.lean` (`S4c`), both descriptor-presence flags in `DeviceEvent.chain` and references to each event in the corresponding executors (`S4d`), and a binder-free public `DeviceSpec` paired by its exact spec argument with a closed, binder-free, axiom-clean, `native_decide`-free `theorem ... : DeviceCertified <spec> _` verified kernel-exactly from `export.json` (`S4e`). |
| **S5** | Temporal Flow Closure | Every temporal/causal ordering sentence (e.g. `"before"`, `"only after"`, `"in response to"`) in a `kind = "protocol"` walkthrough in `traceability/ledgers/*.toml` must be backed by a negative witness, an ambiguity counterexample, or an explicit `order_witness`. |

## Build Hygiene Rules (B1–B4)

| Rule | Name | What it enforces |
| :--- | :--- | :--- |
| **B1** | Zero `import all` | Forbids `import all` across `LeanVirtio.lean` and `LeanVirtio/**/*.lean` so `.olean.private` edits do not trigger cascading downstream rebuilds. |
| **B2** | Import DAG Layer Boundaries | Keeps `Spec.*` isolated from `Proofs`/`Oracle`/`Tools`, keeps `LeanVirtio` isolated from `Oracle`/`Tools`, restricts full `Lean` imports to `Tools.*`, keeps `Proofs.Device.*` and `Proofs.Virtqueue.Consumer.*` decoupled from heavy `Virtqueue.StateMachine.*` and full `Transport.{Pci,Mmio}` modules, and keeps `StateMachine.Queue` decoupled from `Split.NotificationConformance`. |
| **B3** | Import DAG Depth Budget | Enforces an unweighted internal import DAG depth cap (`<= 22`, warning above `20`). |
| **B4** | `.olean` Artifact Budget | When `.lake/build/lib/lean` is present, enforces deterministic per-module and total `.olean.private` size caps. |

## Usage & Testing

```bash
# Generate prerequisites (from the repository root)
lake exe trace_export --out build/export.json
python3 -B traceability/oasis_tex.py --write

# Run the structural linter (S1-S5) and build hygiene linter (B1-B4)
python3 -B tools/lint/spec_structure.py
python3 -B tools/lint/build_hygiene.py

# Run the linters' own unit tests
python3 -B -m unittest discover -s tools/lint/tests -v
```
