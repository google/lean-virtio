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

# LeanVirtio Conformance

`conformance/` holds specification-conformance tooling built on top of `lean_virtio_oracle` and the OASIS VIRTIO 1.4 CS01 traceability ledgers (`traceability/ledgers/`).

In `lean-virtio`, *conformance checking* means evaluating externally observable behavior of a VIRTIO device or driver implementation against the machine-checked OASIS specification, without linking the implementation under test against Lean or mutating how it runs. Verdicts map directly to OASIS requirement IDs, verbatim specification sentences, and formalized ambiguity lanes (`LeanVirtio/Ambiguities/`).

## Components

| Directory | Purpose |
| :--- | :--- |
| [`auditor/`](auditor/README.md) | **Offline Trace Auditor**: C99 trace recorder (`recorder/`), `lv-trace-v1` offline trace auditor (`audit/`), and OASIS clause explainer & compliance scorecard generator (`explain/`). |

The stdin/stdout oracle line protocol used by oracle-backed conformance tools is specified in `LeanVirtio/Oracle/PROTOCOL.md`.

## Quickstart

See [`auditor/README.md`](auditor/README.md) for setup, recording hooks, SARIF/scorecard generation, and examples, or run all conformance tests via the repository test runner:

```bash
python3 -B run_tests.py -s conformance/auditor/recorder -s conformance/auditor/audit -s conformance/auditor/explain --require-oracle
```
