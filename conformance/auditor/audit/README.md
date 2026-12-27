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

# `lv-audit`: Offline Trace Auditor

`lv-audit` checks a VIRTIO device implementation against the executable OASIS
VIRTIO 1.4 specification **without changing how the device behaves**. The
device logs what it already does as an [`lv-trace-v1`](TRACE_FORMAT.md) JSONL
trace (register accesses and per-queue service observations), and `lv-audit`
replays that trace offline against `lean_virtio_oracle`.

- **Zero adapters:** no test harness, callbacks, or custom guest required.
- **Minimal dependencies:** Python 3.11+ standard library only (`tomllib`),
  talking to one long-lived `lean_virtio_oracle` subprocess per run.
- **Report formats:** terminal text (`--explain`), JSON (`lv-audit-v1`), and
  SARIF 2.1.0.

## Quickstart

From the repository root (see [oracle discovery](../README.md#oracle-discovery)
for how `lean_virtio_oracle` is located; `validate` needs no oracle):

```bash
# Validate trace syntax and schema (Lean-free)
python3 -B conformance/auditor/audit/lv_audit.py validate \
    conformance/auditor/audit/examples/split_mmio_conformant.jsonl

# Audit a conformant trace (exit 0)
python3 -B conformance/auditor/audit/lv_audit.py audit \
    conformance/auditor/audit/examples/split_mmio_conformant.jsonl

# Audit a broken trace with verbatim OASIS citations and Specification Viewer links (exit 1)
python3 -B conformance/auditor/audit/lv_audit.py audit --explain \
    --viewer-base https://google.github.io/lean-virtio/ \
    conformance/auditor/audit/examples/split_mmio_used_len_overflow.jsonl

# Export SARIF 2.1.0 for GitHub Code Scanning / IDE diagnostics
python3 -B conformance/auditor/audit/lv_audit.py audit --format sarif --out audit.sarif \
    conformance/auditor/audit/examples/pci_bringup_conformant.jsonl
```

### Key CLI Options

- `--oracle PATH` (or `$LEAN_VIRTIO_ORACLE`): path to `lean_virtio_oracle`.
- `--explain`: attach verbatim OASIS sentences and ambiguity notes via
  [`../explain/lv_explain.py`](../explain/lv_explain.py) (identical citation blocks
  are deduplicated).
- `--format {text,json,sarif}` & `--out PATH`: choose output format and file.
- `--viewer-base URL` (or `$LV_VIEWER_BASE`): turn `#req-...` anchors into
  clickable [Specification Viewer](https://google.github.io/lean-virtio/) links
  and populate SARIF `helpUri` (accepts `https://`, `http://`, or relative paths).
- `--note-should-not`: emit `note` findings when a device notifies while the
  driver suppressed notifications (Split OASIS `SHOULD NOT`; Packed §2.8.10
  has no explicit `SHOULD NOT`; never changes exit code).
- `--strict-amb21`: treat feature bits 41/42 (`AMB-21`) as `error` (device offer)
  or `warning` (driver acceptance) instead of `note`.

## Exit Codes

| Code | Meaning |
| :---: | :--- |
| `0` | **Conformant:** no `error` or `warning` findings. |
| `1` | **Violations or degraded trace:** at least one `error` or `warning` (including `recorder.incomplete_trace`). |
| `2` | **Input or oracle error:** malformed JSON/UTF-8, out-of-range values, missing/failed oracle, or protocol error. |

## Findings & Evidence

A trace only supports the checks whose evidence it carries. Missing evidence is
always reported as a `recorder.incomplete_trace` warning (`incomplete_evidence: true`),
never as a false device violation — see [`TRACE_FORMAT.md`](TRACE_FORMAT.md) §7
for the full capability table.

| Severity | Actor | What it represents |
| :--- | :--- | :--- |
| `error` | `device` | Device spec/safety violations: queue `outcome=3` (write confinement, `used.len` overflow, notification obligations), device-side `outcome=2` violations, queue-service gate violations (`DRIVER_OK`, disabled/resetting/suspended queue), register read-value mismatches, or invalid device feature offers. |
| `warning` | `driver` | Driver-side faults (`outcome=2` not latched with `DEVICE_NEEDS_RESET`), rejected driver register accesses (`E:<TAG>`), rejected `FEATURES_OK`, or invalid ring layouts. |
| `warning` | `recorder` | Insufficient trace evidence (`recorder.incomplete_trace`): `lv-rec:` degradation notes, missing descriptors, or ISR reads without notification events. |
| `note` | `driver` / `device` | Informational items that never change the exit code: tolerated driver violations (`outcome=1`), `AMB-21` feature bits, legal MSI-X `NO_VECTOR` read-backs, or `--note-should-not` notifications. |

For detailed rule-ID mapping, feature-offer recovery, notification clause
resolution, and opt-in policies (such as `allow_zero_len_desc`), see
[`TRACE_FORMAT.md`](TRACE_FORMAT.md) §6.

## JSON Report (`--format json`)

```json
{"format": "lv-audit-v1", "tool": {"name": "lv-audit", "version": "0.1.0"},
 "trace": "t.jsonl", "trace_format": "lv-trace-v1", "transport": "mmio",
 "subject_actor": "device", "layers": ["queue", "transport"], "steps": 39,
 "verdict": "conformant | violations",
 "summary": {"records": 39, "transport_steps": 39, "queue_steps": 2,
             "oracle_requests": 9, "findings": {"error": 0, "warning": 0, "note": 0}},
 "exercised": {"clauses": [3, 5], "clause_names": ["..."], "requirements": ["..."]},
 "incomplete_evidence": false, "incomplete_notes": [],
 "confinement_unobserved": false, "trace_notes": [{"line": 2, "text": "..."}],
 "verdicts": [ {"line": 32, "layer": "queue", "ring": "split", "queue": 0,
                "severity": null, "actor": "device", "outcome": 0, "clauses": [8, 6, 22, 19],
                "rule_id": "split.desc.total_len_and_no_loops", "section": "2.7.5.2",
                "reason": "ok", "message": "...",
                "oracle": {"request": "SESSION_STEP ...", "response": "VERDICT ..."}} ],
 "findings": [ "the non-null-severity subset of verdicts" ]}
```

- `verdicts` contains every queue verdict (including conformant ones) plus every
  transport finding; `exercised` lists clauses and requirements checked without
  violation.
- Every queue verdict embeds the exact `oracle.request` / `oracle.response` pair
  so it can be reproduced directly against `lean_virtio_oracle`.
- On exit code `2`, the report is `{"format": "lv-audit-v1", "verdict": "error", "error": "...", ...}`.

## Examples

All bundled examples are synthetic and do not represent any real implementation:

| File | Scenario | Expected |
| :--- | :--- | :--- |
| [`split_mmio_conformant.jsonl`](examples/split_mmio_conformant.jsonl) | MMIO bring-up, split queue, interrupt ack, reset | exit `0` |
| [`packed_conformant.jsonl`](examples/packed_conformant.jsonl) | Queue-only trace, packed queue, event suppression | exit `0` |
| [`pci_bringup_conformant.jsonl`](examples/pci_bringup_conformant.jsonl) | PCI bring-up with MSI-X, `VIRTIO_F_EVENT_IDX`, config change, reset | exit `0` |
| [`split_mmio_used_len_overflow.jsonl`](examples/split_mmio_used_len_overflow.jsonl) | Synthetic device over-reporting `used.len` (line 36) | exit `1` (1 `error`) |

## Tests

```bash
python3 -B -m unittest discover -s conformance/auditor/audit/tests -v
```

Oracle-dependent tests skip cleanly when the binary is not built.
