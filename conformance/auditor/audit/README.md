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
trace (register accesses and per-queue service observations). `lv-audit`
replays the trace offline against `lean_virtio_oracle` and reports violations
with clause and requirement citations.

- Zero adapters: no harness, no callbacks, no guest. Log, don't adapt.
- One long-lived oracle subprocess per audit (one request line in, one
  response line out); **Python 3.11+** standard library only (`tomllib`).
- Text, JSON (`lv-audit-v1`) and SARIF 2.1.0 reports.

## Quickstart

From the repository root, with the oracle built (`lake build lean_virtio_oracle`)
or pointed to via `--oracle` / `$LEAN_VIRTIO_ORACLE`:

```bash
python3 conformance/auditor/audit/lv_audit.py validate conformance/auditor/audit/examples/split_mmio_conformant.jsonl
python3 conformance/auditor/audit/lv_audit.py audit    conformance/auditor/audit/examples/split_mmio_conformant.jsonl
python3 conformance/auditor/audit/lv_audit.py audit    conformance/auditor/audit/examples/split_mmio_used_len_overflow.jsonl --explain
python3 conformance/auditor/audit/lv_audit.py audit    conformance/auditor/audit/examples/pci_bringup_conformant.jsonl --format sarif --out audit.sarif
# Also emit notes for notifications sent while the driver suppressed them (OASIS SHOULD NOT;
# notes never change the exit code — conformant examples emit none)
python3 conformance/auditor/audit/lv_audit.py audit    conformance/auditor/audit/examples/packed_conformant.jsonl --note-should-not
# Clickable Spec-Book Viewer links in the text report and SARIF `helpUri`
python3 conformance/auditor/audit/lv_audit.py audit    conformance/auditor/audit/examples/split_mmio_used_len_overflow.jsonl --explain \
    --viewer-base https://google.github.io/lean-virtio/
```

The oracle is located by `--oracle PATH`, then `$LEAN_VIRTIO_ORACLE`, then
`<repo>/.lake/build/bin/lean_virtio_oracle`; a relative path is resolved against the
current directory (never looked up on `$PATH`). `validate` needs no oracle.
`--viewer-base URL` (or `$LV_VIEWER_BASE`) turns `viewer: #req-...` anchors into full
links and sets `helpUri` on SARIF rules (accepts `https://`, `http://`, or a
scheme-less relative path). `--strict-amb21` fails on AMB-21 feature bits (41 on
MMIO, 42 on PCI/MMIO): device offers are reported as `error` findings and driver
acceptance as `warning` findings instead of `note`s.

## What Your Trace Must Contain

A trace only supports the checks whose evidence it carries (`TRACE_FORMAT.md` §7).
Missing evidence is reported as **insufficient evidence** (`recorder.incomplete_trace`,
actor `recorder`) and `incomplete_evidence: true`, never as a device violation.

| To audit | Record | Without it |
|---|---|---|
| Transport only | every register access from the device reset on, plus `dev used_irq` (or `irq: true` on service records) for every used-buffer notification | interrupt status reads cannot be checked (`missing_irq_evidence` warning); dropped register writes desynchronise the model |
| Queue service | `descs` (+ `indirect`) and, on split rings, `avail_ring` for every buffer, plus `used` | `missing_descriptor_evidence` warning; that queue is not audited until reset |
| Write confinement | `dirty` on every record that completes buffers (`[]` if nothing was written) | `confinement_unobserved: true`; the confinement clauses are not counted as exercised |
| Recorder health | the recorder's `note` records | every `lv-rec:` note is a warning, so degraded recordings never pass silently |

## Exit Codes

| Code | Meaning |
|---|---|
| `0` | Conformant: no `error` or `warning` findings. |
| `1` | Violations found (at least one `error` or `warning`, including `recorder.incomplete_trace` warnings for a degraded trace). |
| `2` | Malformed trace (invalid JSON or UTF-8, out-of-range values, nesting too deep, ...), missing/failed oracle, or oracle protocol error. Never a Python traceback. |

## Findings

| Severity | Actor | Source |
|---|---|---|
| `error` | device | Queue verdict `outcome=3` (write confinement, `used.len` above writable capacity, used id not in flight, missed or forbidden notification, used after `DEVICE_NEEDS_RESET`), device-side `outcome=2` spec violations (`in_order_violation`, `invalid_completion_id`, `unexpected_needs_reset`, `needs_reset_cleared_without_reset`), queue service before `DRIVER_OK`, on a disabled queue, during a queue reset, while `SUSPENDED` / resuming (or consuming new buffers while suspending), or after `DEVICE_NEEDS_RESET` / `FAILED` (`TRACE_FORMAT.md` §4.3), a transport read value that differs from the model, or a device feature offer that is invalid under OASIS VIRTIO 1.4 (`TRACE_FORMAT.md` §6.2). |
| `warning` | driver | Queue verdict `outcome=2` (a driver fault the device did not latch with `DEVICE_NEEDS_RESET`), a driver register access the transport model rejects (`E:<TAG>`), a rejected `FEATURES_OK` for a valid device offer, or a ring layout `SESSION_INIT` rejects. |
| `warning` | recorder | Insufficient evidence (`recorder.incomplete_trace`): an `lv-rec:` recorder note, service records without descriptors, or interrupt status reads in a trace without notification events. |
| `note` | driver / device | Queue verdict `outcome=1` (driver violation flagged in the trace, device behavior tolerated), a `FEATURES_OK` rejected because the device offer is invalid and cannot be recovered, a feature bit 41/42 offer or acceptance (ambiguity AMB-21, `ambiguity_ids`), an MSI-X vector read-back of `NO_VECTOR` (a legal mapping failure, §4.1.5.1.2), or, with `--note-should-not` only, a notification sent under an active suppression state (`TRACE_FORMAT.md` §6.5). Notes never change the exit code. |

A driver that accepts a feature bit the device did not offer gets a `features_ok_rejected`
warning; if the device keeps `FEATURES_OK` anyway, the Status read is a device error and
the rest of the trace is audited against the features masked to the offer, without a
cascade of follow-on findings (`TRACE_FORMAT.md` §6.2). Zero-length descriptors are
accepted by default (`allow_zero_len_desc: true`, OASIS VIRTIO 1.4 states no rule against
them); under the opt-in strict policy `allow_zero_len_desc: false` they get rule id
`queue.policy.zero_len_descriptor` and no requirement (`TRACE_FORMAT.md` §6.4).

`ruleId` (SARIF) / `rule_id` (JSON) is the oracle clause name (e.g.
`split.used.len_and_write_bounds`) for queue findings, and the
`traceability/ledgers/*.toml` requirement id (e.g. `lifecycle.notify.no_before_driver_ok`)
for transport findings. Missed or forbidden notifications cite the ring's notification
requirement: §2.8.10 for packed rings, §2.7.7.2 for split rings, chosen by
`VIRTIO_F_EVENT_IDX` (`TRACE_FORMAT.md` §6.3). Device findings only cite requirements whose ledger
`actor` is `device` or `invariant`; when no normative device sentence governs a
read value (e.g. `num_queues`, `queue_desc_lo`), the rule id is `pci.common.read_value.<register>`
or `mmio.regs.read_value.<register>` and `requirement` is `null`. With `--explain`, each finding gets the verbatim OASIS
sentences from `conformance/auditor/explain/lv_explain.py`;
if that library is absent the audit still runs and prints a warning. Identical citation
blocks are printed once; repeats say `(same OASIS citation as line N above)`. When the
oracle obligation is stronger than the quoted wording (e.g. a `SHOULD NOT` sentence that
the oracle enforces as `MUST_NOT`), the quote ends with `(oracle: MUST_NOT)`.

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

`verdicts` holds every queue verdict (conformant ones included) plus every
transport finding; `exercised` lists the clauses and requirements that were
checked without a violation. On exit code `2` the document is
`{"format": "lv-audit-v1", "verdict": "error", "error": "...", ...}`.
Transport findings carry `step` (the oracle step token), `tag` (the oracle
outcome token), `register`, and for value mismatches `expected` / `observed`.
Every queue verdict carries the exact oracle request and response so it can be
reproduced by piping the request lines into `lean_virtio_oracle`. Findings may carry
`ambiguity_ids` (e.g. `["AMB-21"]`) when the specification is ambiguous, and
`incomplete_evidence: true` when they report missing evidence. Producer `note` records
other than `lv-rec:` notes are listed under `trace_notes` and are not findings.

## Examples

| File | Transport | Expected |
|---|---|---|
| [`split_mmio_conformant.jsonl`](examples/split_mmio_conformant.jsonl) | MMIO bring-up, split queue, interrupt ack, reset | exit 0 |
| [`packed_conformant.jsonl`](examples/packed_conformant.jsonl) | queue-only (configuration in header), packed queue, event suppression | exit 0 |
| [`pci_bringup_conformant.jsonl`](examples/pci_bringup_conformant.jsonl) | PCI bring-up with MSI-X, `VIRTIO_F_EVENT_IDX`, config change, reset | exit 0 |
| [`split_mmio_used_len_overflow.jsonl`](examples/split_mmio_used_len_overflow.jsonl) | `split_mmio_conformant` with the synthetic device over-reporting `used.len` (line 36) | exit 1, one `error` |

All examples are synthetic; they do not describe any particular implementation.

## Tests

```bash
python3 -B -m unittest discover -s conformance/auditor/audit/tests -v
```

Oracle-dependent tests skip when the binary is not built.
