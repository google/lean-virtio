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

# LeanVirtio Offline Trace Auditor

`conformance/auditor/` checks a VIRTIO 1.4 device or VMM implementation against
the machine-checked OASIS specification **offline**, using traces recorded from
real runs. The device under test **never links against Lean** and its runtime
behavior is never modified.

```text
  Real VMM / Device (e.g. QEMU)
    ├─ Option A (full audit): include C99 header `recorder/lv_trace_recorder.h`
    └─ Option B (log bridge): convert existing text logs with `recorder/convert_log.py`
          │
          ▼  lv-trace-v1 JSONL trace
  audit/lv_audit.py  ◀──▶  lean_virtio_oracle (compiled from Lean 4 spec)
          │
          ▼
  Text (--explain)  |  JSON (lv-audit-v1)  |  SARIF 2.1.0  |  Scorecard (MD / HTML)
```

All suite scripts use **Python 3.11+** (stdlib only; `tomllib` is required) and
**C99** with zero external dependencies:

- **Lean-free components** (no Lean installation required): the trace
  **Recorder** (`recorder/`) and **Clause Explainer** (`explain/` catalog and
  citation lookups).
- **Oracle-backed components**: the **Offline Trace Auditor**
  (`audit/lv_audit.py`) and trace-based scorecards (`explain/scorecard.py` on
  `.jsonl` traces) invoke a standalone `lean_virtio_oracle` binary built from
  source with `lake build lean_virtio_oracle`. Once built, you can copy that
  single binary to Lean-free hosts or CI runners.

---

## 1. Prerequisites & 1-Minute Smoke Test

### Clone with the pinned OASIS spec submodule

Verbatim OASIS sentence quotes in `--explain` and scorecards are read from the
pinned `third_party/virtio-spec` submodule (without it, audits still run and
report section/requirement IDs without quoted text):

```bash
git clone --recursive https://github.com/google/lean-virtio.git && cd lean-virtio
# or, in an existing checkout:
git submodule update --init
```

### Build `lean_virtio_oracle`

Install [`elan`](https://github.com/leanprover/elan) (the Lean version is pinned
in `lean-toolchain`), then build the oracle once from the repository root:

```bash
lake build lean_virtio_oracle      # -> .lake/build/bin/lean_virtio_oracle
```

Verify the oracle and auditor on the bundled synthetic traces:

```bash
# Conformant split-queue trace -> exit 0
python3 -B conformance/auditor/audit/lv_audit.py audit \
    conformance/auditor/audit/examples/split_mmio_conformant.jsonl

# Deliberately broken trace with verbatim OASIS citations -> exit 1
python3 -B conformance/auditor/audit/lv_audit.py audit --explain \
    --viewer-base https://google.github.io/lean-virtio/ \
    conformance/auditor/audit/examples/split_mmio_used_len_overflow.jsonl
```

---

## 2. Recording Traces from Your Device

Choose the integration path that fits your device or VMM:

| Integration path | Best for | Guide |
| :--- | :--- | :--- |
| **QEMU walkthrough** | Step-by-step hooks for QEMU (`hw/virtio/` PCI & MMIO) | [`QEMU_GUIDE.md`](QEMU_GUIDE.md) |
| **C99 single-header recorder** | Full transport + queue auditing in any C/C++ or Rust VMM (`lv_trace_recorder.h`, toy device, Rust FFI skeleton) | [`recorder/README.md`](recorder/README.md) |
| **Text log converter** | Zero-code transport auditing from existing structured device logs (`convert_log.py`) | [`recorder/LOG_CONVERTER.md`](recorder/LOG_CONVERTER.md) |
| **Emit JSONL directly** | Custom instrumentation writing `lv-trace-v1` records | [`audit/TRACE_FORMAT.md`](audit/TRACE_FORMAT.md) |

Before writing custom hooks, check [`audit/TRACE_FORMAT.md`](audit/TRACE_FORMAT.md)
§7 to see which records each check requires. Missing evidence is always reported
as `recorder.incomplete_trace`, never as a false device violation.

---

## 3. Auditing Traces & Generating Reports

### Oracle discovery

All oracle-backed tools locate `lean_virtio_oracle` in this order (relative paths
are resolved against the current directory, never via `$PATH`):

1. `--oracle PATH`
2. `LEAN_VIRTIO_ORACLE` environment variable
3. `<repo>/.lake/build/bin/lean_virtio_oracle`

`lean_virtio_oracle --version` reports the OASIS spec version (`1.4.0`), not the
repository release tag; record `git rev-parse HEAD` alongside audit artifacts.

### Common commands

```bash
# 1. Validate trace syntax and schema (Lean-free, fast)
python3 -B conformance/auditor/audit/lv_audit.py validate trace.jsonl

# 2. Audit with verbatim OASIS citations and Specification Viewer links
python3 -B conformance/auditor/audit/lv_audit.py audit --explain \
    --viewer-base https://google.github.io/lean-virtio/ trace.jsonl

# 3. Export SARIF 2.1.0 (for GitHub Code Scanning / IDE diagnostics)
python3 -B conformance/auditor/audit/lv_audit.py audit --format sarif \
    --viewer-base https://google.github.io/lean-virtio/ \
    --out audit.sarif trace.jsonl

# 4. Generate a Markdown + HTML compliance scorecard (with CI gate exit code)
python3 -B conformance/auditor/explain/scorecard.py \
    conformance/auditor/audit/examples/*.jsonl \
    --viewer-base https://google.github.io/lean-virtio/ \
    --out-dir /tmp/lv-scorecard --fail-on-violation

# 5. Look up any queue clause ID, requirement ID, or transport error tag (Lean-free)
python3 -B conformance/auditor/explain/lv_explain.py clause 0
python3 -B conformance/auditor/explain/lv_explain.py clause NOTIFY_BEFORE_DRIVER_OK
```

For all CLI flags, exit codes, and report schemas, see [`audit/README.md`](audit/README.md)
and [`explain/README.md`](explain/README.md).

---

## 4. Layout & Running Tests

| Path | Contents |
| :--- | :--- |
| [`QEMU_GUIDE.md`](QEMU_GUIDE.md) | End-to-end QEMU instrumentation and troubleshooting guide |
| [`recorder/`](recorder/README.md) | C99 recorder (`lv_trace_recorder.h`), `convert_log.py`, Rust FFI skeleton, and toy device |
| [`audit/`](audit/README.md) | `lv_audit.py`, `lv-trace-v1` format ([`TRACE_FORMAT.md`](audit/TRACE_FORMAT.md)), and synthetic examples |
| [`explain/`](explain/README.md) | OASIS clause explainer (`lv_explain.py`) and compliance scorecard generator (`scorecard.py`) |
| [`LeanVirtio/Oracle/PROTOCOL.md`](../../LeanVirtio/Oracle/PROTOCOL.md) | Versioned stdin/stdout oracle line protocol (v1) and stability policy |

Run the auditor's own test suite from the repository root:

```bash
python3 -B run_tests.py -s conformance/auditor
python3 -B run_tests.py -s conformance/auditor --oracle /path/to/lean_virtio_oracle --require-oracle -v
```

Suites skip oracle-dependent cases when the default binary is absent (unless
`--require-oracle` is passed) and skip C cases when no `cc` is available.

---

## 5. Scope and Limitations

- **Offline trace analysis only.** The auditor evaluates recorded traces without
  injecting stimulus or mutating device behavior.
- **Observability limits.** Diff-based dirty-range detection cannot see
  same-value writes or writes outside snapshotted descriptor buffers; use
  `lv_rec_note_write()` (optionally with `LV_REC_F_NO_DIFF`) for exact write
  reporting. See [`recorder/README.md`](recorder/README.md#limitations-of-diff-based-dirty-ranges).
- **Specification-bound verdicts.** Verdicts match the machine-checked Lean 4
  specification. Where OASIS is ambiguous, findings cite the formalized
  ambiguity lane (`AMB-*`) rather than guessing.
- **Auditor-side checks.** A small set of lifecycle/evidence checks live in
  `lv_audit.py` rather than the oracle (feature-offer recovery, queue-service
  gating around `DRIVER_OK` / `SUSPENDED` / `DEVICE_NEEDS_RESET` / `FAILED`, and
  evidence-gap detection); see [`audit/TRACE_FORMAT.md`](audit/TRACE_FORMAT.md)
  §6–§7.
- **Not covered.** Legacy and transitional PCI, device-specific configuration
  spaces beyond 64 bytes in `TRANSPORT_*_TRACE`, and queues offloaded to
  out-of-process or kernel backends that the host process cannot hook.
- **Bundled examples are synthetic.** The example traces and toy devices in this
  directory are synthetic and do not represent test results for any real VMM.
