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

# LeanVirtio Conformance Suite

`conformance/` provides VIRTIO 1.4 CS01 conformance testing and offline trace
auditing with OASIS clause citations, SARIF diagnostics, and compliance
scorecards. All suite tools use Python 3.11+ (stdlib only; `tomllib` is
required) or C99 with no external dependencies, and the device or VMM under
test never links against Lean.

- **Lean-free components** (no Lean installation required): the **Queue
  Conformance Runner** (`queue/`), trace **Recorder** (`recorder/`), and
  **Clause Explainer** (`explain/` catalog and citation lookups).
- **Oracle-backed components**: the **Offline Trace Auditor**
  (`audit/lv_audit.py`) and trace-based scorecards (`explain/scorecard.py` on
  raw traces) invoke a compiled `lean_virtio_oracle` binary built from source
  with `lake build lean_virtio_oracle`. Prebuilt release binaries are not
  currently published; once built, the standalone oracle binary can be copied
  to Lean-free hosts or CI runners and referenced with `--oracle` or
  `LEAN_VIRTIO_ORACLE`.

## Two workflows

| Workflow | Components | VMM-side change | What you get |
|---|---|---|---|
| **Offline Trace Auditor** | [`recorder/lv_trace_recorder.h`](recorder/) + [`audit/lv_audit.py`](audit/) + [`explain/`](explain/) | A few C99 hook calls (one `read_guest` callback plus `lv_rec_reg_access`, `lv_rec_queue_begin`/`end`) | Exact `lv-trace-v1` traces from real runs, audited offline against `lean_virtio_oracle` with OASIS clause citations, SARIF 2.1.0, and per-requirement scorecards |
| **Queue Conformance Runner** | [`queue/`](queue/) C99 runner (`conformance_runner.h`) + 68 OASIS Virtqueue vectors | About 7 C/FFI callbacks (`create`, `init_queue`, `reset_device`, `write_guest_ram`, `read_guest_ram`, `kick_and_quiesce`, `destroy`) | Your queue implementation run directly against the published split, packed, framing-twin, and consumer vectors (`--structural-only` for real devices) |
| **Zero-code transport log bridge** | [`recorder/convert_log.py`](recorder/) + [`audit/lv_audit.py`](audit/) | Zero code (existing text logs + small regex rule file) | An `lv-trace-v1` trace — primarily for the **transport layer** (plus `used_irq`), since text logs rarely carry descriptor chains or dirty byte spans |

All oracle-backed tools find `lean_virtio_oracle` the same way: `--oracle PATH`,
then the `LEAN_VIRTIO_ORACLE` environment variable, then
`<repo>/.lake/build/bin/lean_virtio_oracle`.

## Quickstart

### 0. Get the sources with the pinned OASIS spec (30 seconds)

The verbatim OASIS sentence citations in `explain/` are read from the pinned
`third_party/virtio-spec` submodule. Clone recursively, or initialize the
submodule in an existing checkout. Source tarballs do not include it; without
it, findings are still reported with clause/section references, without quoted
sentence text.

```bash
git clone --recursive https://github.com/google/lean-virtio.git && cd lean-virtio
# or, in an existing checkout:
git submodule update --init
```

### 1. Build the oracle (for Offline Trace Auditing)

Skip this step if you only need the Lean-free **Queue Conformance Runner**
(step 4) or **Clause Explainer** catalog (`lv_explain.py` in step 3).

Prebuilt `lean_virtio_oracle` binaries are not currently distributed via GitHub
Releases. Build the oracle from source with
[`elan`](https://github.com/leanprover/elan) (the Lean toolchain is pinned in
`lean-toolchain`; the first build takes a while):

```bash
lake build lean_virtio_oracle      # -> .lake/build/bin/lean_virtio_oracle
```

Once built, the standalone binary can be copied to machines or CI runners
without Lean installed and passed via `--oracle PATH` or
`LEAN_VIRTIO_ORACLE=PATH`. Note that `lean_virtio_oracle --version` reports
the OASIS specification version the oracle implements (`1.4.0`), not the suite
release tag; record the release tag or `git rev-parse HEAD` next to your
results (see [`PROTOCOL.md`](PROTOCOL.md) §4).

Smoke test:

```bash
echo "VIRTQ_NEED_EVENT|65533|3|65530" | "${LEAN_VIRTIO_ORACLE:-.lake/build/bin/lean_virtio_oracle}"
# RES|1
```

### 2. Audit an example trace (about 1 minute)

Run these commands from the repository root:

```bash
# A conformant split-queue trace: exit code 0.
python3 -B conformance/audit/lv_audit.py audit conformance/audit/examples/split_mmio_conformant.jsonl

# A deliberately broken trace, explained clause by clause: exit code 1.
python3 -B conformance/audit/lv_audit.py audit --explain \
    --viewer-base https://google.github.io/lean-virtio/ \
    conformance/audit/examples/split_mmio_used_len_overflow.jsonl

# The same findings as SARIF 2.1.0, for code-scanning UIs.
python3 -B conformance/audit/lv_audit.py audit --format sarif \
    --viewer-base https://google.github.io/lean-virtio/ \
    --out /tmp/findings.sarif \
    conformance/audit/examples/split_mmio_used_len_overflow.jsonl
```

`lv-audit` exit codes are `0` conformant, `1` violations found, and `2`
malformed input or an oracle error. Useful options:

- `--viewer-base URL` (or `LV_VIEWER_BASE`): turns citations into clickable
  links to the [Side-by-Side Specification Viewer](https://google.github.io/lean-virtio/),
  and fills SARIF `helpUri`.
- `--note-should-not`: adds a `note` when a device notifies while OASIS says it
  SHOULD NOT. This is off by default and never changes the exit code.
- `--strict-amb21`: elevates offering feature bits 41 or 42 (ambiguity `AMB-21`)
  from `note` to `error` (and driver acceptance of those bits to `warning`).

Before writing hooks, check which records each check needs in the capability
table in [`audit/TRACE_FORMAT.md`](audit/TRACE_FORMAT.md) §7. Missing evidence
is reported as an evidence gap (`recorder.incomplete_trace`), never as a device
violation.

### 3. Explain a clause & generate a scorecard (30 seconds)

```bash
python3 -B conformance/explain/lv_explain.py clause 0
python3 -B conformance/explain/lv_explain.py catalog --format md | head -40

# Per-requirement scorecard over one or more traces or lv-audit JSON results.
# It opens with a PASS/FAIL verdict and a violations table.
python3 -B conformance/explain/scorecard.py conformance/audit/examples/*.jsonl --stdout md | head -40

# Write scorecard.json, scorecard.md and a self-contained scorecard.html.
python3 -B conformance/explain/scorecard.py conformance/audit/examples/*.jsonl \
    --viewer-base https://google.github.io/lean-virtio/ \
    --out-dir /tmp/lv-scorecard
```

Pass `--fail-on-violation` to make the scorecard a CI gate: it exits `1` on any
violated requirement or queue clause, any unattributed error, or any input
audit with violations (for the selected `--subject`). Pass `--viewer-base URL`
for clickable Spec Viewer links; without it the reports contain no dead
`#anchor` links. See [`explain/examples/demo/README.md`](explain/examples/demo/README.md)
for the reproducible demo command.

### 4. Run the Queue Conformance Runner (1 minute)

To test your own queue implementation, link the C99 runner and implement the
7 callbacks in `conformance/queue/c/conformance_runner.h`. Every field and
return code is documented there. There are two starting points:

- [`queue/examples/minimal_c_sut.c`](queue/examples/minimal_c_sut.c) is a
  from-scratch split-queue device in about 220 lines.
- [`queue/examples/rust_ffi_skeleton.rs`](queue/examples/rust_ffi_skeleton.rs)
  is a Rust FFI skeleton with no crates. Its `build.rs` uses only
  `std::process::Command`.

```bash
cc -std=c99 -O2 -Wall -Wextra -DVQ_CONF_LIBRARY_ONLY -I conformance/queue/c \
    conformance/queue/examples/minimal_c_sut.c conformance/queue/c/conformance_runner.c \
    -o /tmp/minimal_sut
/tmp/minimal_sut conformance/queue/vectors        # split-only: unsupported vectors are skipped, 0 failed
```

To self-verify the vectors with the built-in Python reference checker (for
contributors and CI, no external SUT hook):

```bash
python3 -B conformance/queue/tests/run_conformance.py conformance/queue/vectors
python3 -B conformance/queue/tests/run_conformance.py --structural-only conformance/queue/vectors
```

The C99 runner reads the guest-visible used ring back after every kick and
verifies it against what the device reported. Without `VIRTIO_F_IN_ORDER`,
completions may arrive in any order.

- Use `--structural-only` (or `VQ_CONF_CHECK_STRUCTURAL_ONLY`) when your
  device's payload semantics differ from the synthetic reference device. It
  requires devices that complete each chain within `kick_and_quiesce`; see
  [`queue/README.md`](queue/README.md) for exactly which checks it skips.
- Filter optional features you do not implement with `--no-indirect` or
  `--supported-features=HEX` (`vq_conf_run_opts.supported_features`). Those
  vectors are reported as skipped, not failed.
- `--continue-on-error` shows every failing vector with its step, its OASIS
  note, and expected vs observed values.

The C API has a single ABI for v0.1.x: `vq_conf_run_opts`, initialized with
`VQ_CONF_RUN_OPTS_INIT`, plus `vq_conf_summary`, `vq_conf_run_directory` and
`vq_conf_run_suite_file`. FFI bindings should assert
`vq_conf_abi_version() == VQ_CONF_ABI_VERSION`.

### 5. Record traces from your own implementation (2 minutes)

- **A few lines of C/Rust (`lv_trace_recorder.h`):** `#include "lv_trace_recorder.h"`
  and add the hook calls shown in [`recorder/README.md`](recorder/README.md).
  That README also covers real-implementation patterns: lazy devices that peek
  without consuming (`lv_rec_queue_abort`), threading, async completion, queue
  reset and suspend/resume hooks, and Rust FFI
  ([`recorder/examples/rust_ffi_skeleton.rs`](recorder/examples/rust_ffi_skeleton.rs)).
  `recorder/examples/toy_device.c` is a complete synthetic device requiring
  about a dozen added lines per transport, each marked `/* lv-rec */`:

  ```bash
  cc -std=c99 -Wall -Werror -I conformance/recorder \
      conformance/recorder/examples/toy_device.c -o /tmp/toy_device
  /tmp/toy_device -o /tmp/toy.jsonl && \
      python3 -B conformance/audit/lv_audit.py audit /tmp/toy.jsonl          # exit 0
  /tmp/toy_device --bug -o /tmp/bug.jsonl && \
      python3 -B conformance/audit/lv_audit.py audit --explain /tmp/bug.jsonl # exit 1
  ```

- **Zero code (transport-log bridge):** write a rule file (JSON, or TOML on
  Python 3.11+) that maps your existing log lines to trace records, then audit.
  Try it first on the bundled synthetic log:

  ```bash
  python3 -B conformance/recorder/convert_log.py --stats -o /tmp/example.jsonl \
      conformance/recorder/examples/example_rules.json \
      conformance/recorder/examples/example_device.log
  python3 -B conformance/audit/lv_audit.py audit --explain /tmp/example.jsonl
  ```

## Layout

| Path | Contents |
|---|---|
| [`PROTOCOL.md`](PROTOCOL.md) | Versioned stdin/stdout oracle line protocol (v1) and the stability policy for v0.1.x |
| [`audit/`](audit/) | `lv-trace-v1` format (`TRACE_FORMAT.md`, JSON schema), `lv_audit.py`, and example traces |
| [`explain/`](explain/) | All-layer clause and requirement catalog, `explain()` library, scorecard generator (`SCORECARD_FORMAT.md`) |
| [`recorder/`](recorder/) | `lv_trace_recorder.h`, `convert_log.py`, Rust FFI skeleton, and the synthetic toy device |
| [`queue/`](queue/) | Queue conformance vectors, C99 runner, `SCHEMA.md`, C and Rust starter examples, and internal vector verification tests |
| [`run_tests.py`](run_tests.py) | Runs every `conformance/*/tests/test_*.py` suite |

## Running the suite's own tests

```bash
python3 -B conformance/run_tests.py                      # uses the default oracle path
python3 -B conformance/run_tests.py --oracle /path/to/lean_virtio_oracle -v
python3 -B conformance/run_tests.py -k audit -k explain  # selected components only
```

Suites skip their oracle-dependent cases when the default oracle binary is
missing, and skip their C cases when no `cc` is available. `--require-oracle`
(or an explicit `--oracle` / `LEAN_VIRTIO_ORACLE` pointing to an invalid path)
turns a missing oracle into a failure. The script exits non-zero if any suite
fails or skips all of its tests.

## Scope and limitations

- **Fixed vectors and offline trace analysis.** The suite does not include a
  fuzzer or mutator; the Offline Trace Auditor evaluates recorded traces
  without injecting new stimulus, and the Queue Conformance Runner replays the
  68 fixed vectors in `conformance/queue/vectors/`.
- **What is observable.** A trace can only show what your hooks record. For
  example, diff-based dirty-range detection in the recorder cannot see
  same-value writes, nor writes outside the snapshotted buffers. Use
  `lv_rec_note_write()` for exact reporting. Each component's README lists its
  own limitations.
- **Verdicts follow the specification.** The oracle is derived directly from
  the machine-checked Lean specification, so its verdicts are only as complete
  as the clauses formalized there. Where OASIS is ambiguous, the explanation
  names the ambiguity lane rather than picking a side.
- **Auditor-side heuristics.** A few rules live in `lv_audit.py` rather than in
  the oracle. These are not machine-checked; each is documented in
  [`audit/TRACE_FORMAT.md`](audit/TRACE_FORMAT.md) §6–§7:
  - continuing a replay after an invalid feature offer or an unoffered-bit
    acceptance
  - the queue-service gate (no service before `DRIVER_OK`, while a queue is
    disabled, while `SUSPENDED` / resuming, or after `DEVICE_NEEDS_RESET` /
    `FAILED`)
  - evidence-gap detection
- **Not covered.** Legacy and transitional PCI, device-specific configuration
  spaces beyond 64 bytes in `TRANSPORT_*_TRACE`, and queues offloaded to
  another process that the host cannot hook.
- **Synthetic examples only.** The examples come from synthetic traces and the
  toy and reference devices in this directory. None of them are results for any
  real implementation.
