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

`conformance/auditor/` checks a VIRTIO 1.4 CS01 device or VMM implementation
against the machine-checked OASIS specification **offline**, using traces
recorded from real runs. The VMM or device under test **never links against
Lean** and never has its runtime behavior mutated.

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
  single binary to Lean-free hosts or CI runners and pass `--oracle PATH` or
  `LEAN_VIRTIO_ORACLE=PATH`.

---

## 1. Prerequisites & 1-Minute Smoke Test

### Clone with the pinned OASIS spec submodule

Verbatim OASIS sentence quotes in `--explain` and scorecards are read from the
pinned `third_party/virtio-spec` submodule (without it, audits still run and
report section/requirement IDs without quoted sentence text):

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

## 2. End-to-End Walkthrough: Auditing QEMU

This section shows how to record a real guest boot and I/O session from
**QEMU** and audit it against the OASIS VIRTIO 1.4 oracle.

### Why hook `lv_trace_recorder.h` instead of using QEMU `-trace`?

QEMU's built-in `-trace` events (`hw/virtio/trace-events`) do **not** log
`virtio_pci_common_read`/`write`, and `virtio_mmio_read` does not log returned
register values, descriptor chains, or written guest-memory byte ranges.
`convert_log.py` therefore cannot produce a full transport + queue audit from
stock QEMU `-trace` output.

Instead, add the single-header C99 recorder
([`recorder/lv_trace_recorder.h`](recorder/lv_trace_recorder.h)) directly into
QEMU's `hw/virtio/` layer (~40 lines of glue code across 3 files). The recorder
automatically walks descriptor tables (including indirect chains), snapshots
buffers, diffs dirty byte spans, and streams `lv-trace-v1` JSONL directly to a
file.

> **Start with `virtio-rng-pci`.** It has 1 queue, services buffers
> synchronously inside `handle_output`, and exercises the full modern PCI
> bring-up + queue path as soon as a Linux guest boots. Once that trace audits
> cleanly, expand to multi-queue or asynchronous devices (`virtio-blk-pci`,
> `virtio-net-pci`, etc.).

### Step 1: Add `lv_trace_recorder.h` to QEMU's build

1. Copy the single header into QEMU's virtio directory:

   ```bash
   cp conformance/auditor/recorder/lv_trace_recorder.h /path/to/qemu/hw/virtio/
   ```

2. Create a small helper file `/path/to/qemu/hw/virtio/lv_qemu_trace.c` (so
   `LV_TRACE_RECORDER_IMPLEMENTATION` is compiled in exactly one translation
   unit) and register it in `/path/to/qemu/hw/virtio/meson.build`:

   ```meson
   # In hw/virtio/meson.build, next to files('virtio.c'):
   system_virtio_ss.add(files('lv_qemu_trace.c'))
   ```

   If you plan to audit devices with more than 8 queues, define
   `LV_REC_MAX_QUEUES` (up to 256) before including the header in both the
   header/wrapper and `lv_qemu_trace.c`.

### Step 2: Wire `read_guest` and recorder lifecycle

Create a small shared header (e.g. `hw/virtio/lv_qemu_trace.h`) and
`hw/virtio/lv_qemu_trace.c`. Each audited `VirtIODevice` gets one `lv_rec *`
protected by a `QemuMutex` (because `lv_rec` is not thread-safe and QEMU may
access registers from vCPU threads while servicing queues on the main loop or
an IOThread).

```c
/* hw/virtio/lv_qemu_trace.c */
#include "qemu/osdep.h"
#include "hw/virtio/virtio.h"
#include "hw/virtio/virtio-pci.h"
#include "system/memory.h"

#define LV_REC_MAX_QUEUES 64
#define LV_TRACE_RECORDER_IMPLEMENTATION
#include "lv_trace_recorder.h"

/* Recorder callback: reads guest memory through the device's own DMA
 * AddressSpace (so VIRTIO_F_ACCESS_PLATFORM / vIOMMU IOVAs translate too). */
static int lv_qemu_read_guest(void *ctx, uint64_t gpa, void *buf, size_t len)
{
    VirtIODevice *vdev = ctx;
    return address_space_read(vdev->dma_as, gpa, MEMTXATTRS_UNSPECIFIED,
                              buf, len) == MEMTX_OK ? 0 : -1;
}
```

Open the recorder once the device is plugged (for PCI: at the end of
`virtio_pci_device_plugged()` in `hw/virtio/virtio-pci.c`, after
`vdev->host_features` and queues are finalized; close it in
`virtio_pci_device_unplugged()`). Filter by `vdev->device_id` (e.g.
`VIRTIO_ID_RNG`) so you get one clean trace file per device:

```c
/* Example: open a recorder for virtio-rng-pci when LV_TRACE_OUT is set. */
const char *path = getenv("LV_TRACE_OUT");
if (path && vdev->device_id == VIRTIO_ID_RNG && virtio_pci_modern(proxy)) {
    uint16_t max_sizes[LV_REC_MAX_QUEUES];
    unsigned nq = (unsigned)virtio_get_num_queues(vdev);
    for (unsigned i = 0; i < nq && i < LV_REC_MAX_QUEUES; i++) {
        max_sizes[i] = (uint16_t)virtio_queue_get_num(vdev, i);
    }

    /* Describe guest RAM ranges visible to the device (adjust to your `-m`
     * size / machine memory map, or populate via QEMU's MemoryRegion API). */
    static const lv_rec_range ram[] = {
        { .base = 0x0, .len = 0x40000000ULL }, /* e.g. 1 GiB guest RAM */
    };

    FILE *fp = fopen(path, "wb");
    lv_rec_config cfg = {
        .transport        = LV_REC_PCI,
        .device_features  = vdev->host_features,
        .ram              = ram,
        .n_ram            = 1,
        .queue_max_sizes  = max_sizes,
        .n_queues         = nq,
        .read_guest       = lv_qemu_read_guest,
        .guest_ctx        = vdev,
        .out              = fp,
        .producer         = "qemu-virtio-pci",
        .flags            = LV_REC_F_FLUSH_EACH,
        .pci_msix         = msix_present(&proxy->pci_dev),
        .pci_msix_vectors = proxy->nvectors,
    };
    /* Store `lv_rec_open(&cfg)` and an initialized `QemuMutex` on `vdev`
     * (or in a small VirtIODevice* -> state lookup table). */
}
```

> **Tip (`ram` ranges):** On x86 `q35`/`pc` with `-m 512M` or `-m 1G`, guest RAM
> starts at `0x0`. On `arm64 -machine virt`, RAM starts at `0x40000000`. If
> your `-m` size exceeds the PCI hole (e.g. `> 2 GiB` on `q35`), include both
> low and high RAM ranges in `cfg.ram` so the oracle does not flag valid high
> GPAs as out-of-RAM.

### Step 3: Hook register accesses

Add `lv_rec_reg_access` / `lv_rec_reg_access_ex` calls (holding your `QemuMutex`)
in QEMU's transport handlers:

#### Modern PCI (`hw/virtio/virtio-pci.c`)

| QEMU function | Hook to add |
|---|---|
| `virtio_pci_common_read()` | Right before `return val;`: `lv_rec_reg_access(rec, 0, addr, size, val);` |
| `virtio_pci_common_write()` | Before `switch (addr)`: `lv_rec_reg_access(rec, 1, addr, size, val);` |
| `virtio_pci_common_write()` (`case VIRTIO_PCI_COMMON_Q_RESET`) | After `virtio_queue_reset(vdev, vdev->queue_sel);`: `lv_rec_queue_reset_done(rec, vdev->queue_sel);` |
| `virtio_pci_isr_read()` | Right before `return val;`: `lv_rec_reg_access_ex(rec, LV_REC_SPACE_ISR, 0, addr, size, val);` |
| `virtio_pci_device_read()` | Right before `return val;`: `lv_rec_reg_access_ex(rec, LV_REC_SPACE_DEVICE, 0, addr, size, val);` |
| `virtio_pci_device_write()` | Before `switch (size)`: `lv_rec_reg_access_ex(rec, LV_REC_SPACE_DEVICE, 1, addr, size, val);` |
| `virtio_pci_notify_write()` *(optional)* | `lv_rec_reg_access_ex(rec, LV_REC_SPACE_NOTIFY, 1, addr, size, val);` |

#### Modern MMIO (`hw/virtio/virtio-mmio.c`)

For `virtio-mmio` (e.g. `qemu-system-aarch64 -machine virt`), open the recorder
with `.transport = LV_REC_MMIO` and `.mmio_device_id = vdev->device_id`, then
hook just two functions:

- `virtio_mmio_read()`: call `lv_rec_reg_access(rec, 0, offset, size, val)` on
  the returned value (for `offset < VIRTIO_MMIO_CONFIG` and config reads).
- `virtio_mmio_write()`: call `lv_rec_reg_access(rec, 1, offset, size, value)`
  before dispatching the write.

### Step 4: Hook queue service and interrupts (`hw/virtio/virtio.c`)

1. **Bracket queue servicing** in both `virtio_queue_notify_vq()` and
   `virtio_queue_notify()` around `vq->handle_output(vdev, vq)`:

   ```c
   unsigned q = (unsigned)(vq - vdev->vq);

   qemu_mutex_lock(&vdev->lv_lock);
   vdev->lv_irq_sent = false;
   if (vdev->lv_rec) {
       lv_rec_queue_begin(vdev->lv_rec, q);
   }
   qemu_mutex_unlock(&vdev->lv_lock);

   vq->handle_output(vdev, vq);

   qemu_mutex_lock(&vdev->lv_lock);
   if (vdev->lv_rec) {
       lv_rec_queue_end(vdev->lv_rec, q, vdev->lv_irq_sent, vdev->broken);
   }
   qemu_mutex_unlock(&vdev->lv_lock);
   ```

2. **Track used-buffer notifications** in `virtio_notify()` (right after
   `virtio_should_notify(vdev, vq)` returns true, next to `virtio_irq(vq)`):

   ```c
   qemu_mutex_lock(&vdev->lv_lock);
   vdev->lv_irq_sent = true;
   qemu_mutex_unlock(&vdev->lv_lock);
   ```

   - **Asynchronous completions** (e.g. `virtio-blk` / `virtio-net` completing
     I/O in a BH or worker callback outside `handle_output`): bracket the
     completion path with `lv_rec_queue_begin(rec, q)` /
     `lv_rec_queue_end(rec, q, irq_sent, vdev->broken)` as well. The recorder
     tracks in-flight chains across steps automatically (see
     [`recorder/README.md`](recorder/README.md#integration-patterns) #6).
   - **Peek without pop**: if a device inspects the queue without popping any
     buffers, call `lv_rec_queue_abort(rec, q)` instead of `lv_rec_queue_end`.
   - **Config change interrupts**: optionally call `lv_rec_config_change()` in
     `virtio_notify_config()`.

### Step 5: Build and run QEMU

Build QEMU as usual (`ninja -C build`), then launch a guest with **modern
VIRTIO 1.x** enabled and **in-process queue execution**:

```bash
# Example 1: Modern PCI split ring (virtio-rng-pci)
LV_TRACE_OUT=/tmp/qemu-rng-split.jsonl \
/path/to/qemu/build/qemu-system-x86_64 \
    -machine q35 -m 1G -nographic \
    -kernel /path/to/bzImage -initrd /path/to/initramfs.cpio.gz \
    -append "console=ttyS0" \
    -device virtio-rng-pci,disable-legacy=on,ioeventfd=off

# Example 2: Modern PCI packed ring (VIRTIO_F_RING_PACKED)
LV_TRACE_OUT=/tmp/qemu-rng-packed.jsonl \
/path/to/qemu/build/qemu-system-x86_64 \
    -machine q35 -m 1G -nographic \
    -kernel /path/to/bzImage -initrd /path/to/initramfs.cpio.gz \
    -append "console=ttyS0" \
    -device virtio-rng-pci,disable-legacy=on,packed=on,ioeventfd=off

# Example 3: Modern MMIO on aarch64
LV_TRACE_OUT=/tmp/qemu-rng-mmio.jsonl \
/path/to/qemu/build/qemu-system-aarch64 \
    -machine virt -cpu cortex-a57 -m 1G -nographic \
    -global virtio-mmio.force-legacy=false \
    -kernel /path/to/Image -initrd /path/to/initramfs.cpio.gz \
    -append "console=ttyAMA0" \
    -device virtio-rng-device
```

Inside the guest, trigger device activity and shut down cleanly (so
`lv_rec_close()` flushes the trace):

```bash
# Inside the guest:
dd if=/dev/hwrng of=/dev/null bs=64 count=8
poweroff
```

**Important QEMU flags to keep in mind:**

| Flag | Why it matters |
|---|---|
| `disable-legacy=on` (PCI) / `force-legacy=false` (MMIO) | Required. `lv-audit` checks modern VIRTIO 1.x (`VIRTIO_F_VERSION_1`) only; legacy/transitional I/O-port PCI is out of scope. |
| `packed=on` | Optional. Switches the device from split (§2.7) to packed (§2.8) virtqueues; `lv_trace_recorder.h` detects the negotiated feature automatically. |
| `ioeventfd=off` | Optional. Forces kicks through `virtio_pci_notify_write()` so `LV_REC_SPACE_NOTIFY` records are also captured. With `ioeventfd=on`, `virtio_queue_notify_vq()` still runs and audits both transport and queue layers. |
| `vhost=off` (for `virtio-net-pci`, etc.) | Required for queue auditing on devices that otherwise offload data paths to the host kernel or an external backend process. |

### Step 6: Audit the QEMU trace & generate reports

Run these commands from the `lean-virtio` repository root:

```bash
# 1. Validate trace syntax and schema (Lean-free, fast)
python3 -B conformance/auditor/audit/lv_audit.py validate /tmp/qemu-rng-split.jsonl

# 2. Audit against the Lean oracle with verbatim OASIS citations
python3 -B conformance/auditor/audit/lv_audit.py audit --explain \
    --viewer-base https://google.github.io/lean-virtio/ \
    /tmp/qemu-rng-split.jsonl

# 3. Export SARIF 2.1.0 (for GitHub Code Scanning / IDE diagnostics)
python3 -B conformance/auditor/audit/lv_audit.py audit --format sarif \
    --viewer-base https://google.github.io/lean-virtio/ \
    --out /tmp/qemu-rng-split.sarif \
    /tmp/qemu-rng-split.jsonl

# 4. Generate a Markdown + HTML compliance scorecard (with CI gate exit code)
python3 -B conformance/auditor/explain/scorecard.py \
    /tmp/qemu-rng-split.jsonl /tmp/qemu-rng-packed.jsonl \
    --viewer-base https://google.github.io/lean-virtio/ \
    --out-dir /tmp/qemu-scorecard \
    --fail-on-violation
```

Open `/tmp/qemu-scorecard/scorecard.html` in a browser to inspect coverage and
any violated requirements.

### Troubleshooting QEMU Traces

| Symptom | Likely cause & fix |
|---|---|
| `lv_rec_open` returns `NULL` with `n_queues=... exceeds LV_REC_MAX_QUEUES=8` | Rebuild with `-DLV_REC_MAX_QUEUES=64` (up to 256). |
| `recorder.incomplete_trace` (`warning`) | Either a recorder pool overflowed (look for `lv-rec:` notes in the JSONL and raise `LV_REC_MAX_CHAINS` / `LV_REC_DEFAULT_SCRATCH`), or ISR reads were recorded without `irq` / `lv_rec_used_irq` evidence, or a packed queue step missed `lv_rec_queue_begin` before descriptor consumption. |
| `confinement_unobserved: true` | Buffers were not diffed (e.g. `LV_REC_F_NO_DIFF` without `lv_rec_note_write`, or `read_guest` failed on buffer GPAs). Check `cfg.ram` and `vdev->dma_as`. |
| Trace has only transport records, 0 queue steps | Queue data path was offloaded (`vhost=on`), or `virtio_queue_notify_vq()` / `virtio_queue_notify()` was not hooked. |
| Spurious dirty-range / write violations under heavy load | Guest reused a completed buffer before `lv_rec_queue_end()` ran. Call `lv_rec_queue_end()` before returning/notifying or use `lv_rec_note_write()` + `LV_REC_F_NO_DIFF` for exact write reporting. |

---

## 3. Other Integration Paths

### Other C / Rust VMMs & Custom Devices

- **C99 toy device (reference integration):**
  [`recorder/examples/toy_device.c`](recorder/examples/toy_device.c) is a
  self-contained synthetic device (PCI/MMIO, split/packed, `--bug`, `--lazy`,
  `--ring-reset`, `--suspend`) with every recorder call marked `/* lv-rec */`:

  ```bash
  cc -std=c99 -Wall -Werror -I conformance/auditor/recorder \
      conformance/auditor/recorder/examples/toy_device.c -o /tmp/toy_device
  /tmp/toy_device -o /tmp/toy.jsonl && \
      python3 -B conformance/auditor/audit/lv_audit.py audit /tmp/toy.jsonl          # exit 0
  /tmp/toy_device --bug -o /tmp/bug.jsonl && \
      python3 -B conformance/auditor/audit/lv_audit.py audit --explain /tmp/bug.jsonl # exit 1
  ```

- **Rust VMMs / devices:**
  [`recorder/examples/rust_ffi_skeleton.rs`](recorder/examples/rust_ffi_skeleton.rs)
  provides zero-dependency `#[repr(C)]` FFI bindings, layout/offset guards, a
  `Send + Sync` `Mutex` wrapper, custom write sink, and a Cargo `build.rs`
  snippet.
- **Full recorder API & patterns:** See [`recorder/README.md`](recorder/README.md)
  (queue-only mode, `lv_rec_init` allocation-free mode, `lv_rec_note_write`,
  `lv_rec_queue_abort`, `VIRTIO_F_RING_RESET`, `VIRTIO_F_SUSPEND`).

### Zero-Code Text Log Bridge (`convert_log.py`)

If your device already emits structured text logs for register accesses (and
optionally queue activity), you can map them to `lv-trace-v1` with a JSON or
TOML regex rule file without modifying the device. Because most text logs omit
descriptor chains and written byte spans, this path is best suited for
**transport-layer** auditing (plus `used_irq`):

```bash
python3 -B conformance/auditor/recorder/convert_log.py --stats -o /tmp/example.jsonl \
    conformance/auditor/recorder/examples/example_rules.json \
    conformance/auditor/recorder/examples/example_device.log
python3 -B conformance/auditor/audit/lv_audit.py audit --explain /tmp/example.jsonl
```

---

## 4. CLI Reference

### Oracle Discovery

All oracle-backed tools locate `lean_virtio_oracle` in this order:
1. `--oracle PATH`
2. `LEAN_VIRTIO_ORACLE` environment variable
3. `<repo>/.lake/build/bin/lean_virtio_oracle`

(`lean_virtio_oracle --version` reports the OASIS spec version `1.4.0`, not the
repository release tag; record `git rev-parse HEAD` alongside audit artifacts.)

### `lv_audit.py`

- **Exit codes:** `0` conformant, `1` violations or incomplete-trace warnings,
  `2` malformed input or oracle error.
- **Key options:**
  - `--explain`: attach verbatim OASIS sentences and ambiguity notes to every finding.
  - `--format {text,json,sarif}` & `--out PATH`: choose output format and destination.
  - `--viewer-base URL` (or `LV_VIEWER_BASE`): turn citations into clickable
    [Side-by-Side Specification Viewer](https://google.github.io/lean-virtio/)
    links and populate SARIF `helpUri`.
  - `--note-should-not`: emit `note` findings when a device notifies while OASIS
    says it SHOULD NOT (off by default; never changes the exit code).
  - `--strict-amb21`: elevate feature bits 41/42 (`AMB-21`) from `note` to
    `error` (device offer) / `warning` (driver acceptance).

Before writing custom hooks, check [`audit/TRACE_FORMAT.md`](audit/TRACE_FORMAT.md)
§7 to see exactly which records each check requires. Missing evidence is always
reported as `recorder.incomplete_trace`, never as a false device violation.

### `lv_explain.py` & `scorecard.py`

```bash
# Look up any queue clause ID, requirement ID, or transport error tag (Lean-free)
python3 -B conformance/auditor/explain/lv_explain.py clause 0
python3 -B conformance/auditor/explain/lv_explain.py clause NOTIFY_BEFORE_DRIVER_OK
python3 -B conformance/auditor/explain/lv_explain.py catalog --format md | head -40

# Build a per-requirement scorecard from traces or lv-audit JSON reports
python3 -B conformance/auditor/explain/scorecard.py \
    conformance/auditor/audit/examples/*.jsonl \
    --viewer-base https://google.github.io/lean-virtio/ \
    --out-dir /tmp/lv-scorecard
```

See [`explain/README.md`](explain/README.md) and
[`explain/examples/demo/README.md`](explain/examples/demo/README.md) for
scorecard options (`--fail-on-violation`, `--subject driver`, `--no-text`).

---

## 5. Layout & Running Tests

| Path | Contents |
|---|---|
| `LeanVirtio/Oracle/PROTOCOL.md` | Versioned stdin/stdout oracle line protocol (v1) and stability policy |
| [`recorder/`](recorder/) | `lv_trace_recorder.h`, `convert_log.py`, Rust FFI skeleton, and synthetic toy device |
| [`audit/`](audit/) | `lv-trace-v1` format (`TRACE_FORMAT.md`, JSON schema), `lv_audit.py`, and example traces |
| [`explain/`](explain/) | All-layer clause/requirement catalog, `lv_explain.py`, and `scorecard.py` (`SCORECARD_FORMAT.md`) |

Run the auditor's own test suite from the repository root:

```bash
python3 -B run_tests.py -s conformance/auditor
python3 -B run_tests.py -s conformance/auditor --oracle /path/to/lean_virtio_oracle --require-oracle -v
```

Suites skip oracle-dependent cases when the default binary is absent (unless
`--require-oracle` is passed) and skip C cases when no `cc` is available.

---

## 6. Scope and Limitations

- **Offline trace analysis only.** The auditor evaluates recorded traces without
  injecting stimulus or mutating device behavior.
- **Observability limits.** Diff-based dirty-range detection cannot see
  same-value writes or writes outside snapshotted descriptor buffers; use
  `lv_rec_note_write()` (optionally with `LV_REC_F_NO_DIFF`) for exact write
  reporting. See [`recorder/README.md`](recorder/README.md#limitations-of-diff-based-dirty-ranges).
- **Specification-bound verdicts.** Verdicts match the machine-checked Lean 4
  specification. Where OASIS is ambiguous, findings cite the formalized
  ambiguity lane (`AMB-*`) rather than guessing.
- **Auditor-side heuristics.** A small set of lifecycle/evidence checks live in
  `lv_audit.py` rather than the oracle and are documented in
  [`audit/TRACE_FORMAT.md`](audit/TRACE_FORMAT.md) §6–§7 (continuing after
  invalid feature offers/acceptances, queue-service gating around `DRIVER_OK` /
  `SUSPENDED` / `DEVICE_NEEDS_RESET` / `FAILED`, and evidence-gap detection).
- **Not covered.** Legacy and transitional PCI, device-specific configuration
  spaces beyond 64 bytes in `TRANSPORT_*_TRACE`, and queues offloaded to
  out-of-process or kernel backends that the host process cannot hook.
- **Bundled examples are synthetic.** The example traces and toy devices in this
  directory are synthetic and do not represent test results for any real VMM.
