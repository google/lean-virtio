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

# `lv-rec`: Record `lv-trace-v1` Traces from a Device Implementation

This directory holds the device-side recorder for the
**LeanVirtio Conformance Suite** (**Offline Trace Auditor**). A VIRTIO device
implementation records what it already does as an
`lv-trace-v1` JSONL trace (format: `conformance/auditor/audit/TRACE_FORMAT.md`), and
`conformance/auditor/audit/lv_audit.py` replays the trace offline against the
executable OASIS VIRTIO 1.4 oracle.

You can produce a trace in three ways:

| Path | What you change in the device | Files |
|---|---|---|
| **C header** | About 10 lines: one callback and five calls | [`lv_trace_recorder.h`](lv_trace_recorder.h) |
| **Zero-code** | Nothing, if the device already logs register and queue activity as text. You write a regex rule file instead. | [`convert_log.py`](convert_log.py) |
| **By hand** | Emit the JSON records yourself | `conformance/auditor/audit/TRACE_FORMAT.md` |

The header uses only C99, the converter only the Python 3.11+ standard
library, and the device never links against Lean.

## Quickstart (60 seconds)

Run these from the repository root. The audit steps need the oracle binary
(`lake build lean_virtio_oracle`; see `--oracle` / `LEAN_VIRTIO_ORACLE`).

```bash
cc -std=c99 -Wall -Werror -I conformance/auditor/recorder \
   conformance/auditor/recorder/examples/toy_device.c -o /tmp/toy_device

/tmp/toy_device -o /tmp/toy.jsonl              # conformant split queue over PCI
python3 conformance/auditor/audit/lv_audit.py audit /tmp/toy.jsonl
# lv-audit: CONFORMANT - 36 record(s), 35 transport step(s), 5 queue step(s); ...

/tmp/toy_device --bug -o /tmp/toy_bug.jsonl    # the toy over-reports used.len
python3 conformance/auditor/audit/lv_audit.py audit /tmp/toy_bug.jsonl --explain
# ...: error: [split.used.len_and_write_bounds §2.7.8.2] (device) queue 0: used element
#      id=0 reports len=32, larger than the device-writable capacity 16 of that buffer
```

The toy has more options. `--packed` uses `VIRTIO_F_RING_PACKED`, and
`--mmio` uses virtio-mmio instead of PCI. `--bug=readonly-write` makes the toy
write into a driver-readable buffer, which the auditor reports as
`dirty_outside_writable`. The bug modes change only the synthetic toy device.

## The Minimal Diff

Here is everything a PCI device implementation adds. The
[`toy_device.c`](examples/toy_device.c) example marks the same lines with
`/* lv-rec */`, so `grep -n lv-rec` shows them.

```diff
+#define LV_TRACE_RECORDER_IMPLEMENTATION      /* in exactly one .c file */
+#include "lv_trace_recorder.h"
+static lv_rec *rec;

 /* The device's existing guest-memory read helper becomes the recorder callback:
  * int guest_read(void *ctx, uint64_t gpa, void *buf, size_t len); returns 0 on success. */

 static uint64_t common_cfg_read(dev_t *d, uint32_t off, unsigned width) {
     uint64_t v = ...existing code...;
+    lv_rec_reg_access(rec, 0, off, width, v);
     return v;
 }
 static void common_cfg_write(dev_t *d, uint32_t off, unsigned width, uint64_t v) {
+    lv_rec_reg_access(rec, 1, off, width, v);
     ...existing code...
 }
 static void notify_write(dev_t *d, uint32_t off, unsigned width, uint64_t v) {
+    lv_rec_reg_access_ex(rec, LV_REC_SPACE_NOTIFY, 1, off, width, v);   /* optional */
     ...existing code...
 }
+static uint64_t isr_read(dev_t *d, uint32_t off, unsigned width) {
+    uint64_t v = ...existing code...;
+    lv_rec_reg_access_ex(rec, LV_REC_SPACE_ISR, 0, off, width, v);
+    return v;
+}
+static uint64_t device_cfg_read(dev_t *d, uint32_t off, unsigned width) {
+    uint64_t v = ...existing code...;
+    lv_rec_reg_access_ex(rec, LV_REC_SPACE_DEVICE, 0, off, width, v);
+    return v;
+}
 static void service_queue(dev_t *d, unsigned q) {
+    lv_rec_queue_begin(rec, q);
     ...existing code: pop chains, read/write buffers, push used elements, maybe interrupt...
+    lv_rec_queue_end(rec, q, irq_sent, needs_reset);
 }

 int device_create(...) {
+    lv_rec_config rc = {.transport = LV_REC_PCI, .device_features = offered_features,
+                        .read_guest = guest_read, .guest_ctx = d, .out = trace_file,
+                        .ram = ram_ranges, .n_ram = n_ram_ranges,
+                        .queue_max_sizes = max_sizes, .n_queues = n_queues};
+    rec = lv_rec_open(&rc);
 }
 void device_destroy(...) {
+    lv_rec_close(rec);
 }
```

For virtio-mmio, set `.transport = LV_REC_MMIO` (and optionally
`.mmio_device_id`). Call `lv_rec_reg_access` in the MMIO register handler; the
`QueueNotify` write is then an ordinary register write, so the separate notify
hook is not needed.

The device does **not** describe descriptors, used elements or written
ranges. The recorder works them out:

- **Queue configuration.** It follows `queue_select`, `queue_size`,
  `queue_desc` / `queue_driver` / `queue_device` (or the MMIO equivalents),
  `driver_feature` and `device_status` through `lv_rec_reg_access`. A device
  reset (status write `0`) restarts all of its cursors. With
  `VIRTIO_F_RING_RESET` negotiated, a driver write of `1` to `queue_reset`
  (PCI common configuration offset `0x3A`) or `QueueReset` (MMIO `0x0C0`)
  restarts the cursors of the selected queue only and returns its
  configuration to the reset defaults.
- **Begin.** `lv_rec_queue_begin` reads the driver area through
  `read_guest`:
  - split: `avail->idx` and the new ring slots;
  - packed: the descriptors whose AVAIL/USED bits mark them available.

  It walks every newly available chain, including indirect tables, and
  snapshots each buffer, both device-readable and device-writable.
- **End.** On split rings, `lv_rec_queue_end` picks up any chains made available
  in the meantime; on packed rings, `lv_rec_queue_begin` must precede descriptor
  consumption because used writes overwrite descriptor slots in place. End then
  re-reads `avail->flags` / `used_event` (or the packed driver event suppression
  structure), diffs every snapshotted buffer that is still tracked, and reads
  the used elements written since the last end. It emits one `split` / `packed`
  record, and retires the completed chains.

### Queue-only traces

If you cannot hook the register handler, declare the negotiated features and
the queue layout before the first `lv_rec_queue_begin`. The trace then holds
only queue records, and the auditor takes the configuration from the header:

```c
lv_rec_set_driver_features(rec, negotiated_features);
lv_rec_set_queue(rec, 0, queue_size, desc_gpa, driver_area_gpa, device_area_gpa);
```

[`tests/recorder_selftest.c`](tests/recorder_selftest.c) uses this mode.

### API

| Call | Where |
|---|---|
| `lv_rec_open(&cfg)` / `lv_rec_close(rec)` | Device creation and destruction. The header record is written lazily (on the first event, or at close), so `lv_rec_set_*` calls made before the first event land in it. `lv_rec_open` returns `NULL` (with a one-line `lv-rec:` message on stderr) when the configuration exceeds a compile-time capacity; see [Limits](#limits). |
| `lv_rec_init(&storage, &cfg)` | Allocation-free alternative to `lv_rec_open`. Define `LV_REC_NO_MALLOC` and pass `cfg.scratch`. Returns `LV_REC_OK` (0) or a negative `LV_REC_E_*` code; `lv_rec_strerror(code)` describes it. |
| `lv_rec_reg_access(rec, is_write, off, width, value)` | PCI common-config handler or MMIO register handler. For reads, pass the value returned. |
| `lv_rec_reg_access_ex(rec, space, ...)` | Other PCI spaces: `LV_REC_SPACE_DEVICE` (device-specific config), `LV_REC_SPACE_ISR`, `LV_REC_SPACE_NOTIFY`. |
| `lv_rec_queue_begin(rec, q)` / `lv_rec_queue_end(rec, q, irq, needs_reset)` | Around each queue service step (notify handler, poll loop, completion thread). |
| `lv_rec_queue_abort(rec, q)` | Instead of `lv_rec_queue_end` when the device popped nothing in that step. Emits no record and leaves the chains `begin` saw pending (see [Integration Patterns](#integration-patterns)). |
| `lv_rec_note_write(rec, gpa, len)` / `lv_rec_note_write_q(rec, q, gpa, len)` | Optional exact write reporting (see the limitations below). `lv_rec_note_write` attaches the write to the most recently begun queue whose step is still open. Ending or aborting that step falls back to another open queue. With no open step, the write is dropped and one `lv-rec:` note is emitted, so use `lv_rec_note_write_q` when the queue is known. |
| `lv_rec_used_irq(rec, q)` | A used-buffer notification sent outside `lv_rec_queue_end`. **Required for transport-only recording** (register accesses without queue begin/end): it is then the only evidence that the device interrupted, and without it the auditor reports ISR bits that have no cause. |
| `lv_rec_config_change`, `lv_rec_needs_reset` | Optional device-originated transport events (`dev` records). |
| `lv_rec_queue_reset_done(rec, q)` | `VIRTIO_F_RING_RESET`: the device finished resetting queue `q`. Record the driver's `queue_reset` / `QueueReset` write first, and call this before the driver can read the register back as `0`. |
| `lv_rec_suspend_done(rec, ok)` / `lv_rec_resume_done(rec, ok)` | `VIRTIO_F_SUSPEND`: the device finished a suspend or resume request. Pass `ok = 0` when it failed and set `DEVICE_NEEDS_RESET` instead. |
| `lv_rec_note(rec, text)` | Free-form `note` record. The auditor reports it as a note. The recorder's own degradation notes start with `lv-rec: `, and the auditor reports those as incomplete-trace warnings. |

Configuration fields are listed in `lv_rec_config` in the header. Useful
flags:

- `LV_REC_F_NO_DIFF`: skip diffing and rely only on `lv_rec_note_write`.
- `LV_REC_F_NO_READABLE_DIFF`: do not snapshot device-readable buffers.
- `LV_REC_F_FLUSH_EACH`: flush the `FILE*` after every record.

Capacities are compile-time macros, such as `LV_REC_MAX_QUEUES` (8),
`LV_REC_MAX_CHAINS` (512), `LV_REC_MAX_SEGS` (2048) and
`LV_REC_DEFAULT_SCRATCH` (1 MiB of snapshot bytes). When a run-time pool runs
out, the recorder writes an `lv-rec:` `note` record into the trace rather than
failing silently, and the auditor turns it into a warning.

Hot-path calls never allocate. The recorder object and the snapshot scratch
buffer are allocated once in `lv_rec_open`, or supplied by the caller. The
recorder is **not thread-safe**: serialize the calls on one `lv_rec`, for
example under the device's own queue lock.

### Limitations of Diff-Based Dirty Ranges

Diffing snapshots is what makes the integration this small. It has blind
spots, so read these before you trust a clean run:

1. **Same-value writes are invisible.** If the device writes the byte that
   a buffer already held, no dirty range is produced.
2. **Writes outside the snapshotted regions are invisible.** Only the
   buffers of chains the recorder saw become available are diffed. Stray
   writes to unrelated guest memory or to ring metadata are **not** detected.
3. A dirty range spans the first to the last changed byte of one descriptor
   buffer. It may cover unchanged bytes in between, but it never crosses into
   another descriptor.
4. The guest runs concurrently with the recorder. Call `lv_rec_queue_end`
   before the guest can reuse completed buffers. Otherwise a fast guest's
   refill of a completed buffer can look like a device write.
5. On split rings, buffers of chains that become available between `begin` and
   `end` are snapshotted at `end`, so a write into them during that same step is
   missed. On packed rings, `lv_rec_queue_begin` **must** precede descriptor
   consumption: because packed used descriptors overwrite available descriptor
   slots in place, descriptors made available and marked used without a prior
   `begin` cannot be scanned as available. When that happens, the recorder emits
   an `lv-rec:` degradation note and resynchronizes its avail cursor to its used
   cursor so subsequent steps recover.
6. Split rings: if more than `queue_size` used elements are written between
   two `lv_rec_queue_end` calls, only the last `queue_size` are visible. The
   recorder emits a note when this happens.
7. Packed rings: `VIRTIO_F_IN_ORDER` batching (one used descriptor for several
   buffers) is not reconstructed.
8. The recorder must observe the device from reset onwards.

For exact reporting, call `lv_rec_note_write(rec, gpa, len)` for each buffer
write. Diffing still runs and the two sets of ranges are merged. Set
`LV_REC_F_NO_DIFF` to use notes only.
`tests/recorder_selftest.c` shows the difference: a same-value write is
missing in diff mode and present in notes mode.

### Integration Patterns

These patterns came up when wiring the recorder into real device models.

1. **Peek without pop: call `lv_rec_queue_abort`.** `lv_rec_queue_begin`
   records every newly available chain as part of the step, and
   `lv_rec_queue_end` commits that step. A device can look at the queue and
   decide not to pop anything, for example because it has no data yet or the
   chain has no writable capacity. If it then calls `end`, the trace claims
   the device consumed those chains in that step. Call
   `lv_rec_queue_abort(rec, q)` instead of `end`:
   - the aborted step emits no record;
   - the recorder's avail cursor goes back to its value before `begin`;
   - the unpopped chains are reported by the next `begin`/`end` that actually
     services them.

   ```c
   lv_rec_queue_begin(rec, q);
   if (!device_can_serve(d, q)) {       /* peeked, popped nothing */
       lv_rec_queue_abort(rec, q);
       return;
   }
   ...pop and complete...
   lv_rec_queue_end(rec, q, irq_sent, needs_reset);
   ```

   `abort` is meant for steps that pop nothing. A step that pops some chains
   but leaves others unpopped still ends with `end`. Write notes
   (`lv_rec_note_write`) made during an aborted step are dropped.
   `examples/toy_device.c --lazy` shows the pattern.
2. **Threads: one mutex, or bracket the worker.** An `lv_rec` is
   single-threaded. When register accesses and notifications arrive on vCPU
   threads while a device worker thread services the queue, do one of the
   following:
   - hold one mutex around every `lv_rec_*` call;
   - call `begin` before handing the notification to the worker, and call
     `end` only after the worker has quiesced.
3. **Interrupt before the ISR read.** The step's interrupt is recorded by
   `lv_rec_queue_end`. If the driver can read ISR before the device thread
   calls `end`, call `end` first and record the ISR read after it. The trace
   then shows the interrupt before the read that observes it.
4. **Header features come first.** The header record, including
   `device_features`, is written before the first event and never rewritten.
   Pass the offered features to `lv_rec_open` up front. If the offer is only
   known after probing the device, probe without recording, then open the
   recorder and record from reset.
5. **Same-value writes.** Diffing cannot observe a write of the value a byte
   already held. For exact write spans, call `lv_rec_note_write`, or have the
   driver pre-fill writable buffers with a non-zero pattern that the device
   never writes.
6. **Asynchronous completion.** A device may keep buffers in flight across
   steps, for example when a backend thread pool or an I/O completion queue
   finishes requests later and out of order. The recorder supports this
   directly:
   - call `begin`/`end` on the notification (the step that pops chains);
   - call `begin`/`end` again on the completion path (the step that writes
     data and used elements), even if that step pops nothing new.

   The recorder tracks every chain until its used element appears, and diffs
   its buffers at each `end` while it is in flight. `tests/recorder_selftest.c`
   keeps each buffer in flight across a step boundary.
7. **Queue reset and suspend.** With `VIRTIO_F_RING_RESET`, record the
   driver's `queue_reset` / `QueueReset` write, then call
   `lv_rec_queue_reset_done(rec, q)` when the device has finished. Close any
   open step on that queue first (`end` or `abort`). With `VIRTIO_F_SUSPEND`,
   call `lv_rec_suspend_done` / `lv_rec_resume_done` when the device completes
   the request that the driver made through `device_status`.
   `examples/toy_device.c --ring-reset` and `--suspend` show both.

## Integrating with a Real Device Implementation

The toy device is synchronous, single-threaded, and has one queue. Real
implementations differ in several ways that affect what can be recorded.

### What the Recorder Can and Cannot See

- **`QueueNotify` bypassing the register handler (e.g. `ioeventfd`).** When
  guest kicks go straight to a worker thread through a hypervisor eventfd
  instead of trapping into the device's PCI/MMIO register handler, omitting the
  `QueueNotify` / `LV_REC_SPACE_NOTIFY` `reg` record is fine: placing
  `lv_rec_queue_begin` / `lv_rec_queue_end` in the worker's queue-service loop
  still audits both the transport and queue layers cleanly.
- **Offloaded or out-of-process queues.** When the data path of a queue runs
  outside the process that hosts the register handler, the host process never
  services that queue, so there is no place to call `begin`/`end`. Examples
  are a separate backend process, a kernel data path, or hardware offload
  that reads the rings directly. Options:
  - record a transport-only trace from the register handler (see below);
  - instrument the backend itself, if you control it, with its own `lv_rec`
    and `lv_rec_set_queue` (a queue-only trace);
  - fall back to the in-process data path for conformance runs.
- **`VIRTIO_F_ACCESS_PLATFORM`.** With this feature negotiated, the addresses
  in descriptors and ring registers can be I/O virtual addresses (IOVAs)
  rather than guest physical addresses. `read_guest` then receives IOVAs.
  Make the callback translate through the same IOMMU mapping that the device
  uses, and describe in `cfg.ram` the address space that the device sees.
  If translation fails, return non-zero. A failed ring or descriptor read
  produces an `lv-rec:` note, and a buffer that cannot be read is not diffed,
  so the recorder never records wrong bytes.
- **Modern devices only.** The recorder and the auditor model VIRTIO 1.x
  devices (`VIRTIO_F_VERSION_1`): the modern PCI common configuration and
  virtio-mmio version 2. Legacy and transitional PCI interfaces (the I/O-port
  register layout used before `VERSION_1`) are out of scope. Record only
  sessions in which the driver negotiated `VIRTIO_F_VERSION_1`.
- **Transport-only recording.** If you hook only the register handler, call
  `lv_rec_used_irq(rec, q)` every time the device sends a used-buffer
  notification. This call is required, not optional, in that mode.

### Limits

`LV_REC_MAX_QUEUES` (default 8) and `LV_REC_MAX_RAM` (default 8 RAM ranges)
are checked when the recorder is created; nothing is clamped silently.

- `lv_rec_open` returns `NULL` and prints, for example, `lv-rec: lv_rec_open:
  n_queues=10 exceeds LV_REC_MAX_QUEUES=8; rebuild with
  -DLV_REC_MAX_QUEUES=10`.
- `lv_rec_init` returns `LV_REC_E_QUEUES` or `LV_REC_E_RAM`.

Rebuild with larger `-DLV_REC_MAX_QUEUES=` / `-DLV_REC_MAX_RAM=` values (at
most 256 queues). The per-step pools (`LV_REC_MAX_STEP_*`, `LV_REC_MAX_NOTES`,
`LV_REC_MAX_CHAINS`, `LV_REC_MAX_SEGS`) degrade gracefully at run time with an
`lv-rec:` note.

### Rust (and Other Non-C) Device Implementations

The header is plain C99 with no global state, so it can be compiled into a
static library and called through FFI. See
[`examples/rust_ffi_skeleton.rs`](examples/rust_ffi_skeleton.rs) for a complete
zero-dependency `#[repr(C)]` FFI binding (`LvRecConfig` / `LvRecRange` with
compile-time `size_of` and `offset_of!` guards), `Send + Sync` + `Mutex`
wrapper, explicit `close()` flush helper, custom `write` sink, and Cargo
`build.rs` snippet:

- **Build.** Compile one C file containing
  `#define LV_TRACE_RECORDER_IMPLEMENTATION` and
  `#include "lv_trace_recorder.h"` from a build script, using your
  language's C build helper or a plain `cc -c`. Declare the functions you
  call (`lv_rec_open`, `lv_rec_reg_access`, `lv_rec_queue_begin`, ...) as
  `extern "C"`. Treat `lv_rec` as an opaque pointer obtained from
  `lv_rec_open` (`lv_rec_init` needs `sizeof(lv_rec)`, which depends on the
  capacity macros), and declare `lv_rec_config` as a `#[repr(C)]` struct with
  the same fields, in the same order, as the header.
- **Sink.** A C `FILE*` is awkward to obtain from Rust. Leave `cfg.out` as
  `NULL` and set `cfg.write` to an `extern "C"` callback that writes
  `(data, len)` to your own writer (passed through `cfg.write_ctx`). Return
  0 on success.
- **`read_guest`.** Implement it as an `extern "C"` function over your guest
  memory abstraction, with the device's context in `cfg.guest_ctx`. Return
  non-zero for unmapped ranges, and never panic across the FFI boundary.
- **Threads and lock order.** An `lv_rec` is not thread-safe. Keep the pointer
  inside a `Mutex` (or the device's existing lock) and call every `lv_rec_*`
  function with it held. A wrapper type around the raw pointer can `unsafe impl
  Send` and `unsafe impl Sync` when all access is serialized by that `Mutex`
  and the writer context is heap-pinned (e.g. `Box::into_raw`). Do not hold
  your guest-RAM lock while calling `lv_rec_queue_begin` or `lv_rec_queue_end`
  if `read_guest` acquires the same lock.
- **Lifetime.** Call `lv_rec_close` exactly once (for example in `Drop`)
  after the last device callback. The callbacks' context pointers must stay
  valid until then.

## Zero-Code Path: `convert_log.py`

If the device already logs register accesses and queue activity, map the log
lines to `lv-trace-v1` records with a rule file. You do not need to change
the device. Note that existing device logs rarely capture full descriptor
chains, ring cursors, and written byte spans, so in practice this path is best
suited to **transport-layer** audits (register accesses plus `used_irq`);
prefer `lv_trace_recorder.h` when you also want queue-layer auditing:

```bash
python3 conformance/auditor/recorder/convert_log.py \
    conformance/auditor/recorder/examples/example_rules.json \
    conformance/auditor/recorder/examples/example_device.log -o /tmp/from_log.jsonl --stats
python3 conformance/auditor/audit/lv_audit.py audit /tmp/from_log.jsonl
```

A rule file is JSON or TOML, and the converter needs Python 3.11+. Each rule
is a Python regex with named groups plus one action:

| Action | Effect |
|---|---|
| `"emit": {...}` | Write one record now, for example a `reg` record per register log line. |
| `"header": {...}` | Build the header from a log line, merged over the optional static `"header"` object. |
| `"begin": {...}` | Start a pending record (for example a `split` service step) under `"key"` (for example `"{q}"`). |
| `"append": {"<list field>": item}` | Append to a list field of the pending record (`descs`, `avail_ring`, `used`, `dirty`, ...). The field name may itself be a template. |
| `"set": {...}` | Merge fields into the pending record. |
| `"end": true` | Write the pending record. |

Template rules:

- A template string that is exactly `"{name}"` becomes the value of group
  `name`. Decimal text becomes an integer and `true`/`false` become booleans;
  any other text stays a string, and `0x` hex strings are valid
  `lv-trace-v1` integers.
- `"values"` maps raw log text to JSON values, for example
  `{"irq": {"yes": true, "no": false}}`. Each group maps to an object.
- Fields whose group did not participate in the match are omitted.
- The first matching rule wins, and lines that match no rule are ignored.
- Logs are read as UTF-8, and undecodable bytes become U+FFFD.

The converter treats these as problems. Each one prints a warning and makes
`--strict` exit 1:

- a matched line whose rule cannot be applied, for example a template that
  names an unknown group, or `append`/`set`/`end` without a pending record.
  The line produces no output and is counted as `dropped` in `--stats`;
- a pending record that had no end rule;
- **no log line matched any rule, or no record besides the header was
  produced.** This is what a log-format change looks like. Without the
  check, it would pass as an empty but `CONFORMANT` trace. Use `--strict` in
  CI.

Exit codes:

- `0`: success;
- `1`: problems, with `--strict`;
- `2`: a bad rule file, an unreadable or non-UTF-8 rule file, a missing
  input, or an I/O error. This includes malformed JSON or TOML, a non-object
  `values` entry, and a non-string `match`.

The example log is a synthetic log of a fictional device. It describes the
same session as `toy_device --mmio`, and the tests check that both paths
produce equivalent traces.

## Files

| File | Purpose |
|---|---|
| `lv_trace_recorder.h` | Single-header C99 recorder (stb style). |
| `convert_log.py` | Rule-based text log to `lv-trace-v1` converter. |
| `examples/toy_device.c` | Minimal synthetic device instrumented with the header (PCI or MMIO, split or packed, optional `--bug`, `--lazy` for `lv_rec_queue_abort`, `--ring-reset` and `--suspend` for the optional device events). |
| `examples/rust_ffi_skeleton.rs` | Zero-dependency Rust FFI binding (`#[repr(C)]` structs with layout/offset guards, `Send + Sync` + `Mutex` wrapper, `close()`, Cargo `build.rs` snippet, and runnable trace demo). |
| `examples/example_rules.json`, `examples/example_device.log` | Generic example rule file and log. |
| `tests/test_recorder.py` | Unit tests: builds the toy, audits clean and buggy runs, and checks `convert_log.py`. |
| `tests/recorder_selftest.c` | Stress program: tiny pools (compaction), caller storage, queue-only mode, notes vs. diff, 16-bit index wraparound, `--abort` peek-and-abort steps. |
| `tests/recorder_scenarios.c` | Regression scenarios: write notes after `abort`/`end` of another queue, notes outside a step, UTF-8 escaping, capacity limits, packed buffer id `0xFFFF`, `queue_reset` gating, device event records. |

## Tests

```bash
python3 -B -m unittest discover -s conformance/auditor/recorder/tests -v
```

C tests skip when there is no `cc`. Oracle-dependent assertions skip when the
oracle binary is missing.
