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

# LeanVirtio Conformance Suite: OASIS VIRTIO 1.4 Queue Vectors

This directory provides a standalone, Lean-free conformance vector suite and
verification harness derived from the pure Lean 4 specification of OASIS VIRTIO
1.4 CS01 Split Virtqueues (§2.7), Packed Virtqueues (§2.8), Consumer Memory
Confinement Contracts (§2.7.5.1, §2.7.8.2, §2.8.8, §2.8.15), and Framing
Independence (§2.6.4, §2.7.4.1).

External Virtqueue and shared-memory descriptor-cursor implementations can
validate **queue-layer** conformance in continuous integration in **under 2
seconds** using only a standard C99 compiler, with **no Lean, Rust, external
packages, or network access required**:

- **Public interface for external implementations**: plug into the standalone
  C99 runner (`c/conformance_runner.h` and `c/conformance_runner.c`) through a
  small callback table, either directly from C / C++ or through FFI from other
  languages (Rust, Go, ...). See
  [Integrating an External VirtIO Implementation](#integrating-an-external-virtio-implementation)
  and the starter examples in [`examples/`](examples/).
- **Internal vector/oracle verification (`tests/run_conformance.py`)**: Python
  3.11+ standard-library script used internally to validate the vector files
  against its built-in reference executor and cross-check every step against
  `lean_virtio_oracle`; it has no hook for an external device.

> **Scope (`device_kind: "queue_only"`)**: All vectors in this suite exercise
> the **transport-independent Virtqueue and shared-memory cursor layer**
> (OASIS §2.6–§2.8) over opaque byte payloads (`device_kind = 0xFE`,
> `"queue_only"`). In the default **full** mode, expected completions,
> write-confinement intervals, and `response_stream_fnv1a64` digests assume the
> deterministic queue-layer canonical test consumer specified in
> [`SCHEMA.md` §2.3](SCHEMA.md). Real devices, whose response bytes and
> `used.len` values are device-defined, use the
> [**structural-only** mode](#checking-modes-full-vs-structural-only) instead.
> Per-device VIRTIO §5 request protocols (such as block, network, or console
> headers) are intentionally out of scope: the request bytes are opaque, and a
> device under test only has to consume its descriptor chains and complete them.

> **Coverage note (notification obligations)**: the 68 screened vectors
> (85 `KickQueue` steps) currently exercise active notification flows only:
> 83 steps carry a `MUST` obligation and 2 Split `EVENT_IDX` steps carry `MAY`;
> no step carries `MUST_NOT`, and no step suppresses notifications through a
> Packed `DISABLE` or non-crossing `DESC` driver event. A device that
> interrupts on every step therefore passes the notification checks here.
> Spurious-interrupt (`MUST_NOT`) and suppression scenarios are covered by the
> Offline Trace Auditor in `conformance/audit/` over traces recorded with
> `conformance/recorder/`. The `MUST_NOT` checking logic itself is exercised by
> the built-in negative self-tests of both runners.

---

## Directory Layout

- `README.md`: overview, quickstart, checking modes, and C99 / FFI callback integration guide.
- `SCHEMA.md`: exact binary specification of `VTR1` trace envelopes and JSON `format_version: 2` suite files.
- `vectors/`: the 68 canonical conformance vectors in four suites:
  - `split_conformance.json`: Split Virtqueue (§2.7) descriptor chaining, ring wraparound, `VIRTIO_RING_F_INDIRECT_DESC`, `VIRTIO_F_IN_ORDER`, `VIRTIO_RING_F_EVENT_IDX` (`MUST` / `MAY`), and full device reset scenarios.
  - `packed_conformance.json`: Packed Virtqueue (§2.8) power-of-two and non-power-of-two ring sizes, `AVAIL`/`USED` wrap-counter polarity flips, `ENABLE` and `DESC` event suppression crossings, indirect descriptors, and `IN_ORDER` batching.
  - `consumer_conformance.json`: device consumer contracts covering exact `used.len` byte accounting (`consumer_split_offset`), read-only buffer preservation, and multi-page scatter-gather write confinement.
  - `framing_twins.json`: metamorphic `FramingEquiv` twin groups (3 Split groups and 1 Packed group, each with variants `T0`, `T1`, `T3`, `T4`, and `T5`) checking that logical request/response byte streams are invariant across descriptor boundary re-segmentations, page straddling, indirect wrapping, and mixed framings within each ring encoding.
- `c/conformance_runner.h` and `c/conformance_runner.c`: public, self-contained C99 (`-std=c99 -Wall -Wextra -Werror -pedantic -Wshadow -Wconversion`, ASan/UBSan clean) `VTR1` decoder, non-zero canary confinement auditor, guest-visible used-ring check, allowed-outcome verifier, negative self-test suite, and pluggable C callback API (`vq_conf_sut_ops`). The header documents every callback and field.
- `examples/minimal_c_sut.c`: a from-scratch Split-only device adapter (about 220 lines) that passes structural-only mode; a template for a real device.
- `examples/rust_ffi_skeleton.rs`: a zero-dependency Rust `extern "C"` binding of the header, with a copy-paste `build.rs`.
- `tests/run_conformance.py`: internal Python 3.11+ stdlib vector/oracle verification script (built-in reference executor only) with optional step-by-step cross-verification against `lean_virtio_oracle`.
- `tests/test_queue_conformance.py` and `tests/test_queue_examples.py`: stdlib `unittest` suites for the C99 runner, the internal Python verifier, both checking modes, and the starter examples.

---

## Quickstart (Lean-Free CI)

All commands below run from the repository root. Both runners also work from
any other working directory when given explicit paths.

### 1. Standalone C99 Runner (`< 0.2s`)

```bash
mkdir -p .lake/conformance
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic \
  conformance/queue/c/conformance_runner.c -o .lake/conformance/conf_runner
.lake/conformance/conf_runner conformance/queue/vectors                    # full mode
.lake/conformance/conf_runner --structural-only conformance/queue/vectors  # structural-only mode
```

`VECTORS_PATH` may be a directory of `*.json` suites or a single suite file.
When it is omitted, the runner uses the `vectors/` directory next to the source
file it was compiled from (derived from `__FILE__`). That default resolves from
any working directory only when the source was compiled with an absolute path;
a binary compiled with the relative path above resolves it relative to the
repository root, so pass `VECTORS_PATH` explicitly when running elsewhere.

### 2. Internal Python 3 Vector Verifier (`< 0.5s`)

```bash
python3 -B conformance/queue/tests/run_conformance.py conformance/queue/vectors
python3 -B conformance/queue/tests/run_conformance.py --structural-only conformance/queue/vectors
```

`vectors_path` defaults to `conformance/queue/vectors`, resolved relative to the
script itself, so `python3 -B /path/to/tests/run_conformance.py` works from any
working directory.

### 3. Optional Cross-Check Against `lean_virtio_oracle`

When the Lean 4 executable oracle is built locally (`lake build lean_virtio_oracle`),
`tests/run_conformance.py` can replay every step of every vector against both
`oasis_strict` and `amb01_permissive` oracle sessions (verifying both `irq=0`
and `irq=1` branches whenever `notify_obligation == "MAY"`):

```bash
python3 -B conformance/queue/tests/run_conformance.py --verify-with-lean-oracle
python3 -B conformance/queue/tests/run_conformance.py --oracle path/to/lean_virtio_oracle
```

The oracle binary is located in this order:

1. the optional value of `--verify-with-lean-oracle ORACLE_BIN`;
2. `--oracle PATH` (which also turns the cross-check on);
3. the `LEAN_VIRTIO_ORACLE` environment variable;
4. the default `<repo_root>/.lake/build/bin/lean_virtio_oracle`.

The cross-check validates the observations of the built-in reference executor,
so it is independent of the checking mode.

On success both runners print one summary line in the same format, for example:

```text
[PASS] oasis-c99-reference (full mode): checked 4 suites, 68 vectors, 85 steps (2 MAY dual-IRQ steps, 4 twin groups, 8 negative self-tests) in 0.1010s.
```

### 4. Tests

```bash
python3 -B -m unittest discover -s conformance/queue/tests -v
```

The tests compile the C runner with `cc -std=c99` into a temporary directory
(they skip cleanly when no `cc` is installed), run all vectors in both modes on
both runners, check the negative self-tests, check that the payload-mutated
synthetic reference passes structural-only mode and fails full mode, check that
a device with random response bytes fails **every** vector in full mode
(including all multi-pop and multi-step vectors) while passing structural-only
mode, check that a device which reports completions without writing the used
ring fails every vector in both modes, check that legal out-of-order
completion passes without `VIRTIO_F_IN_ORDER` and fails with it, feed hostile
descriptors and ring layouts to the reference device, exercise the feature
filter, continue-on-error, and failure diagnostics, build with `-Wshadow
-Wconversion` and ASan + UBSan, build and run both examples, and run the
Lean-oracle cross-check when the oracle binary exists.

---

## Optional Features, Continue-on-Error, and Failure Diagnostics

Both runners accept the same three options:

| Option (C CLI / Python CLI) | C API | Effect |
| :--- | :--- | :--- |
| `--supported-features=HEX` | `vq_conf_run_opts.supported_features` | Feature bits the implementation supports. A vector that needs any other bit is **skipped** (`[SKIP] vector <id> requires unsupported feature(s) 0x...`, counted in `vq_conf_summary.vectors_skipped`), never failed. `0` (the default) disables the filter. `VIRTIO_F_VERSION_1` is mandatory and always implied. |
| `--no-indirect` | `supported_features = VQ_CONF_F_ALL_KNOWN & ~VQ_CONF_F_INDIRECT_DESC` | Skip the 11 vectors that publish indirect descriptor tables (`VIRTIO_RING_F_INDIRECT_DESC`, bit 28). Combined with `--supported-features`, removes bit 28 from that mask. |
| `--continue-on-error` | `check_flags \|= VQ_CONF_RUN_CONTINUE_ON_ERROR` | Run every vector of every suite instead of stopping at the first failure, print one diagnostic per failing vector, and count failures in `vq_conf_summary.vectors_failed`. The exit status is still `1` (`-1` from the API) when any vector failed. |

The features a vector needs are the union of its `features_u64`, every
`NegotiateFeatures` value in its trace, `VIRTIO_F_RING_PACKED` for a packed
trace, and `VIRTIO_RING_F_INDIRECT_DESC` whenever the trace publishes an
indirect chain. Feature bits used by the vectors: `INDIRECT_DESC` (bit 28),
`EVENT_IDX` (29), `VERSION_1` (32), `RING_PACKED` (34), and `IN_ORDER` (35).
A run in which the filter skips every vector fails, so a mistyped mask cannot
produce an empty pass.

```bash
# An implementation without indirect descriptors: 57 vectors checked, 11 skipped.
.lake/conformance/conf_runner --no-indirect conformance/queue/vectors
python3 -B conformance/queue/tests/run_conformance.py --supported-features 0xd20000000
# Report every failing vector instead of the first one.
.lake/conformance/conf_runner --structural-only --continue-on-error conformance/queue/vectors
```

Every rejected check prints one actionable stderr line naming the vector, the
`KickQueue` step index (or the trace record being lowered), the policy, the
check, and the expected and observed values, followed by the vector's OASIS
`note` (its spec sections and scenario), for example:

```text
[FAIL] vector vq_split_14_no_event_idx_default_must_irq step 0 [oasis_strict]: notification: IRQ obligation MUST violated (observed irq_fired=false, allowed_irq=[true])
    spec: OASIS §2.7.7.2: Split notification without EVENT_IDX (avail.flags=0) requires MUST interrupt on completion
[FAIL] vector vq_split_05_rw_two_desc_sg step 0: write confinement: canary corrupted outside writable buffers at gpa=0x8f00 (expected=0x2a got=0xd5)
[FAIL] vector vq_split_01_wo_q8 step 0: used ring: completion[0] (id=0) was reported but not published: used->idx=0 (was 0)
[FAIL] vector vq_split_10_batch_three_chains_one_kick: response payload: response FNV-1a mismatch expected=0x... got=0x... (3 completions over 1 steps)
[FAIL] vector vq_consumer_09_split_indirect_confinement record 1 (before step 0): init_queue callback: failed (rc=-38) for split queue_size=16 features=0x130000000
```

Other diagnostics cover `used_len=... > writable_cap=...`, `canonical_used_len
expected=... got=...`, completion count and id mismatches, used ring and
used descriptor mismatches, `needs_reset`, projection mismatches
(`total_kicks`, `expected_pops`, final used index, packed wrap counter),
framing twin digest mismatches, callback failures with their return codes,
ring layouts that do not fit in guest RAM, and malformed trace records or JSON.

When every failure of a full-mode run is a synthetic canonical-payload check
(canonical `used.len`, response digest, dirty-byte accounting, twin digest),
both runners add a `[HINT]` line suggesting structural-only mode. Both runners
end a failing run with one summary line in the same format:

```text
[FAIL] oasis-c99-reference-payload-mutant (full mode) on 'conformance/queue/vectors': 68 vector(s) failed, 0 passed, 0 skipped; 0 steps of passing vectors checked, 8 negative self-tests passed.
```

**Check precedence.** Each failing vector reports only its first failing
check. Both runners check each step in the same order, root causes first:

1. `needs_reset`;
2. completion count (`completions count mismatch: expected=1 got=0`), then used
   ids (in FIFO order only when `VIRTIO_F_IN_ORDER` is negotiated), then
   `used.len <= max_writable_len`;
3. write confinement;
4. C runner: the guest-visible used ring agrees with the reported completions;
5. the notification obligation (`MUST` / `MUST_NOT` / `MAY`);
6. full mode only: canonical `used.len` and dirty-bytes accounting.

A device that rejects or drops a chain also skips its interrupt. Because the
completion count is checked before the interrupt, the reported line names the
dropped chain rather than the missing interrupt.

**Summary counters on failing runs.** Counters mean the same thing whether a
run passes or fails, and whether or not it uses continue-on-error:

- `vectors_checked`, `steps_checked`, `may_dual_irq_checks`, and
  `twin_groups_checked` count only vectors that passed. Steps of a failing
  vector are not counted, even if some of them passed before the failure.
- `negative_selftests_passed` counts the runner's own detector self-tests,
  which do not depend on the device under test. It is always 8 in full mode and
  7 in structural-only mode.
- `suites_checked` counts suites whose vectors were all run.

The Python runner's summary line uses the same rules.

---

## Checking Modes: Full vs. Structural-Only

| Check | Full (default) | `--structural-only` |
| :--- | :---: | :---: |
| `VTR1` decoding, canonical re-encoding, SHA-256, JSON `format_version: 2` schema, `GuestOp`-only records, `device_kind == queue_only` | ✅ | ✅ |
| **Write confinement**: every changed guest byte outside the device-owned ring area (Split: used ring; Packed: descriptor ring and device event area) lies inside the step's writable descriptor buffers (`write_confinement`); read-only buffers, indirect tables, driver-owned ring areas, and all other guest RAM keep their non-zero canary or driver-written bytes | ✅ | ✅ |
| Completion count per step and **used id validity** (`expected_completions[].id`). With `VIRTIO_F_IN_ORDER` the ids must come in FIFO order; without it OASIS lets a device use buffers in any order, so the ids are matched as a multiset (and `used.len` bounds and canonical lengths are checked per matched id) | ✅ | ✅ |
| **Guest-visible used ring** (C runner): after each kick the runner decodes Split `used->idx` / `used->ring[]` or the Packed used descriptors (`AVAIL`/`USED` polarity, `VIRTQ_DESC_F_WRITE` per §2.8.3–§2.8.4, Buffer ID, `len`, descriptor-count skips, and absence of spurious extra used descriptors) from guest RAM and requires them to match the reported completions, `final_used_idx` and the packed wrap counter. With `IN_ORDER` one used entry may cover a batch (§2.7.9 / §2.8.8) | ✅ | ✅ |
| **`used.len <= max_writable_len`** (writable capacity of the chain) | ✅ | ✅ |
| **Notification obligations**: `irq_fired ∈ allowed_irq` (`MUST` → `[true]`, `MUST_NOT` → `[false]`, `MAY` → `[false, true]`) under both `oasis_strict` and `amb01_permissive` | ✅ | ✅ |
| `needs_reset`, `total_kicks`, `expected_pops`, final used index, packed wrap counter (Python also: `readable_bytes_len`, `writable_capacity`, used ids in `projections`) | ✅ | ✅ |
| Negative self-tests: canary overwrite, inflated `used.len`, category spoofing, non-`queue_only` device kind, missed `MUST`, spurious `MUST_NOT`, dual `MAY` | ✅ | ✅ |
| `used.len == canonical_used_len` per completion | ✅ | ⏭️ skipped |
| Dirty guest bytes per step `<= Σ used.len` (canonical-consumer accounting; OASIS §2.7.8.2 lets a device write more than `len` bytes) | ✅ | ⏭️ skipped |
| `projections.queue_api.response_stream_fnv1a64` (FNV-1a over response bytes `resp[i] = src ^ 0x5C ^ (i*17)`, `vq_conf_canonical_response_byte`), checked for **every** vector, one stream over all completions of all steps (single-pop, multi-pop, and multi-step alike) | ✅ | ⏭️ skipped |
| `used.len` values inside `projections` `canonical_used_elems` / `used_elements` (ids are still compared) | ✅ | ⏭️ skipped |
| `framing_twins` `expected_stream_fnv1a64` and twin-group digest equality | ✅ | ⏭️ skipped |
| Payload-mutation negative self-test (synthetic reference with flipped response bytes must be rejected) | ✅ | ⏭️ skipped |

Structural-only mode therefore skips **only** checks that depend on the
synthetic canonical consumer of [`SCHEMA.md` §2.3](SCHEMA.md). It is the mode
to use for real devices (for example block, console, or entropy devices) whose
response bytes and `used.len` are defined by the device type. Not checked in
either mode: the §2.7.8.2 lower bound "the device MUST write at least `len`
bytes", because a device may legitimately write bytes equal to the canary.

> [!IMPORTANT]
> Both modes expect every published chain to be completed inside the same
> `kick_and_quiesce` call. This fits request/response queues (block, entropy,
> transmit queues, ...). A queue that legitimately holds buffers until some
> later event, such as a receive queue waiting for input, cannot run these
> vectors as they stand; adapt it so the kick delivers its pending input, or
> audit it with the Offline Trace Auditor in `conformance/audit/` instead.

The negative demo `--reference-mutation=payload` (C) / `--reference-mutation
payload` (Python) runs the built-in synthetic reference with every response
byte flipped. It passes structural-only mode and fails full mode, which shows
exactly what the payload checks add.

---

## Integrating an External VirtIO Implementation

The C99 runner is also a library: compile `c/conformance_runner.c` with
`-DVQ_CONF_LIBRARY_ONLY` and pass it a `vq_conf_sut_ops` callback table
(`c/conformance_runner.h`, which documents every callback and field). Two
starter examples show the whole integration:

- [`examples/minimal_c_sut.c`](examples/minimal_c_sut.c): a Split-only device
  written from scratch (descriptor walk with bounds checks, used ring,
  `EVENT_IDX`, interrupt decision) that passes structural-only mode on every
  vector it supports and skips the rest.
- [`examples/rust_ffi_skeleton.rs`](examples/rust_ffi_skeleton.rs): `#[repr(C)]`
  mirrors of the header with compile-time size checks, `extern "C"`
  declarations, and a copy-paste `build.rs` (plain `cc` + `ar`, no external
  crates). Its callbacks forward to the built-in reference; replace them with
  your device.

```bash
cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic -DVQ_CONF_LIBRARY_ONLY \
  -I conformance/queue/c conformance/queue/examples/minimal_c_sut.c \
  conformance/queue/c/conformance_runner.c -o .lake/conformance/minimal_c_sut
.lake/conformance/minimal_c_sut conformance/queue/vectors
```

The core of an integration:

```c
#include "conformance_runner.h"

static const vq_conf_sut_ops MY_SUT_OPS = {
    .name             = "my-virtio-queue",
    .create           = my_create,
    .init_queue       = my_init_queue,
    .reset_device     = my_reset_device,
    .write_guest_ram  = my_write_guest_ram,
    .read_guest_ram   = my_read_guest_ram,
    .kick_and_quiesce = my_kick_and_quiesce,
    .destroy          = my_destroy,
};

int main(int argc, char **argv) {
    vq_conf_summary summary;
    vq_conf_run_opts opts = VQ_CONF_RUN_OPTS_INIT;  /* sets struct_size */
    if (argc != 2 || vq_conf_abi_version() != VQ_CONF_ABI_VERSION) return 2;
    /* Real devices: structural-only mode. Pass NULL options (full mode) only for
     * an implementation of the synthetic canonical consumer. */
    opts.check_flags = VQ_CONF_CHECK_STRUCTURAL_ONLY | VQ_CONF_RUN_CONTINUE_ON_ERROR;
    /* Optional: skip vectors needing features this implementation lacks. */
    opts.supported_features = VQ_CONF_F_ALL_KNOWN & ~VQ_CONF_F_INDIRECT_DESC;
    return vq_conf_run_directory(&MY_SUT_OPS, NULL, argv[1], &opts, &summary) == 0 ? 0 : 1;
}
```

### Callback contract

| Callback | What the device does |
| :--- | :--- |
| `create(user_ctx, ram_size, &handle)` | Allocate one device instance with `ram_size` bytes of guest RAM at GPA 0 (called once per vector; the runner fills the RAM right away). |
| `init_queue(handle, cfg)` | Configure and enable one queue with the negotiated `cfg->features`. Return non-zero for a configuration the device does not support. The runner guarantees every ring area fits in guest RAM. |
| `reset_device(handle)` | Full device reset (OASIS §2.4): forget queues and in-flight buffers. |
| `write_guest_ram` / `read_guest_ram` | Copy driver-side bytes into / out of guest RAM. A device that maps guest RAM elsewhere translates `host_addr = ram_base + gpa`. |
| `kick_and_quiesce(handle, consumer_split_offset, &result)` | The driver notified the queue: process **every** available buffer before returning, write the used ring (Split `used->ring[]` + `used->idx`, or Packed used descriptors), update event-suppression fields, decide the interrupt, and fill `result` (zeroed by the runner). Ignore `consumer_split_offset` (an informational vector field). |
| `destroy(handle)` | Free the instance. |

`vq_conf_kick_result` fields: `irq_fired` (a used-buffer notification was
sent), `needs_reset` (the device entered `DEVICE_NEEDS_RESET`),
`num_completions` and `completions[]` (`{id, len}`: Split head index or Packed
Buffer ID, and bytes written, in the order the device published them),
`final_used_idx` (Split: the `used->idx` it wrote; Packed: the slot of its next
used descriptor) and `packed_wrap_counter` (Packed only). The runner reads all
guest RAM back after each kick and checks these values **against the used ring
in guest memory**, so a device must report exactly what it published. Every
callback returns `0` on success; any other value fails the vector and is
printed in the diagnostic (`init_queue callback: failed (rc=-38) ...`).

### Entry points and C ABI

`VQ_CONF_ABI_VERSION` is `1` for the first release (`v0.1.0`). There is one
options struct and one summary struct:

- `vq_conf_run_directory(ops, user_ctx, dir_path, opts, summary_out)` runs every
  `*.json` suite in `dir_path` (or one suite file) plus the negative self-tests,
  overwrites `*summary_out` (also on failure), and returns `0` on success or
  `-1` when any vector failed, no vector was checked, `dir_path` cannot be
  read or holds no suite, or `opts` is invalid. Each of those cases prints a
  `[FAIL]` line on stderr.
- `vq_conf_run_suite_file(ops, user_ctx, json_path, opts, summary_inout)` runs
  one suite and **adds** its counters to `*summary_inout`.
- `opts` may be `NULL`: full mode, no feature filter, fail-fast. Otherwise
  initialize it with `VQ_CONF_RUN_OPTS_INIT`; a `struct_size` other than
  `sizeof(vq_conf_run_opts)` or unknown `check_flags` bits are rejected.
- `vq_conf_summary` holds `suites_checked`, `vectors_checked`,
  `vectors_skipped`, `vectors_failed`, `steps_checked`, `may_dual_irq_checks`,
  `twin_groups_checked`, `negative_selftests_passed`, `check_flags` and
  `elapsed_seconds`, with the counter semantics described under "Summary
  counters on failing runs" above.
- FFI bindings that mirror the structs should check
  `vq_conf_abi_version() == VQ_CONF_ABI_VERSION` at start-up (both examples do).

For each `KickQueue` step in a `VTR1` trace, the runner:
1. Initializes guest physical RAM with deterministic non-zero canary bytes so zero-fill or out-of-bounds overwrites are always detected.
2. Applies lowered guest descriptor, driver-ring, indirect-table, and readable-buffer writes via `write_guest_ram`.
3. Invokes `kick_and_quiesce`, reads post-step guest RAM via `read_guest_ram`, and verifies:
   - **Completion Accounting**: `needs_reset` is allowed, and the reported `(id, len)` pairs match the `expected_completions` ids (in FIFO order with `VIRTIO_F_IN_ORDER`, as a multiset without it) with `len <= max_writable_len` (full mode also requires `len == canonical_used_len`).
   - **Write Confinement**: every modified guest byte outside the device-owned ring area lies within a `VIRTQ_DESC_F_WRITE` buffer popped during that step (`write_confinement`), and read-only descriptors remain bit-for-bit intact.
   - **Guest-Visible Used Ring**: the Split used ring or Packed used descriptors decoded from guest RAM match the reported completions, final used index, and packed wrap counter.
   - **Three-Valued Notification Obligation**: `irq_fired` belongs to `allowed_irq` (`[true]` for `MUST`, `[false]` for `MUST_NOT`, and `[false, true]` for RFC 2119 `SHOULD NOT` / `MAY` suppression windows).
   - **Framing Equivalence** (full mode): across every `framing_twins` group (variants `T0`, `T1`, `T3`, `T4`, `T5`), the 64-bit FNV-1a digest of concatenated writable response bytes matches `expected_stream_fnv1a64`.
   - **Response Payload** (full mode): the FNV-1a digest of the response bytes of every completion, read back from guest RAM, matches `response_stream_fnv1a64`.

---

## License

Apache License 2.0.
