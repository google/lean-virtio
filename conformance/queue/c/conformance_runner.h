/*
 * Copyright 2026 Google LLC
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

/*
 * Lean-free C99 callback interface and conformance runner API for OASIS
 * VIRTIO 1.4 Split (§2.7) and Packed (§2.8) Virtqueue conformance suites.
 *
 * Integration in four steps (see `examples/minimal_c_sut.c`):
 *   1. Implement the `vq_conf_sut_ops` callbacks for your queue / device.
 *   2. Compile this runner as a library: `-DVQ_CONF_LIBRARY_ONLY`.
 *   3. Initialize `vq_conf_run_opts` with `VQ_CONF_RUN_OPTS_INIT` and set
 *      `check_flags` / `supported_features`.
 *   4. Call `vq_conf_run_directory()` on `conformance/queue/vectors`.
 *
 * All guest addresses are guest-physical addresses (GPAs) into a flat guest
 * RAM `[0, ram_size)` that starts at GPA 0. A device that maps guest RAM at
 * another base must translate (`host_addr = ram_base + gpa`) inside its
 * callbacks. Every multi-byte field the device reads or writes in guest RAM
 * is little-endian, as in OASIS VIRTIO 1.x.
 */

#ifndef LEAN_VIRTIO_CONFORMANCE_RUNNER_H_
#define LEAN_VIRTIO_CONFORMANCE_RUNNER_H_

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* JSON suite `format_version` understood by this runner (SCHEMA.md). */
#define VQ_CONF_FORMAT_VERSION 2u

/*
 * C ABI version of this header (the layouts of every struct below and the
 * entry-point signatures). FFI bindings that mirror these structs should
 * check `vq_conf_abi_version() == VQ_CONF_ABI_VERSION` at start-up.
 */
#define VQ_CONF_ABI_VERSION 1

/* `vq_conf_queue_cfg.device_kind` of every public vector (opaque payloads). */
#define VQ_CONF_DEV_QUEUE_ONLY UINT8_C(0xFE)

/* Capacity of `vq_conf_kick_result.completions`. */
#define VQ_CONF_MAX_COMPLETIONS_PER_STEP 256u

/* Negotiated VIRTIO 1.4 feature bits (`vq_conf_queue_cfg.features`). */
#define VQ_CONF_F_INDIRECT_DESC (UINT64_C(1) << 28)
#define VQ_CONF_F_EVENT_IDX     (UINT64_C(1) << 29)
#define VQ_CONF_F_VERSION_1     (UINT64_C(1) << 32)
#define VQ_CONF_F_RING_PACKED   (UINT64_C(1) << 34)
#define VQ_CONF_F_IN_ORDER      (UINT64_C(1) << 35)

/* Every feature bit the public vectors may negotiate. */
#define VQ_CONF_F_ALL_KNOWN (VQ_CONF_F_INDIRECT_DESC | VQ_CONF_F_EVENT_IDX | \
                             VQ_CONF_F_VERSION_1 | VQ_CONF_F_RING_PACKED | \
                             VQ_CONF_F_IN_ORDER)

/*
 * Checking modes (`vq_conf_run_opts.check_flags`).
 *
 * VQ_CONF_CHECK_FULL (default): all structural checks plus the synthetic
 *   canonical payload checks, which assume the deterministic queue-layer test
 *   consumer of SCHEMA.md §2.3 (`vq_conf_canonical_response_byte`). Only an
 *   implementation of that synthetic consumer (such as the built-in
 *   reference) can pass it.
 *
 * VQ_CONF_CHECK_STRUCTURAL_ONLY: skips ONLY the synthetic canonical payload
 *   checks, so real devices (whose response bytes and `used.len` values are
 *   device-defined) can run the vectors. Skipped:
 *     - per-completion `used.len == canonical_used_len`;
 *     - per-step `dirty guest bytes <= sum(used.len)` (OASIS §2.7.8.2 lets a
 *       device write more than `len` bytes);
 *     - `projections.queue_api.response_stream_fnv1a64`;
 *     - `framing_twins` `expected_stream_fnv1a64` and twin-group equality;
 *     - the payload-mutant fault-injection self-test.
 *   Still enforced: VTR1/JSON schema validation, non-zero canary write
 *   confinement to the step's writable descriptor buffers (`write_confinement`)
 *   with read-only buffers and all other guest RAM intact, completion count,
 *   used id validity (and FIFO order when `VIRTIO_F_IN_ORDER` is negotiated),
 *   `used.len <= max_writable_len`, the guest-visible used ring (Split
 *   `used->idx` / `used->ring[]`, Packed used descriptors) agreeing with the
 *   reported completions, three-valued notification obligations (`MUST` /
 *   `MUST_NOT` / `MAY`), `needs_reset`, `total_kicks` / `expected_pops`, final
 *   used index and packed wrap counter.
 *   Structural-only mode still expects every published chain to complete
 *   inside the same `kick_and_quiesce` call (see that callback below). A
 *   device that holds buffers for later (for example a receive queue waiting
 *   for input) cannot run these vectors.
 */
#define VQ_CONF_CHECK_FULL            UINT32_C(0)
#define VQ_CONF_CHECK_STRUCTURAL_ONLY UINT32_C(1)

/*
 * Run-control flag (also carried in `vq_conf_run_opts.check_flags`; it does not
 * change what is checked):
 *
 * VQ_CONF_RUN_CONTINUE_ON_ERROR: run every vector of every suite instead of
 *   stopping at the first failing vector. Each failure is reported on stderr
 *   and counted in `vq_conf_summary.vectors_failed`; the entry points still
 *   return -1 when any vector failed.
 */
#define VQ_CONF_RUN_CONTINUE_ON_ERROR UINT32_C(2)

/*
 * Queue configuration passed to `vq_conf_sut_ops.init_queue`. The runner
 * guarantees that every ring area below lies inside `[0, ram_size)`:
 *   Split  (§2.7): descriptor table `16 * queue_size` bytes at `desc_gpa`;
 *                  available ring `6 + 2 * queue_size` bytes at `driver_gpa`
 *                  (flags, idx, ring[], used_event); used ring
 *                  `6 + 8 * queue_size` bytes at `device_gpa` (flags, idx,
 *                  ring[] of {le32 id, le32 len}, avail_event).
 *   Packed (§2.8): descriptor ring `16 * queue_size` bytes at `desc_gpa`;
 *                  driver event suppression area (4 bytes) at `driver_gpa`;
 *                  device event suppression area (4 bytes) at `device_gpa`.
 */
typedef struct vq_conf_queue_cfg {
    uint16_t queue_index;
    uint16_t queue_size;      /* 1..32768 */
    uint8_t  is_packed;       /* 0 = Split (§2.7), 1 = Packed (§2.8) */
    uint8_t  device_kind;     /* VQ_CONF_DEV_QUEUE_ONLY (opaque request bytes) */
    uint64_t features;        /* negotiated VQ_CONF_F_* bits (VERSION_1 always set) */
    uint64_t desc_gpa;
    uint64_t driver_gpa;      /* Split `avail` ring or Packed driver event area */
    uint64_t device_gpa;      /* Split `used` ring or Packed device event area */
    uint32_t ram_size;        /* same value as passed to `create` */
} vq_conf_queue_cfg;

/*
 * One completed (used) buffer: `id` is the Split head descriptor index or the
 * Packed Buffer ID, and `len` is the number of bytes the device wrote into
 * the buffer's writable descriptors (OASIS `used.len`).
 */
typedef struct vq_conf_used_elem {
    uint32_t id;
    uint32_t len;
} vq_conf_used_elem;

/*
 * Step observation filled by `vq_conf_sut_ops.kick_and_quiesce`. The runner
 * zeroes the whole struct before every call, so a device only sets what
 * applies. The device fills it from its own bookkeeping; the runner then
 * cross-checks it against the guest-visible used ring it reads back with
 * `read_guest_ram`, so the two must agree.
 */
typedef struct vq_conf_kick_result {
    /* 1 if the device sent a used-buffer notification (interrupt) during
     * this call, else 0. */
    uint8_t           irq_fired;
    /* 1 if the device entered DEVICE_NEEDS_RESET (e.g. on a malformed chain),
     * else 0. */
    uint8_t           needs_reset;
    /* Device's used index after this call. Split: the value it wrote to
     * `used->idx`. Packed: the descriptor ring slot (0..queue_size-1) where
     * it will write its next used descriptor. */
    uint16_t          final_used_idx;
    /* Packed only: the device's Used Ring Wrap Counter after this call
     * (starts at 1, flips on every ring wrap). Split: leave 0. */
    uint8_t           packed_wrap_counter;
    /* Number of entries in `completions` (<= VQ_CONF_MAX_COMPLETIONS_PER_STEP). */
    uint32_t          num_completions;
    /* Buffers completed during this call, in the order the device published
     * them to the used ring. With VIRTIO_F_IN_ORDER that must be the order
     * the driver made them available; without it any order is accepted. */
    vq_conf_used_elem completions[VQ_CONF_MAX_COMPLETIONS_PER_STEP];
} vq_conf_kick_result;

/*
 * Callback table for the device / queue implementation under test. Every
 * callback returns 0 on success; any non-zero value aborts the current vector
 * as a failure and is printed in its diagnostic (`... failed (rc=%d)`).
 * Callbacks are invoked from one thread, one vector at a time.
 */
typedef struct vq_conf_sut_ops {
    /* Display name used in diagnostics and summary lines. */
    const char *name;
    /* Creates one device instance with `ram_size` bytes of guest RAM at GPA 0
     * (the runner fills all of it right away) and stores it in
     * `*sut_handle_out`. Called once per vector; `user_ctx` is the pointer
     * given to `vq_conf_run_*`. */
    int  (*create)(void *user_ctx, uint32_t ram_size, void **sut_handle_out);
    /* Configures and enables one queue (after feature negotiation, before
     * DRIVER_OK). May be called again after `reset_device`. Return non-zero
     * for a configuration the device does not support (for example a
     * feature it does not implement). The runner rewrites all guest RAM
     * with `write_guest_ram` right after this call. */
    int  (*init_queue)(void *sut_handle, const vq_conf_queue_cfg *cfg);
    /* Full device reset (OASIS §2.4): forget every queue and all in-flight
     * buffers. Guest RAM is left as is. */
    int  (*reset_device)(void *sut_handle);
    /* Driver-side writes into guest RAM (descriptors, rings, request bytes).
     * `[gpa, gpa + len)` is always inside `[0, ram_size)`. */
    int  (*write_guest_ram)(void *sut_handle, uint64_t gpa, const uint8_t *src, size_t len);
    /* Reads guest RAM back; the runner reads all of it after every kick. */
    int  (*read_guest_ram)(void *sut_handle, uint64_t gpa, uint8_t *dst, size_t len);
    /* The driver notified the queue: process every available buffer to
     * quiescence (complete each one, write the used ring, update event
     * suppression fields, decide on the interrupt) before returning, and
     * describe the outcome in `*result_out` (zeroed by the runner).
     * `consumer_split_offset` is the vector's informational
     * `consumer_split_offset` field (SCHEMA.md §3.1): it does not change the
     * expected behavior, and devices should ignore it. */
    int  (*kick_and_quiesce)(void *sut_handle,
                             uint32_t consumer_split_offset,
                             vq_conf_kick_result *result_out);
    /* Frees the instance created by `create`. */
    void (*destroy)(void *sut_handle);
} vq_conf_sut_ops;

/*
 * Run options. Initialize with `VQ_CONF_RUN_OPTS_INIT` (or zero the struct and
 * set `struct_size`): the entry points reject a `struct_size` other than
 * `sizeof(vq_conf_run_opts)`, so stale bindings and uninitialized structs fail
 * loudly instead of silently changing what is checked. Passing NULL means
 * `VQ_CONF_CHECK_FULL`, no feature filter, fail-fast.
 */
typedef struct vq_conf_run_opts {
    uint32_t struct_size;     /* MUST be `sizeof(vq_conf_run_opts)` */
    /* `VQ_CONF_CHECK_FULL` or `VQ_CONF_CHECK_STRUCTURAL_ONLY`, optionally
     * | `VQ_CONF_RUN_CONTINUE_ON_ERROR`. */
    uint32_t check_flags;
    /*
     * Optional feature capability filter. 0 = no filter (every vector runs).
     * Otherwise a vector is skipped (counted in `vectors_skipped`, logged as
     * `[SKIP]`, never failed) when it needs a feature bit outside this mask:
     * its `features_u64`, every negotiated feature in its trace, and
     * `VQ_CONF_F_INDIRECT_DESC` when it publishes indirect chains.
     * `VQ_CONF_F_VERSION_1` is mandatory and never filtered. Example: an
     * implementation without indirect descriptors passes
     * `VQ_CONF_F_ALL_KNOWN & ~VQ_CONF_F_INDIRECT_DESC`.
     */
    uint64_t supported_features;
} vq_conf_run_opts;

#define VQ_CONF_RUN_OPTS_INIT \
    { (uint32_t)sizeof(vq_conf_run_opts), VQ_CONF_CHECK_FULL, UINT64_C(0) }

/*
 * Aggregate execution metrics filled by `vq_conf_run_*`.
 *
 * Counter semantics are the same on passing and failing runs (fail-fast or
 * `VQ_CONF_RUN_CONTINUE_ON_ERROR`):
 *   - `vectors_checked`, `steps_checked`, `may_dual_irq_checks` and
 *     `twin_groups_checked` count ONLY vectors that passed every check (and
 *     the `KickQueue` steps / `MAY` steps / twin groups of those vectors). A
 *     failing vector contributes nothing, however many of its steps passed
 *     before the failure, so `steps_checked` is 0 when every vector fails.
 *   - `vectors_failed` counts rejected vectors (at most 1 when fail-fast).
 *   - `vectors_skipped` counts vectors skipped by `supported_features`.
 *   - `suites_checked` counts suites whose vectors were all run (a fail-fast
 *     stop leaves the interrupted suite uncounted).
 *   - `negative_selftests_passed` counts the runner's own detector self-tests
 *     (built-in devices, independent of the device under test). The directory
 *     entry point runs them on every run, so the value does not depend on
 *     whether the device passed: 8 in full mode, 7 in structural-only mode.
 *   - `check_flags` records the `VQ_CONF_CHECK_*` | `VQ_CONF_RUN_*` flags the
 *     run used.
 * `vq_conf_run_directory` writes `summary_out` on failure too.
 *
 * Per-step check precedence (the first failing check is the one reported):
 * schema; `needs_reset`; completion count; used ids (FIFO order with
 * IN_ORDER); `used.len <= max_writable_len`; write confinement; guest-visible
 * used ring; notification obligation; then (full mode) canonical `used.len`
 * and dirty-bytes accounting. A device that drops a chain therefore reports
 * `completions count mismatch: expected=1 got=0`, not the downstream missing
 * interrupt.
 */
typedef struct vq_conf_summary {
    uint32_t suites_checked;
    uint32_t vectors_checked;   /* vectors that passed every check */
    uint32_t vectors_skipped;   /* vectors needing features outside the filter */
    uint32_t vectors_failed;    /* rejected vectors */
    uint32_t steps_checked;     /* steps of the vectors counted in `vectors_checked` */
    uint32_t may_dual_irq_checks;
    uint32_t twin_groups_checked;
    uint32_t negative_selftests_passed;
    uint32_t check_flags;       /* flags the run used */
    uint32_t reserved;          /* always 0 (explicit padding) */
    double   elapsed_seconds;
} vq_conf_summary;

/* Deterministic non-zero guest-RAM canary byte at physical address `gpa`. */
uint8_t vq_conf_canary_byte(uint64_t gpa);

/* Canonical queue consumer response byte transform at writable offset `index`. */
uint8_t vq_conf_canonical_response_byte(const uint8_t *req_bytes,
                                        size_t req_len,
                                        size_t index);

/*
 * Built-in OASIS VIRTIO 1.4 Split & Packed C99 reference queue callbacks
 * (the synthetic canonical consumer of SCHEMA.md §2.3). Safe on hostile
 * descriptor tables: malformed chains set `needs_reset`.
 */
const vq_conf_sut_ops *vq_conf_reference_sut_ops(void);

/*
 * Negative demo: the built-in synthetic reference with every response byte
 * flipped (XOR 0xFF). Structurally identical to the reference, so it passes
 * `VQ_CONF_CHECK_STRUCTURAL_ONLY` and fails `VQ_CONF_CHECK_FULL`.
 */
const vq_conf_sut_ops *vq_conf_reference_payload_mutant_sut_ops(void);

/*
 * Executes a single `format_version: 2` JSON suite file against `ops`.
 * `opts` may be NULL (full mode, no filter, fail-fast). Counters are ADDED to
 * `*summary_inout` (which may be NULL), so callers can accumulate several
 * suites into one summary. Returns 0 when every non-skipped vector passed,
 * -1 otherwise (including a wrong `opts->struct_size` or an unreadable file).
 */
int vq_conf_run_suite_file(const vq_conf_sut_ops *ops,
                           void *user_ctx,
                           const char *json_path,
                           const vq_conf_run_opts *opts,
                           vq_conf_summary *summary_inout);

/*
 * Executes every `*.json` suite in `dir_path` (or the single suite file
 * `dir_path`) plus the runner's negative self-tests. `opts` may be NULL.
 * Overwrites `*summary_out` (which may be NULL), on failure too. Returns 0 on
 * success, -1 when any vector failed, no vector was checked, `dir_path` cannot
 * be read or holds no suite, or `opts->struct_size` is wrong; each of those
 * cases prints a `[FAIL]` line on stderr.
 */
int vq_conf_run_directory(const vq_conf_sut_ops *ops,
                          void *user_ctx,
                          const char *dir_path,
                          const vq_conf_run_opts *opts,
                          vq_conf_summary *summary_out);

/* Runs built-in negative mutation self-tests verifying detector soundness. */
int vq_conf_run_negative_selftests(uint32_t *passed_count_out);

/* Returns `VQ_CONF_ABI_VERSION` of the compiled runner. */
int vq_conf_abi_version(void);

#ifdef __cplusplus
}
#endif

#endif /* LEAN_VIRTIO_CONFORMANCE_RUNNER_H_ */
