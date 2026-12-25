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
 * lv_trace_recorder.h -- single-header C99 recorder for `lv-trace-v1` traces.
 *
 * A VIRTIO device implementation adds a handful of calls and gets a JSONL
 * trace that `conformance/auditor/audit/lv_audit.py audit` replays against the
 * executable OASIS VIRTIO 1.4 oracle. See `conformance/auditor/recorder/README.md`
 * and `conformance/auditor/audit/TRACE_FORMAT.md`.
 *
 * Usage (in exactly ONE translation unit):
 *
 *     #define LV_TRACE_RECORDER_IMPLEMENTATION
 *     #include "lv_trace_recorder.h"
 *
 * The device supplies one callback, `read_guest(ctx, gpa, buf, len)`, and calls:
 *
 *     lv_rec_open(&cfg)                         once, at device creation
 *     lv_rec_reg_access(rec, w, off, width, v)  in the common-config / MMIO handler
 *     lv_rec_queue_begin(rec, q)                at notify / service start
 *     lv_rec_queue_end(rec, q, irq, needs_reset) after completing buffers
 *     lv_rec_queue_abort(rec, q)                instead of end, if nothing was popped
 *     lv_rec_close(rec)                         at device destruction
 *
 * `lv_rec_open` returns NULL (and `lv_rec_init` a negative LV_REC_E_* code)
 * when the configuration does not fit the compile-time capacities, e.g.
 * `n_queues > LV_REC_MAX_QUEUES` or `n_ram > LV_REC_MAX_RAM`. Nothing is
 * clamped silently: rebuild with larger -DLV_REC_MAX_* values.
 *
 * The recorder tracks the queue configuration itself from the register
 * accesses (queue_select, queue_size, queue_desc/driver/device, device_status,
 * driver features), reads the rings through `read_guest`, and derives what the
 * device consumed and produced by diffing guest memory. The device does not
 * have to describe descriptors, used elements or written ranges.
 *
 * How `lv_rec_queue_begin` / `lv_rec_queue_end` observe a service step
 * -------------------------------------------------------------------
 * - begin: reads the driver area (split: avail idx and ring; packed: ring
 *   descriptors whose AVAIL/USED bits say "available") from the recorder's
 *   own cursor, walks every newly available chain (direct and indirect),
 *   records the descriptors, and snapshots the bytes of every buffer of
 *   those chains (device-readable AND device-writable).
 * - end: on split rings, re-scans for chains made available meanwhile; on
 *   packed rings, `lv_rec_queue_begin` must precede descriptor consumption
 *   because used writes overwrite descriptor slots in place. Re-reads avail
 *   flags / used_event (or the packed driver event suppression structure),
 *   diffs every snapshotted buffer of every chain still tracked on that queue,
 *   and reads the used elements written since the last end (split: used ring
 *   entries up to used->idx; packed: descriptors whose AVAIL == USED == the
 *   recorder's used wrap counter). Completed chains are retired.
 *
 * LIMITATIONS of diff-based dirty ranges (read before trusting a "clean" run)
 * ----------------------------------------------------------------------------
 * - Same-value writes are invisible: a device that writes the byte a buffer
 *   already held produces no dirty range.
 * - Writes outside the snapshotted regions are invisible: the recorder only
 *   diffs the buffers of chains it saw become available. A device that
 *   scribbles on unrelated guest memory (or on ring metadata) is NOT detected
 *   by diffing. Report such writes exactly with `lv_rec_note_write`.
 * - A dirty range covers the first..last changed byte of one buffer segment
 *   (both ends inside the same descriptor), so it may include unchanged bytes
 *   in between; it never spans two descriptors.
 * - Writes the device makes to a buffer after `lv_rec_queue_end` and before
 *   the next `lv_rec_queue_begin` on that queue are attributed to the next
 *   step (the buffer is still in flight, so this is harmless).
 * - The recorder reads guest memory concurrently with the guest. Call
 *   `lv_rec_queue_end` before the guest can reuse completed buffers (for a
 *   single-threaded device model: before returning to the guest), or the
 *   guest's own refill of a completed buffer can show up as a device write.
 * - Split rings: buffers of chains that became available between `begin` and
 *   `end` are snapshotted at `end`, so writes into them during that same step
 *   are not seen.
 * - Packed rings: `lv_rec_queue_begin` MUST precede descriptor consumption.
 *   Because a packed ring overwrites descriptor slots in place when marking
 *   them used, descriptors made available and marked used between `begin` and
 *   `end` (or when `end` is called without `begin`) cannot be scanned as
 *   available; the recorder emits an `lv-rec:` degradation note and
 *   resynchronizes its avail cursor to its used cursor so later steps recover.
 * - Split: if more than queue_size used elements are written between two
 *   `end` calls, only the last queue_size are visible (a note is emitted).
 * - Packed: VIRTIO_F_IN_ORDER batching (one used descriptor for several
 *   buffers) is not reconstructed.
 * - The recorder must observe the device from reset onwards (cursors start
 *   at 0 / wrap 1 at device reset); attaching mid-stream is not supported.
 *   A VIRTIO_F_RING_RESET queue reset (PCI `queue_reset` write of 1 at
 *   common-config offset 0x3A, or MMIO `QueueReset` at 0x0C0) restarts the
 *   cursors of the selected queue only.
 * - Not thread-safe: serialize all calls on one `lv_rec` (e.g. with the
 *   device's own lock).
 *
 * INTEGRATION PATTERNS
 * --------------------
 * - Peek without pop: `begin` treats EVERY newly available chain as consumed
 *   by the step that `end` commits. A device that looks at the queue and
 *   decides not to pop anything (e.g. it has no data, or the chain has no
 *   writable capacity) calls `lv_rec_queue_abort(rec, q)` instead of `end`.
 *   The aborted step emits no record, and the recorder's avail cursor goes
 *   back to where it was before `begin`, so the unpopped chains are reported
 *   by the next `begin`/`end` that actually services them.
 * - Threads: an `lv_rec` is single-threaded. When a vCPU thread (register
 *   accesses, notifications) and a device worker thread (queue service)
 *   both call the recorder, take one mutex around every `lv_rec_*` call, or
 *   call `begin` before handing the notification to the worker and `end`
 *   only after the worker has quiesced.
 * - Interrupt before ISR read: the interrupt of a step is recorded by
 *   `lv_rec_queue_end`. If the driver can read ISR before the device thread
 *   calls `end`, call `end` first and record the ISR read after it, so the
 *   trace shows the interrupt before the read that observes it.
 * - Header: `cfg.device_features` must be the offered features from the
 *   start, because the header is written before the first event and is
 *   never rewritten. Probe the device's offer before `lv_rec_open` if needed.
 * - Same-value writes: diffing cannot see a write of the byte a buffer
 *   already held. Use `lv_rec_note_write` for exact write spans, or have the
 *   driver pre-fill writable buffers with a pattern the device never writes.
 *
 * For exact reporting call `lv_rec_note_write(rec, gpa, len)` for each buffer
 * write (diffing still runs; ranges are unioned), or set `LV_REC_F_NO_DIFF`
 * and rely on notes only.
 *
 * Memory: `lv_rec_open` performs the only allocations (the recorder object and,
 * unless `cfg.scratch` is supplied, a snapshot scratch buffer). Define
 * `LV_REC_NO_MALLOC` and use `lv_rec_init` with caller storage for a fully
 * allocation-free build. Hot-path calls never allocate.
 */

#ifndef LV_TRACE_RECORDER_H
#define LV_TRACE_RECORDER_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ---- Compile-time capacities (override with -D before including) ---- */
#ifndef LV_REC_MAX_QUEUES
#define LV_REC_MAX_QUEUES 8
#endif
#ifndef LV_REC_MAX_RAM
#define LV_REC_MAX_RAM 8
#endif
#ifndef LV_REC_MAX_CHAINS        /* chains tracked (in flight) across all queues */
#define LV_REC_MAX_CHAINS 512
#endif
#ifndef LV_REC_MAX_SEGS          /* buffer segments tracked across all queues */
#define LV_REC_MAX_SEGS 2048
#endif
#ifndef LV_REC_MAX_STEP_DESCS    /* descriptors reported per queue per step */
#define LV_REC_MAX_STEP_DESCS 512
#endif
#ifndef LV_REC_MAX_STEP_AVAIL    /* split avail-ring slots reported per queue per step */
#define LV_REC_MAX_STEP_AVAIL 256
#endif
#ifndef LV_REC_MAX_NOTES         /* lv_rec_note_write ranges per queue per step */
#define LV_REC_MAX_NOTES 64
#endif
#ifndef LV_REC_MAX_INDIRECT      /* entries walked per indirect table */
#define LV_REC_MAX_INDIRECT 1024
#endif
#ifndef LV_REC_DEFAULT_SCRATCH   /* snapshot bytes allocated by lv_rec_open */
#define LV_REC_DEFAULT_SCRATCH (1u << 20)
#endif
#if LV_REC_MAX_QUEUES < 1 || LV_REC_MAX_QUEUES > 256
#error "LV_REC_MAX_QUEUES must be in 1..256"
#endif
#if LV_REC_MAX_RAM < 1
#error "LV_REC_MAX_RAM must be at least 1"
#endif
#if LV_REC_MAX_CHAINS < 1
#error "LV_REC_MAX_CHAINS must be at least 1"
#endif
#if LV_REC_MAX_SEGS < 1
#error "LV_REC_MAX_SEGS must be at least 1"
#endif
#if LV_REC_MAX_STEP_DESCS < 1
#error "LV_REC_MAX_STEP_DESCS must be at least 1"
#endif
#if LV_REC_MAX_STEP_AVAIL < 1
#error "LV_REC_MAX_STEP_AVAIL must be at least 1"
#endif
#if LV_REC_MAX_NOTES < 1
#error "LV_REC_MAX_NOTES must be at least 1"
#endif
#if LV_REC_MAX_INDIRECT < 1
#error "LV_REC_MAX_INDIRECT must be at least 1"
#endif
#if LV_REC_DEFAULT_SCRATCH < 1
#error "LV_REC_DEFAULT_SCRATCH must be at least 1"
#endif

/* lv_rec_init return codes (lv_rec_open returns NULL for any of them). */
#define LV_REC_OK            0
#define LV_REC_E_ARGS      (-1) /* NULL rec/cfg/read_guest, invalid transport, no sink, or n_ram == 0 / ram == NULL */
#define LV_REC_E_QUEUES    (-2) /* cfg->n_queues > LV_REC_MAX_QUEUES */
#define LV_REC_E_RAM       (-3) /* cfg->n_ram > LV_REC_MAX_RAM */
#define LV_REC_E_NO_MEMORY (-4) /* lv_rec_open only: allocation failed */

/* Returns 0 on success, non-zero if [gpa, gpa+len) is not readable guest RAM. */
typedef int (*lv_rec_read_guest_fn)(void *ctx, uint64_t gpa, void *buf, size_t len);
/* Optional custom sink. Returns 0 on success. */
typedef int (*lv_rec_write_fn)(void *ctx, const char *data, size_t len);

enum { LV_REC_PCI = 0, LV_REC_MMIO = 1 };

enum {
    LV_REC_SPACE_COMMON = 0, /* PCI common configuration (lv_rec_reg_access default on PCI) */
    LV_REC_SPACE_DEVICE = 1, /* PCI device-specific configuration */
    LV_REC_SPACE_ISR    = 2, /* PCI ISR status read */
    LV_REC_SPACE_NOTIFY = 3, /* PCI notification write */
    LV_REC_SPACE_MMIO   = 4  /* MMIO register block (lv_rec_reg_access default on MMIO) */
};

/* Flags for lv_rec_config.flags */
#define LV_REC_F_NO_DIFF          0x1u /* never diff buffers; dirty = lv_rec_note_write only */
#define LV_REC_F_NO_READABLE_DIFF 0x2u /* do not snapshot device-readable buffers */
#define LV_REC_F_FLUSH_EACH       0x4u /* fflush the FILE* sink after every record */

typedef struct lv_rec_range {
    uint64_t base;
    uint64_t len;
} lv_rec_range;

typedef struct lv_rec_config {
    int transport;                 /* LV_REC_PCI or LV_REC_MMIO */
    uint64_t device_features;      /* offered feature bits 0..63 */
    uint64_t device_features_hi;   /* offered feature bits 64..127 */
    const lv_rec_range *ram;       /* guest RAM ranges */
    unsigned n_ram;
    const uint16_t *queue_max_sizes; /* max size per queue index 0..n_queues-1 */
    unsigned n_queues;
    lv_rec_read_guest_fn read_guest;
    void *guest_ctx;
    FILE *out;                     /* sink: a FILE* ... */
    lv_rec_write_fn write;         /* ... or a callback (used when out == NULL) */
    void *write_ctx;
    const char *producer;          /* optional free-form recorder id */
    unsigned flags;                /* LV_REC_F_* */
    /* Optional transport details for the header. */
    int pci_msix;
    unsigned pci_msix_vectors;
    unsigned mmio_device_id;       /* 0 -> omitted (auditor default) */
    /* Optional snapshot scratch storage (NULL -> allocated by lv_rec_open). */
    void *scratch;
    size_t scratch_len;
} lv_rec_config;

/* BEGIN GENERATED WIRE OFFSETS (LeanVirtio/Tools/WireOffsets.lean) */
#define LV__PCI_COMMON_GFSELECT 0x8u
#define LV__PCI_COMMON_GF 0xcu
#define LV__PCI_COMMON_STATUS 0x14u
#define LV__PCI_COMMON_Q_SELECT 0x16u
#define LV__PCI_COMMON_Q_SIZE 0x18u
#define LV__PCI_COMMON_Q_ENABLE 0x1cu
#define LV__PCI_COMMON_Q_DESCLO 0x20u
#define LV__PCI_COMMON_Q_RESET 0x3au
#define LV__MMIO_REG_DRIVER_FEATURES 0x20u
#define LV__MMIO_REG_DRIVER_FEATURES_SEL 0x24u
#define LV__MMIO_REG_QUEUE_SEL 0x30u
#define LV__MMIO_REG_QUEUE_SIZE 0x38u
#define LV__MMIO_REG_QUEUE_READY 0x44u
#define LV__MMIO_REG_STATUS 0x70u
#define LV__MMIO_REG_QUEUE_DESC_LOW 0x80u
#define LV__MMIO_REG_QUEUE_DESC_HIGH 0x84u
#define LV__MMIO_REG_QUEUE_DRIVER_LOW 0x90u
#define LV__MMIO_REG_QUEUE_DRIVER_HIGH 0x94u
#define LV__MMIO_REG_QUEUE_DEVICE_LOW 0xa0u
#define LV__MMIO_REG_QUEUE_DEVICE_HIGH 0xa4u
#define LV__MMIO_REG_QUEUE_RESET 0xc0u
#define LV__PCI_COMMON_GFSELECT_END 0xcu
#define LV__PCI_COMMON_Q_SELECT_END 0x18u
#define LV__PCI_COMMON_Q_ADDR_END 0x38u
#define LV__PCI_Q_SHADOW_BYTES 0x20u
#define LV__PCI_Q_SHADOW_ADDR_BYTES 0x18u
#define LV__PCI_Q_SHADOW_SIZE 0x0u
#define LV__PCI_Q_SHADOW_ENABLE 0x4u
#define LV__PCI_Q_SHADOW_DESCLO 0x8u
#define LV__PCI_Q_SHADOW_DESCHI 0xcu
#define LV__PCI_Q_SHADOW_DRIVERLO 0x10u
#define LV__PCI_Q_SHADOW_DRIVERHI 0x14u
#define LV__PCI_Q_SHADOW_DEVICELO 0x18u
#define LV__PCI_Q_SHADOW_DEVICEHI 0x1cu
#define LV__WIRE_U8_BYTES 0x1u
#define LV__WIRE_LE16_BYTES 0x2u
#define LV__WIRE_LE32_BYTES 0x4u
#define LV__SPLIT_DESC_BYTES 0x10u
#define LV__SPLIT_DESC_ADDR 0x0u
#define LV__SPLIT_DESC_LEN 0x8u
#define LV__SPLIT_DESC_FLAGS 0xcu
#define LV__SPLIT_DESC_NEXT 0xeu
#define LV__SPLIT_RING_HEADER_BYTES 0x4u
#define LV__SPLIT_RING_FLAGS 0x0u
#define LV__SPLIT_RING_IDX 0x2u
#define LV__SPLIT_AVAIL_ENTRY_BYTES 0x2u
#define LV__SPLIT_USED_ELEM_BYTES 0x8u
#define LV__SPLIT_USED_ELEM_ID 0x0u
#define LV__SPLIT_USED_ELEM_LEN 0x4u
#define LV__SPLIT_EVENT_BYTES 0x2u
#define LV__PACKED_DESC_BYTES 0x10u
#define LV__PACKED_DESC_ADDR 0x0u
#define LV__PACKED_DESC_LEN 0x8u
#define LV__PACKED_DESC_ID 0xcu
#define LV__PACKED_DESC_FLAGS 0xeu
#define LV__PACKED_EVENT_BYTES 0x4u
#define LV__PACKED_EVENT_DESC 0x0u
#define LV__PACKED_EVENT_FLAGS 0x2u
/* END GENERATED WIRE OFFSETS */

/* ---- Internal state (exposed so callers can provide storage) ---- */
typedef struct lv__rec_desc {
    uint64_t addr;
    uint32_t len;
    uint16_t idx;   /* split: table index / indirect entry; packed: indirect entry */
    uint16_t slot;  /* packed: ring slot */
    uint16_t flags;
    uint16_t aux;   /* split: next; packed: id */
    uint8_t kind;   /* 0 split, 1 split-indirect, 2 packed, 3 packed-indirect */
} lv__rec_desc;

typedef struct lv__rec_avail {
    uint16_t slot;
    uint16_t head;
} lv__rec_avail;

typedef struct lv__rec_seg {
    uint64_t gpa;
    size_t snap_off;
    uint32_t len;
    uint8_t writable;
    uint8_t snapped;
} lv__rec_seg;

typedef struct lv__rec_chain {
    uint8_t live;
    uint8_t queue;
    uint8_t fresh;    /* first seen since the last end on its queue (lv_rec_queue_abort) */
    uint8_t has_id;   /* 0 while a packed chain is still being walked (id not known yet) */
    uint16_t id;      /* split: head index; packed: buffer id (any value, 0xFFFF included) */
    uint16_t slots;   /* packed: ring slots occupied */
    uint32_t first_seg;
    uint32_t n_segs;
} lv__rec_chain;

typedef struct lv__rec_queue {
    uint16_t max_size;
    uint8_t api_configured;  /* set via lv_rec_set_queue */
    uint8_t enabled;         /* tracked queue_enable (PCI) / QueueReady (MMIO) */
    uint8_t cfg[LV__PCI_Q_SHADOW_BYTES]; /* PCI common-config shadow starting at queue_size */
    uint16_t size;
    uint64_t desc, driver, device;
    /* recorder cursors (reset at device reset) */
    uint16_t seen_avail;     /* split: next avail idx to report */
    uint16_t seen_used;      /* split: used idx observed at last end */
    uint16_t avail_idx;      /* split: last avail idx read */
    uint16_t pk_avail;       /* packed: next slot to scan for availability */
    uint8_t pk_avail_wrap;
    uint16_t pk_used;        /* packed: next slot to scan for used descriptors */
    uint8_t pk_used_wrap;
    uint8_t in_step;
    uint64_t begin_seq;      /* rec->begin_counter at the last lv_rec_queue_begin */
    uint8_t overflow;
    uint8_t read_failed;
    uint8_t snap_overflow;
    uint8_t pk_desync;
    /* avail cursors saved by lv_rec_queue_begin, restored by lv_rec_queue_abort */
    uint16_t sv_seen_avail, sv_avail_idx, sv_pk_avail;
    uint8_t sv_pk_avail_wrap;
    unsigned n_descs, n_avail, n_notes;
    lv__rec_desc descs[LV_REC_MAX_STEP_DESCS];
    lv__rec_avail avail[LV_REC_MAX_STEP_AVAIL];
    lv_rec_range notes[LV_REC_MAX_NOTES];
} lv__rec_queue;

typedef struct lv_rec {
    lv_rec_config cfg;
    char producer[128];
    uint8_t has_producer;
    lv_rec_range ram[LV_REC_MAX_RAM];
    unsigned n_ram;
    unsigned n_queues;
    int header_done;
    int owns_self;
    int owns_scratch;
    int error;
    uint8_t *scratch;
    size_t scratch_len;
    size_t scratch_top;
    uint32_t seg_top;
    uint64_t driver_features;
    int has_driver_features;
    /* transport shadow */
    uint32_t drv_feat_sel;
    uint32_t queue_sel;
    uint8_t status;
    int last_queue;          /* most recently begun queue with an open step, or -1 */
    uint64_t begin_counter;
    int stray_note_reported;
    lv__rec_queue q[LV_REC_MAX_QUEUES];
    lv__rec_chain chains[LV_REC_MAX_CHAINS];
    lv__rec_seg segs[LV_REC_MAX_SEGS];
    uint8_t tmp[4096];
    char fmt[256];
} lv_rec;

/* ---- API ---- */

/* Allocate and initialize a recorder. Returns NULL on failure, including a
 * configuration that exceeds LV_REC_MAX_QUEUES / LV_REC_MAX_RAM (a one-line
 * `lv-rec:` diagnostic goes to stderr). Not available with LV_REC_NO_MALLOC. */
#ifndef LV_REC_NO_MALLOC
lv_rec *lv_rec_open(const lv_rec_config *cfg);
#endif
/* Initialize caller-provided storage; cfg->scratch must be set with LV_REC_NO_MALLOC.
 * Returns LV_REC_OK (0) or a negative LV_REC_E_* code; never clamps. */
int lv_rec_init(lv_rec *rec, const lv_rec_config *cfg);
/* Human-readable text for an LV_REC_E_* code. */
const char *lv_rec_strerror(int code);
/* Emit the header if nothing was recorded yet, flush, and release owned memory.
 * Returns non-zero if any sink write failed. */
int lv_rec_close(lv_rec *rec);

/* One driver access to the PCI common configuration (PCI) or the MMIO register
 * block (MMIO). For reads pass the value the device returned. */
void lv_rec_reg_access(lv_rec *rec, int is_write, uint32_t offset, unsigned width, uint64_t value);
/* Same, for an explicit space (LV_REC_SPACE_*): PCI device config, ISR, notify. */
void lv_rec_reg_access_ex(lv_rec *rec, int space, int is_write, uint32_t offset,
                          unsigned width, uint64_t value);

/* Queue service bracket. */
void lv_rec_queue_begin(lv_rec *rec, unsigned qidx);
void lv_rec_queue_end(lv_rec *rec, unsigned qidx, int irq_fired, int needs_reset);
/*
 * Discard the step opened by lv_rec_queue_begin when the device popped
 * nothing (it only peeked). Emits no record and rewinds the recorder's avail
 * cursor (split: last seen avail idx; packed: avail slot and wrap counter) to
 * its value before `begin`, so the chains `begin` saw stay pending and are
 * reported by the next begin/end that services them. Write notes of the
 * aborted step are dropped. A no-op when no step is open on `qidx`.
 */
void lv_rec_queue_abort(lv_rec *rec, unsigned qidx);

/* Optional exact write reporting (unioned with diffing). `lv_rec_note_write`
 * attributes the write to the most recently begun queue whose step is still
 * open (an end or abort of that queue falls back to another open queue).
 * Outside any open step the write is dropped and a one-time `lv-rec:` note is
 * emitted; use `lv_rec_note_write_q` to name the queue explicitly. */
void lv_rec_note_write(lv_rec *rec, uint64_t gpa, uint64_t len);
void lv_rec_note_write_q(lv_rec *rec, unsigned qidx, uint64_t gpa, uint64_t len);

/* Device-originated transport events. `lv_rec_used_irq` is REQUIRED for
 * transport-only recording (no queue begin/end): it is the only evidence of
 * a used-buffer interrupt there. */
void lv_rec_config_change(lv_rec *rec, uint32_t offset, const void *data, size_t len);
void lv_rec_needs_reset(lv_rec *rec);
void lv_rec_used_irq(lv_rec *rec, unsigned qidx);
/* VIRTIO_F_RING_RESET: the device finished resetting queue `qidx` (call after
 * recording the driver's queue_reset / QueueReset write, before the driver
 * can read the register back as 0). Also restarts the queue's cursors.
 * Ignored for a queue index >= cfg.n_queues. */
void lv_rec_queue_reset_done(lv_rec *rec, unsigned qidx);
/* VIRTIO_F_SUSPEND: the device finished a suspend / resume request
 * (`ok` = 0 when it failed and set DEVICE_NEEDS_RESET instead). */
void lv_rec_suspend_done(lv_rec *rec, int ok);
void lv_rec_resume_done(lv_rec *rec, int ok);

/* Queue-only traces (no register accesses recorded): declare the negotiated
 * features and queue configuration. Call before the first queue_begin so
 * they land in the header. */
void lv_rec_set_driver_features(lv_rec *rec, uint64_t features);
void lv_rec_set_queue(lv_rec *rec, unsigned qidx, uint16_t size, uint64_t desc_gpa,
                      uint64_t driver_gpa, uint64_t device_gpa);

/* Free-form `note` record. The recorder's own degradation notes start with
 * "lv-rec: " (the auditor reports those as incomplete-trace warnings). */
void lv_rec_note(lv_rec *rec, const char *text);

#ifdef __cplusplus
}
#endif

#endif /* LV_TRACE_RECORDER_H */

/* ======================================================================== */
#ifdef LV_TRACE_RECORDER_IMPLEMENTATION
#ifndef LV_TRACE_RECORDER_IMPLEMENTATION_DONE
#define LV_TRACE_RECORDER_IMPLEMENTATION_DONE

#include <stdarg.h>
#include <string.h>
#ifndef LV_REC_NO_MALLOC
#include <stdlib.h>
#endif

#define LV__DESC_F_NEXT     0x1u
#define LV__DESC_F_WRITE    0x2u
#define LV__DESC_F_INDIRECT 0x4u
#define LV__PK_F_AVAIL      (1u << 7)
#define LV__PK_F_USED       (1u << 15)
#define LV__F_RING_PACKED   (1ull << 34)
#define LV__F_RING_RESET    (1ull << 40)
#define LV__S_FEATURES_OK   0x08u

/* ---------- output ---------- */

static void lv__out(lv_rec *rec, const char *s, size_t n) {
    if (n == 0u) return;
    if (rec->cfg.out != NULL) {
        if (fwrite(s, 1u, n, rec->cfg.out) != n) rec->error = 1;
    } else if (rec->cfg.write != NULL) {
        if (rec->cfg.write(rec->cfg.write_ctx, s, n) != 0) rec->error = 1;
    }
}

static void lv__puts(lv_rec *rec, const char *s) { lv__out(rec, s, strlen(s)); }

#if defined(__GNUC__) || defined(__clang__)
static void lv__printf(lv_rec *rec, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
#endif
static void lv__printf(lv_rec *rec, const char *fmt, ...) {
    va_list ap;
    int n;
    va_start(ap, fmt);
    n = vsnprintf(rec->fmt, sizeof(rec->fmt), fmt, ap);
    va_end(ap);
    if (n < 0) {
        rec->error = 1;
        return;
    }
    if ((size_t)n >= sizeof(rec->fmt)) {
        rec->error = 1;
        n = (int)sizeof(rec->fmt) - 1;
    }
    lv__out(rec, rec->fmt, (size_t)n);
}

static void lv__end_record(lv_rec *rec) {
    lv__out(rec, "}\n", 2u);
    if (rec->cfg.out != NULL && (rec->cfg.flags & LV_REC_F_FLUSH_EACH) != 0u) {
        if (fflush(rec->cfg.out) != 0) rec->error = 1;
    }
}

/* Length (2..4) of the well-formed UTF-8 sequence at `s`, or 0. Rejects
 * overlong forms, surrogates and code points above U+10FFFF. `s` is
 * NUL-terminated and each byte is checked before the next one is read. */
static unsigned lv__utf8_len(const unsigned char *s) {
    unsigned char c = s[0], lo = 0x80u, hi = 0xBFu;
    unsigned n, k;
    if (c >= 0xC2u && c <= 0xDFu) {
        n = 2u;
    } else if (c >= 0xE0u && c <= 0xEFu) {
        n = 3u;
        if (c == 0xE0u) lo = 0xA0u;
        if (c == 0xEDu) hi = 0x9Fu;
    } else if (c >= 0xF0u && c <= 0xF4u) {
        n = 4u;
        if (c == 0xF0u) lo = 0x90u;
        if (c == 0xF4u) hi = 0x8Fu;
    } else {
        return 0u;
    }
    if (s[1] < lo || s[1] > hi) return 0u;
    for (k = 2u; k < n; ++k) {
        if ((s[k] & 0xC0u) != 0x80u) return 0u;
    }
    return n;
}

/* JSON string literal. Output is always valid UTF-8: well-formed UTF-8
 * sequences pass through; any other byte >= 0x80 is written as \u00XX (its
 * Latin-1 reading), so a mis-encoded producer string cannot break a consumer. */
static void lv__json_str(lv_rec *rec, const char *str) {
    const unsigned char *s = (const unsigned char *)str;
    char buf[8];
    lv__out(rec, "\"", 1u);
    while (*s != 0u) {
        unsigned char c = *s;
        if (c == '"' || c == '\\') {
            buf[0] = '\\';
            buf[1] = (char)c;
            lv__out(rec, buf, 2u);
            s++;
        } else if (c < 0x20u) {
            snprintf(buf, sizeof(buf), "\\u%04x", (unsigned)c);
            lv__out(rec, buf, 6u);
            s++;
        } else if (c < 0x80u) {
            lv__out(rec, (const char *)s, 1u);
            s++;
        } else {
            unsigned n = lv__utf8_len(s);
            if (n != 0u) {
                lv__out(rec, (const char *)s, n);
                s += n;
            } else {
                snprintf(buf, sizeof(buf), "\\u%04x", (unsigned)c);
                lv__out(rec, buf, 6u);
                s++;
            }
        }
    }
    lv__out(rec, "\"", 1u);
}

static void lv__hex(lv_rec *rec, uint64_t v) {
    lv__printf(rec, "\"0x%llx\"", (unsigned long long)v);
}

static void lv__header(lv_rec *rec) {
    unsigned i;
    if (rec->header_done) return;
    rec->header_done = 1;
    lv__puts(rec, "{\"type\":\"header\",\"format\":\"lv-trace-v1\",\"transport\":");
    lv__puts(rec, rec->cfg.transport == LV_REC_MMIO ? "\"mmio\"" : "\"pci\"");
    lv__puts(rec, ",\"device_features\":");
    if (rec->cfg.device_features_hi != 0u) {
        lv__printf(rec, "\"0x%llx%016llx\"", (unsigned long long)rec->cfg.device_features_hi,
                   (unsigned long long)rec->cfg.device_features);
    } else {
        lv__hex(rec, rec->cfg.device_features);
    }
    if (rec->has_driver_features) {
        lv__puts(rec, ",\"driver_features\":");
        lv__hex(rec, rec->driver_features);
    }
    lv__puts(rec, ",\"ram\":[");
    for (i = 0; i < rec->n_ram; ++i) {
        if (i) lv__puts(rec, ",");
        lv__puts(rec, "[");
        lv__hex(rec, rec->ram[i].base);
        lv__puts(rec, ",");
        lv__hex(rec, rec->ram[i].len);
        lv__puts(rec, "]");
    }
    lv__puts(rec, "],\"queues\":[");
    for (i = 0; i < rec->n_queues; ++i) {
        const lv__rec_queue *q = &rec->q[i];
        if (i) lv__puts(rec, ",");
        lv__printf(rec, "{\"index\":%u,\"max_size\":%u", i, (unsigned)q->max_size);
        if (q->api_configured) {
            lv__printf(rec, ",\"size\":%u,\"desc\":", (unsigned)q->size);
            lv__hex(rec, q->desc);
            lv__puts(rec, ",\"driver\":");
            lv__hex(rec, q->driver);
            lv__puts(rec, ",\"device\":");
            lv__hex(rec, q->device);
        }
        lv__puts(rec, "}");
    }
    lv__puts(rec, "]");
    if (rec->cfg.transport == LV_REC_MMIO) {
        if (rec->cfg.mmio_device_id != 0u) {
            lv__printf(rec, ",\"mmio\":{\"device_id\":%u}", rec->cfg.mmio_device_id);
        }
    } else {
        lv__printf(rec, ",\"pci\":{\"msix\":%s,\"msix_vectors\":%u}",
                   rec->cfg.pci_msix ? "true" : "false", rec->cfg.pci_msix_vectors);
    }
    if (rec->has_producer) {
        lv__puts(rec, ",\"producer\":");
        lv__json_str(rec, rec->producer);
    }
    lv__end_record(rec);
}

void lv_rec_note(lv_rec *rec, const char *text) {
    if (rec == NULL || text == NULL) return;
    lv__header(rec);
    lv__puts(rec, "{\"type\":\"note\",\"text\":");
    lv__json_str(rec, text);
    lv__end_record(rec);
}

/* ---------- guest access ---------- */

static int lv__gpa_add_ok(uint64_t base, uint64_t off, uint64_t len) {
    if (off > UINT64_MAX - base) return 0;
    if (len > 0u && len - 1u > UINT64_MAX - (base + off)) return 0;
    return 1;
}

static int lv__rd(lv_rec *rec, lv__rec_queue *q, uint64_t gpa, void *buf, size_t len) {
    if (!lv__gpa_add_ok(gpa, 0u, (uint64_t)len) ||
        rec->cfg.read_guest(rec->cfg.guest_ctx, gpa, buf, len) != 0) {
        if (q != NULL) q->read_failed = 1;
        memset(buf, 0, len);
        return -1;
    }
    return 0;
}

static uint16_t lv__le16(const uint8_t *p) {
    return (uint16_t)((unsigned)p[0] | ((unsigned)p[1] << 8));
}
static uint32_t lv__le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint64_t lv__le64(const uint8_t *p) {
    return (uint64_t)lv__le32(p) | ((uint64_t)lv__le32(p + 4) << 32);
}

static void lv__put_le(uint8_t *dst, unsigned width, uint64_t v) {
    unsigned i;
    for (i = 0; i < width; ++i) dst[i] = (uint8_t)(v >> (8u * i));
}

static int lv__rd16_ok(lv_rec *rec, lv__rec_queue *q, uint64_t gpa, uint16_t *out) {
    uint8_t b[2];
    if (lv__rd(rec, q, gpa, b, 2u) != 0) {
        *out = 0u;
        return -1;
    }
    *out = lv__le16(b);
    return 0;
}

static uint16_t lv__rd16(lv_rec *rec, lv__rec_queue *q, uint64_t gpa) {
    uint16_t v = 0u;
    (void)lv__rd16_ok(rec, q, gpa, &v);
    return v;
}

/* ---------- chain / segment / snapshot pools ---------- */

static void lv__compact(lv_rec *rec) {
    /* Live chains own disjoint, allocation-ordered runs of segs[] and scratch[].
     * Slide them down in allocation order (memmove-safe: destinations never
     * pass sources). */
    uint8_t moved[LV_REC_MAX_CHAINS];
    uint32_t seg_top = 0u;
    size_t snap_top = 0u;
    memset(moved, 0, sizeof(moved));
    for (;;) {
        int best = -1;
        unsigned i;
        for (i = 0; i < LV_REC_MAX_CHAINS; ++i) {
            const lv__rec_chain *c = &rec->chains[i];
            if (!c->live || moved[i]) continue;
            if (best < 0 || c->first_seg < rec->chains[best].first_seg) best = (int)i;
        }
        if (best < 0) break;
        moved[best] = 1u;
        {
            lv__rec_chain *c = &rec->chains[best];
            uint32_t k;
            for (k = 0; k < c->n_segs; ++k) {
                lv__rec_seg s = rec->segs[c->first_seg + k];
                if (s.snapped) {
                    if (s.snap_off != snap_top) {
                        memmove(rec->scratch + snap_top, rec->scratch + s.snap_off, s.len);
                    }
                    s.snap_off = snap_top;
                    snap_top += s.len;
                }
                rec->segs[seg_top + k] = s;
            }
            c->first_seg = seg_top;
            seg_top += c->n_segs;
        }
    }
    rec->seg_top = seg_top;
    rec->scratch_top = snap_top;
}

static void lv__chain_free_id(lv_rec *rec, unsigned qidx, uint16_t id) {
    unsigned i;
    for (i = 0; i < LV_REC_MAX_CHAINS; ++i) {
        lv__rec_chain *c = &rec->chains[i];
        if (c->live && c->has_id && c->queue == qidx && c->id == id) c->live = 0;
    }
}

static lv__rec_chain *lv__chain_find(lv_rec *rec, unsigned qidx, uint16_t id) {
    unsigned i;
    for (i = 0; i < LV_REC_MAX_CHAINS; ++i) {
        lv__rec_chain *c = &rec->chains[i];
        if (c->live && c->has_id && c->queue == qidx && c->id == id) return c;
    }
    return NULL;
}

/* New live chain on `qidx`. With has_id, a stale live chain with the same id
 * is replaced; without, the id is assigned later (packed: once the walk has
 * read the buffer id from the last descriptor). */
static lv__rec_chain *lv__chain_new(lv_rec *rec, unsigned qidx, int has_id, uint16_t id) {
    unsigned i;
    if (has_id) lv__chain_free_id(rec, qidx, id);
    for (i = 0; i < LV_REC_MAX_CHAINS; ++i) {
        lv__rec_chain *c = &rec->chains[i];
        if (!c->live) {
            if (rec->seg_top >= LV_REC_MAX_SEGS) lv__compact(rec);
            c->live = 1;
            c->queue = (uint8_t)qidx;
            c->fresh = 1u;
            c->has_id = (uint8_t)(has_id ? 1u : 0u);
            c->id = has_id ? id : 0u;
            c->slots = 0u;
            c->first_seg = rec->seg_top;
            c->n_segs = 0u;
            return c;
        }
    }
    return NULL;
}

static void lv__seg_add(lv_rec *rec, lv__rec_queue *q, lv__rec_chain *c, uint64_t gpa,
                        uint32_t len, int writable) {
    lv__rec_seg *s;
    if (c == NULL || len == 0u) return;
    if (c->first_seg + c->n_segs >= LV_REC_MAX_SEGS) {
        lv__compact(rec);
        if (c->first_seg + c->n_segs >= LV_REC_MAX_SEGS) {
            q->snap_overflow = 1;
            return;
        }
    }
    s = &rec->segs[c->first_seg + c->n_segs];
    c->n_segs++;
    rec->seg_top = c->first_seg + c->n_segs;
    s->gpa = gpa;
    s->len = len;
    s->writable = (uint8_t)(writable ? 1 : 0);
    s->snapped = 0u;
    s->snap_off = 0u;
    if ((rec->cfg.flags & LV_REC_F_NO_DIFF) != 0u) return;
    if (!writable && (rec->cfg.flags & LV_REC_F_NO_READABLE_DIFF) != 0u) return;
    if (rec->scratch_len - rec->scratch_top < len) {
        lv__compact(rec);
        if (rec->scratch_len - rec->scratch_top < len) {
            q->snap_overflow = 1;
            return;
        }
        /* compaction may have moved this chain's segments */
        s = &rec->segs[c->first_seg + c->n_segs - 1u];
    }
    if (!lv__gpa_add_ok(gpa, 0u, (uint64_t)len)) {
        return; /* address wraps past 2^64: not readable guest RAM */
    }
    if (rec->cfg.read_guest(rec->cfg.guest_ctx, gpa, rec->scratch + rec->scratch_top, len) != 0) {
        return; /* not guest RAM: nothing the device could legally write anyway */
    }
    s->snap_off = rec->scratch_top;
    s->snapped = 1u;
    rec->scratch_top += len;
}

static void lv__step_desc(lv__rec_queue *q, uint8_t kind, uint16_t idx, uint16_t slot,
                          const uint8_t *raw) {
    lv__rec_desc *d;
    if (q->n_descs >= LV_REC_MAX_STEP_DESCS) {
        q->overflow = 1;
        return;
    }
    d = &q->descs[q->n_descs++];
    d->kind = kind;
    d->idx = idx;
    d->slot = slot;
    if (kind <= 1u) { /* split: addr len flags next */
        d->addr = lv__le64(raw + LV__SPLIT_DESC_ADDR);
        d->len = lv__le32(raw + LV__SPLIT_DESC_LEN);
        d->flags = lv__le16(raw + LV__SPLIT_DESC_FLAGS);
        d->aux = lv__le16(raw + LV__SPLIT_DESC_NEXT);
    } else {          /* packed: addr len id flags */
        d->addr = lv__le64(raw + LV__PACKED_DESC_ADDR);
        d->len = lv__le32(raw + LV__PACKED_DESC_LEN);
        d->aux = lv__le16(raw + LV__PACKED_DESC_ID);
        d->flags = lv__le16(raw + LV__PACKED_DESC_FLAGS);
    }
}

/* ---------- split ---------- */

static void lv__split_walk(lv_rec *rec, unsigned qidx, uint16_t head) {
    lv__rec_queue *q = &rec->q[qidx];
    lv__rec_chain *c = lv__chain_new(rec, qidx, 1, head);
    uint16_t cur = head;
    unsigned hops = 0u;
    uint8_t raw[LV__SPLIT_DESC_BYTES];
    if (c == NULL) q->snap_overflow = 1;
    while (hops < q->size && cur < q->size) {
        uint64_t addr;
        uint32_t len;
        uint16_t flags, next;
        uint64_t doff = (uint64_t)cur * LV__SPLIT_DESC_BYTES;
        if (!lv__gpa_add_ok(q->desc, doff, sizeof(raw))) {
            q->read_failed = 1u;
            break;
        }
        if (lv__rd(rec, q, q->desc + doff, raw, sizeof(raw)) != 0) break;
        lv__step_desc(q, 0u, cur, 0u, raw);
        hops++;
        addr = lv__le64(raw + LV__SPLIT_DESC_ADDR);
        len = lv__le32(raw + LV__SPLIT_DESC_LEN);
        flags = lv__le16(raw + LV__SPLIT_DESC_FLAGS);
        next = lv__le16(raw + LV__SPLIT_DESC_NEXT);
        if ((flags & LV__DESC_F_INDIRECT) != 0u) {
            uint32_t n = len / LV__SPLIT_DESC_BYTES;
            uint16_t icur = 0u;
            unsigned ih = 0u;
            if (len == 0u || (len % LV__SPLIT_DESC_BYTES) != 0u) break;
            while (ih < n && icur < n) {
                uint16_t ifl;
                uint64_t ioff = (uint64_t)icur * LV__SPLIT_DESC_BYTES;
                if (ih >= LV_REC_MAX_INDIRECT || icur >= 32768u) {
                    q->overflow = 1u;
                    break;
                }
                if (!lv__gpa_add_ok(addr, ioff, sizeof(raw))) {
                    q->read_failed = 1u;
                    break;
                }
                if (lv__rd(rec, q, addr + ioff, raw, sizeof(raw)) != 0) break;
                lv__step_desc(q, 1u, icur, cur, raw);
                ifl = lv__le16(raw + LV__SPLIT_DESC_FLAGS);
                lv__seg_add(rec, q, c, lv__le64(raw + LV__SPLIT_DESC_ADDR),
                            lv__le32(raw + LV__SPLIT_DESC_LEN),
                            (ifl & LV__DESC_F_WRITE) != 0u);
                ih++;
                if ((ifl & LV__DESC_F_NEXT) == 0u) break;
                icur = lv__le16(raw + LV__SPLIT_DESC_NEXT);
            }
            break;
        }
        lv__seg_add(rec, q, c, addr, len, (flags & LV__DESC_F_WRITE) != 0u);
        if ((flags & LV__DESC_F_NEXT) == 0u) break;
        cur = next;
    }
}

static void lv__split_scan(lv_rec *rec, unsigned qidx) {
    lv__rec_queue *q = &rec->q[qidx];
    uint16_t avail_idx = 0u;
    uint16_t n, k;
    if (!lv__gpa_add_ok(q->driver, LV__SPLIT_RING_IDX, LV__WIRE_LE16_BYTES)) {
        q->read_failed = 1u;
        return;
    }
    if (lv__rd16_ok(rec, q, q->driver + LV__SPLIT_RING_IDX, &avail_idx) != 0) return;
    n = (uint16_t)(avail_idx - q->seen_avail);
    q->avail_idx = avail_idx;
    if (n > q->size) return; /* driver bug: reported via avail_idx, nothing to walk */
    for (k = 0; k < n; ++k) {
        uint16_t slot = (uint16_t)((uint16_t)(q->seen_avail + k) % q->size);
        uint64_t aoff = LV__SPLIT_RING_HEADER_BYTES + (uint64_t)slot * LV__SPLIT_AVAIL_ENTRY_BYTES;
        uint16_t head = 0u;
        if (q->n_avail >= LV_REC_MAX_STEP_AVAIL) {
            q->overflow = 1;
            n = k;
            break;
        }
        if (!lv__gpa_add_ok(q->driver, aoff, LV__SPLIT_AVAIL_ENTRY_BYTES)) {
            q->read_failed = 1u;
            n = k;
            break;
        }
        if (lv__rd16_ok(rec, q, q->driver + aoff, &head) != 0) {
            n = k;
            break;
        }
        q->avail[q->n_avail].slot = slot;
        q->avail[q->n_avail].head = head;
        q->n_avail++;
        if (head < q->size) lv__split_walk(rec, qidx, head);
    }
    q->seen_avail = (uint16_t)(q->seen_avail + n);
}

/* ---------- packed ---------- */

static void lv__pk_advance(const lv__rec_queue *q, uint16_t *idx, uint8_t *wrap) {
    *idx = (uint16_t)(*idx + 1u);
    if (*idx >= q->size) {
        *idx = 0u;
        *wrap ^= 1u;
    }
}

static void lv__packed_scan(lv_rec *rec, unsigned qidx) {
    lv__rec_queue *q = &rec->q[qidx];
    unsigned scanned = 0u;
    uint8_t raw[LV__PACKED_DESC_BYTES];
    while (scanned < q->size) {
        uint16_t flags, slots = 0u, id = 0u;
        uint8_t a, u;
        lv__rec_chain *c;
        uint64_t doff = (uint64_t)q->pk_avail * LV__PACKED_DESC_BYTES;
        if (!lv__gpa_add_ok(q->desc, doff, sizeof(raw))) {
            q->read_failed = 1u;
            break;
        }
        if (lv__rd(rec, q, q->desc + doff, raw, sizeof(raw)) != 0) break;
        flags = lv__le16(raw + LV__PACKED_DESC_FLAGS);
        a = (uint8_t)((flags & LV__PK_F_AVAIL) ? 1u : 0u);
        u = (uint8_t)((flags & LV__PK_F_USED) ? 1u : 0u);
        if (a != q->pk_avail_wrap || u == q->pk_avail_wrap) break;
        c = lv__chain_new(rec, qidx, 0, 0u);
        if (c == NULL) q->snap_overflow = 1;
        for (;;) {
            uint16_t slot = q->pk_avail;
            uint64_t addr = lv__le64(raw + LV__PACKED_DESC_ADDR);
            uint32_t len = lv__le32(raw + LV__PACKED_DESC_LEN);
            flags = lv__le16(raw + LV__PACKED_DESC_FLAGS);
            id = lv__le16(raw + LV__PACKED_DESC_ID);
            lv__step_desc(q, 2u, 0u, slot, raw);
            slots++;
            lv__pk_advance(q, &q->pk_avail, &q->pk_avail_wrap);
            if ((flags & LV__DESC_F_INDIRECT) != 0u) {
                uint32_t n = len / LV__PACKED_DESC_BYTES, i;
                if (len != 0u && (len % LV__PACKED_DESC_BYTES) == 0u) {
                    for (i = 0; i < n; ++i) {
                        uint8_t ir[LV__PACKED_DESC_BYTES];
                        uint64_t ioff = (uint64_t)i * LV__PACKED_DESC_BYTES;
                        if (i >= LV_REC_MAX_INDIRECT || i >= 65536u) {
                            q->overflow = 1u;
                            break;
                        }
                        if (!lv__gpa_add_ok(addr, ioff, sizeof(ir))) {
                            q->read_failed = 1u;
                            break;
                        }
                        if (lv__rd(rec, q, addr + ioff, ir, sizeof(ir)) != 0) break;
                        lv__step_desc(q, 3u, (uint16_t)i, slot, ir);
                        lv__seg_add(rec, q, c, lv__le64(ir + LV__PACKED_DESC_ADDR),
                                    lv__le32(ir + LV__PACKED_DESC_LEN),
                                    (lv__le16(ir + LV__PACKED_DESC_FLAGS) & LV__DESC_F_WRITE) != 0u);
                    }
                }
            } else {
                lv__seg_add(rec, q, c, addr, len, (flags & LV__DESC_F_WRITE) != 0u);
            }
            if ((flags & LV__DESC_F_NEXT) == 0u || scanned + slots >= q->size) break;
            doff = (uint64_t)q->pk_avail * LV__PACKED_DESC_BYTES;
            if (!lv__gpa_add_ok(q->desc, doff, sizeof(raw))) {
                q->read_failed = 1u;
                break;
            }
            if (lv__rd(rec, q, q->desc + doff, raw, sizeof(raw)) != 0) break;
        }
        if (c != NULL) {
            lv__chain_free_id(rec, qidx, id); /* a reused id replaces the stale chain (not c) */
            c->has_id = 1u;
            c->id = id;
            c->slots = slots;
        }
        scanned += slots;
    }
}

/* ---------- queue config / reset ---------- */

/* Point last_queue at the most recently begun queue whose step is still open,
 * or -1 (lv_rec_note_write must never attach to a closed step). */
static void lv__retarget_last_queue(lv_rec *rec) {
    unsigned i;
    int best = -1;
    for (i = 0; i < rec->n_queues; ++i) {
        if (!rec->q[i].in_step) continue;
        if (best < 0 || rec->q[i].begin_seq > rec->q[best].begin_seq) best = (int)i;
    }
    rec->last_queue = best;
}

static void lv__queue_reset(lv_rec *rec, unsigned qidx) {
    lv__rec_queue *q = &rec->q[qidx];
    unsigned i;
    for (i = 0; i < LV_REC_MAX_CHAINS; ++i) {
        if (rec->chains[i].live && rec->chains[i].queue == qidx) rec->chains[i].live = 0;
    }
    q->seen_avail = 0u;
    q->seen_used = 0u;
    q->avail_idx = 0u;
    q->pk_avail = 0u;
    q->pk_avail_wrap = 1u;
    q->pk_used = 0u;
    q->pk_used_wrap = 1u;
    q->in_step = 0u;
    q->n_descs = q->n_avail = q->n_notes = 0u;
    q->overflow = q->read_failed = q->snap_overflow = q->pk_desync = 0u;
    if (rec->last_queue == (int)qidx) lv__retarget_last_queue(rec);
}

static void lv__device_reset(lv_rec *rec) {
    unsigned i;
    for (i = 0; i < rec->n_queues; ++i) {
        lv__rec_queue *q = &rec->q[i];
        lv__queue_reset(rec, i);
        q->enabled = 0u;
        if (!q->api_configured) {
            memset(q->cfg, 0, sizeof(q->cfg));
            lv__put_le(q->cfg + LV__PCI_Q_SHADOW_SIZE, LV__WIRE_LE16_BYTES, q->max_size);
            q->size = q->max_size;
            q->desc = q->driver = q->device = 0u;
        }
    }
    if (!rec->has_driver_features) rec->driver_features = 0u;
    rec->status = 0u;
    rec->drv_feat_sel = 0u;
    rec->queue_sel = 0u;
    lv__retarget_last_queue(rec);
}

static void lv__queue_sync(lv__rec_queue *q) {
    if (q->api_configured) return;
    q->size = lv__le16(q->cfg + LV__PCI_Q_SHADOW_SIZE);
    q->desc = lv__le64(q->cfg + LV__PCI_Q_SHADOW_DESCLO);
    q->driver = lv__le64(q->cfg + LV__PCI_Q_SHADOW_DRIVERLO);
    q->device = lv__le64(q->cfg + LV__PCI_Q_SHADOW_DEVICELO);
}

/* VIRTIO_F_RING_RESET reset of one queue (§2.6.1): restart its cursors and
 * drop its tracked chains; unless configured through lv_rec_set_queue, also
 * return queue_size to the maximum and clear queue_enable and the ring
 * addresses (the MSI-X vector and notify offset are kept). */
static void lv__ring_reset(lv_rec *rec, unsigned qidx) {
    lv__rec_queue *q = &rec->q[qidx];
    lv__queue_reset(rec, qidx);
    q->enabled = 0u;
    if (!q->api_configured) {
        lv__put_le(q->cfg + LV__PCI_Q_SHADOW_SIZE, LV__WIRE_LE16_BYTES, q->max_size);
        memset(q->cfg + LV__PCI_Q_SHADOW_ENABLE, 0, LV__WIRE_LE16_BYTES);
        memset(q->cfg + LV__PCI_Q_SHADOW_DESCLO, 0, LV__PCI_Q_SHADOW_ADDR_BYTES);
        lv__queue_sync(q);
    }
}

/* Driver wrote 1 to queue_reset / QueueReset for the selected queue. */
static void lv__queue_reset_request(lv_rec *rec) {
    if ((rec->driver_features & LV__F_RING_RESET) == 0u) return; /* not negotiated: rejected */
    if ((rec->status & LV__S_FEATURES_OK) == 0u) return;
    if (rec->queue_sel >= rec->n_queues || rec->q[rec->queue_sel].max_size == 0u) return;
    lv__ring_reset(rec, rec->queue_sel);
}

static void lv__set_feat32(lv_rec *rec, uint64_t v) {
    if ((rec->status & LV__S_FEATURES_OK) != 0u) return;
    if (rec->drv_feat_sel == 0u) {
        rec->driver_features = (rec->driver_features & 0xFFFFFFFF00000000ull) | (v & 0xFFFFFFFFull);
    } else if (rec->drv_feat_sel == 1u) {
        rec->driver_features = (rec->driver_features & 0xFFFFFFFFull) | ((v & 0xFFFFFFFFull) << 32);
    }
}

static void lv__track_pci_common(lv_rec *rec, uint32_t off, unsigned width, uint64_t v) {
    uint32_t i;
    if (width == 0u || width > 8u) return;
    if (off == LV__PCI_COMMON_GF && width == LV__WIRE_LE32_BYTES) {
        lv__set_feat32(rec, v);
        return;
    }
    if (off == LV__PCI_COMMON_STATUS && width == LV__WIRE_U8_BYTES) {
        if (v == 0u) {
            lv__device_reset(rec);
        } else {
            rec->status = (uint8_t)v;
        }
        return;
    }
    /* queue_notif_config_data and admin_queue_index/num are read-only and
     * need no shadow. */
    if (off == LV__PCI_COMMON_Q_RESET && width == LV__WIRE_LE16_BYTES) {
        if (v == 1u) lv__queue_reset_request(rec);
        return;
    }
    if (rec->queue_sel < rec->n_queues) {
        lv__rec_queue *q = &rec->q[rec->queue_sel];
        if (off == LV__PCI_COMMON_Q_SIZE && width == LV__WIRE_LE16_BYTES) {
            if (!q->enabled && v >= 1u && v <= q->max_size && v <= 32768u) {
                lv__put_le(q->cfg + LV__PCI_Q_SHADOW_SIZE, LV__WIRE_LE16_BYTES, v);
                lv__queue_sync(q);
            }
            return;
        }
        if (off == LV__PCI_COMMON_Q_ENABLE && width == LV__WIRE_LE16_BYTES) {
            if (!q->enabled && v == 1u && q->max_size > 0u) {
                q->enabled = 1u;
                lv__put_le(q->cfg + LV__PCI_Q_SHADOW_ENABLE, LV__WIRE_LE16_BYTES, 1u);
            }
            return;
        }
    }
    for (i = 0; i < width; ++i) {
        uint32_t o = off + i;
        uint8_t b = (uint8_t)(v >> (8u * i));
        if (o >= LV__PCI_COMMON_GFSELECT && o < LV__PCI_COMMON_GFSELECT_END) {
            uint32_t sh = 8u * (o - LV__PCI_COMMON_GFSELECT);
            rec->drv_feat_sel = (rec->drv_feat_sel & ~(0xFFu << sh)) | ((uint32_t)b << sh);
        } else if (o >= LV__PCI_COMMON_Q_SELECT && o < LV__PCI_COMMON_Q_SELECT_END) {
            uint32_t sh = 8u * (o - LV__PCI_COMMON_Q_SELECT);
            rec->queue_sel = (rec->queue_sel & ~(0xFFu << sh)) | ((uint32_t)b << sh);
        } else if (o >= LV__PCI_COMMON_Q_DESCLO && o < LV__PCI_COMMON_Q_ADDR_END &&
                   rec->queue_sel < rec->n_queues) {
            lv__rec_queue *q = &rec->q[rec->queue_sel];
            if (!q->enabled) {
                q->cfg[o - LV__PCI_COMMON_Q_SIZE] = b;
                lv__queue_sync(q);
            }
        }
    }
}

static void lv__track_mmio(lv_rec *rec, uint32_t off, unsigned width, uint64_t v) {
    lv__rec_queue *q = rec->queue_sel < rec->n_queues ? &rec->q[rec->queue_sel] : NULL;
    if (width != LV__WIRE_LE32_BYTES) return;
    switch (off) {
    case LV__MMIO_REG_DRIVER_FEATURES: lv__set_feat32(rec, v); return;
    case LV__MMIO_REG_DRIVER_FEATURES_SEL: rec->drv_feat_sel = (uint32_t)v; return;
    case LV__MMIO_REG_QUEUE_SEL: rec->queue_sel = (uint32_t)v; return;
    case LV__MMIO_REG_QUEUE_SIZE:
        if (q != NULL && !q->enabled && v >= 1u && v <= q->max_size && v <= 32768u) {
            lv__put_le(q->cfg + LV__PCI_Q_SHADOW_SIZE, LV__WIRE_LE16_BYTES, v);
            lv__queue_sync(q);
        }
        return;
    case LV__MMIO_REG_QUEUE_READY:
        if (q != NULL) {
            if (v == 1u && q->max_size > 0u) {
                q->enabled = 1u;
                lv__put_le(q->cfg + LV__PCI_Q_SHADOW_ENABLE, LV__WIRE_LE16_BYTES, 1u);
            } else if (v == 0u) {
                q->enabled = 0u;
                lv__put_le(q->cfg + LV__PCI_Q_SHADOW_ENABLE, LV__WIRE_LE16_BYTES, 0u);
            }
        }
        return;
    case LV__MMIO_REG_STATUS:
        if (v == 0u) {
            lv__device_reset(rec);
        } else if (v <= 0xFFu) {
            rec->status = (uint8_t)v;
        }
        return;
    case LV__MMIO_REG_QUEUE_DESC_LOW:
        if (q != NULL && !q->enabled) {
            lv__put_le(q->cfg + LV__PCI_Q_SHADOW_DESCLO, LV__WIRE_LE32_BYTES, v);
            lv__queue_sync(q);
        }
        return;
    case LV__MMIO_REG_QUEUE_DESC_HIGH:
        if (q != NULL && !q->enabled) {
            lv__put_le(q->cfg + LV__PCI_Q_SHADOW_DESCHI, LV__WIRE_LE32_BYTES, v);
            lv__queue_sync(q);
        }
        return;
    case LV__MMIO_REG_QUEUE_DRIVER_LOW:
        if (q != NULL && !q->enabled) {
            lv__put_le(q->cfg + LV__PCI_Q_SHADOW_DRIVERLO, LV__WIRE_LE32_BYTES, v);
            lv__queue_sync(q);
        }
        return;
    case LV__MMIO_REG_QUEUE_DRIVER_HIGH:
        if (q != NULL && !q->enabled) {
            lv__put_le(q->cfg + LV__PCI_Q_SHADOW_DRIVERHI, LV__WIRE_LE32_BYTES, v);
            lv__queue_sync(q);
        }
        return;
    case LV__MMIO_REG_QUEUE_DEVICE_LOW:
        if (q != NULL && !q->enabled) {
            lv__put_le(q->cfg + LV__PCI_Q_SHADOW_DEVICELO, LV__WIRE_LE32_BYTES, v);
            lv__queue_sync(q);
        }
        return;
    case LV__MMIO_REG_QUEUE_DEVICE_HIGH:
        if (q != NULL && !q->enabled) {
            lv__put_le(q->cfg + LV__PCI_Q_SHADOW_DEVICEHI, LV__WIRE_LE32_BYTES, v);
            lv__queue_sync(q);
        }
        return;
    case LV__MMIO_REG_QUEUE_RESET:
        if (v == 1u) lv__queue_reset_request(rec);
        return;
    default: return;
    }
}

/* ---------- register accesses ---------- */

void lv_rec_reg_access_ex(lv_rec *rec, int space, int is_write, uint32_t offset,
                          unsigned width, uint64_t value) {
    static const char *const names[] = {"common", "device", "isr", "notify", "mmio"};
    if (rec == NULL || space < 0 || space > LV_REC_SPACE_MMIO) return;
    /* Mask value to the bus access width (e.g. a 32-bit MMIO read returning
     * (uint64_t)-1 for non-existent SHM regions must emit 0xffffffff, not
     * 0xffffffffffffffff). Invalid widths are left untouched for validation. */
    if (space == LV_REC_SPACE_ISR || width == 1u) {
        value &= 0xFFull;
    } else if (width == 2u) {
        value &= 0xFFFFull;
    } else if (width == 4u) {
        value &= 0xFFFFFFFFull;
    }
    lv__header(rec);
    lv__printf(rec, "{\"type\":\"reg\",\"dir\":\"%s\",\"space\":\"%s\"", is_write ? "w" : "r",
               names[space]);
    if (space != LV_REC_SPACE_ISR) {
        lv__printf(rec, ",\"off\":\"0x%lx\",\"width\":%u", (unsigned long)offset, width);
    }
    lv__puts(rec, ",\"value\":");
    lv__hex(rec, value);
    lv__end_record(rec);
    if (!is_write) return;
    if (space == LV_REC_SPACE_COMMON) lv__track_pci_common(rec, offset, width, value);
    if (space == LV_REC_SPACE_MMIO) lv__track_mmio(rec, offset, width, value);
}

void lv_rec_reg_access(lv_rec *rec, int is_write, uint32_t offset, unsigned width, uint64_t value) {
    if (rec == NULL) return;
    lv_rec_reg_access_ex(rec, rec->cfg.transport == LV_REC_MMIO ? LV_REC_SPACE_MMIO
                                                                : LV_REC_SPACE_COMMON,
                         is_write, offset, width, value);
}

/* ---------- device events ---------- */

void lv_rec_config_change(lv_rec *rec, uint32_t offset, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    size_t i;
    if (rec == NULL || data == NULL || len == 0u) return;
    lv__header(rec);
    lv__printf(rec, "{\"type\":\"dev\",\"event\":\"config_change\",\"off\":%lu,\"data\":\"",
               (unsigned long)offset);
    for (i = 0; i < len; ++i) lv__printf(rec, "%02x", (unsigned)p[i]);
    lv__puts(rec, "\"");
    lv__end_record(rec);
}

void lv_rec_needs_reset(lv_rec *rec) {
    if (rec == NULL) return;
    lv__header(rec);
    lv__puts(rec, "{\"type\":\"dev\",\"event\":\"needs_reset\"");
    lv__end_record(rec);
}

void lv_rec_used_irq(lv_rec *rec, unsigned qidx) {
    if (rec == NULL) return;
    lv__header(rec);
    lv__printf(rec, "{\"type\":\"dev\",\"event\":\"used_irq\",\"queue\":%u", qidx);
    lv__end_record(rec);
}

void lv_rec_queue_reset_done(lv_rec *rec, unsigned qidx) {
    if (rec == NULL || qidx >= rec->n_queues) return; /* undeclared queue: nothing to record */
    lv__header(rec);
    lv__printf(rec, "{\"type\":\"dev\",\"event\":\"queue_reset_done\",\"queue\":%u", qidx);
    lv__end_record(rec);
    lv__ring_reset(rec, qidx);
}

void lv_rec_suspend_done(lv_rec *rec, int ok) {
    if (rec == NULL) return;
    lv__header(rec);
    lv__printf(rec, "{\"type\":\"dev\",\"event\":\"suspend_done\",\"ok\":%s", ok ? "true" : "false");
    lv__end_record(rec);
}

void lv_rec_resume_done(lv_rec *rec, int ok) {
    if (rec == NULL) return;
    lv__header(rec);
    lv__printf(rec, "{\"type\":\"dev\",\"event\":\"resume_done\",\"ok\":%s", ok ? "true" : "false");
    lv__end_record(rec);
}

/* ---------- queue-only configuration ---------- */

void lv_rec_set_driver_features(lv_rec *rec, uint64_t features) {
    if (rec == NULL) return;
    rec->driver_features = features;
    rec->has_driver_features = 1;
}

void lv_rec_set_queue(lv_rec *rec, unsigned qidx, uint16_t size, uint64_t desc_gpa,
                      uint64_t driver_gpa, uint64_t device_gpa) {
    lv__rec_queue *q;
    if (rec == NULL || qidx >= rec->n_queues || size == 0u || size > 32768u) return;
    q = &rec->q[qidx];
    q->api_configured = 1u;
    q->size = size;
    q->desc = desc_gpa;
    q->driver = driver_gpa;
    q->device = device_gpa;
}

/* ---------- queue service bracket ---------- */

static int lv__is_packed(const lv_rec *rec) {
    return (rec->driver_features & LV__F_RING_PACKED) != 0u;
}

static int lv__queue_ok(lv_rec *rec, unsigned qidx) {
    if (rec == NULL || qidx >= rec->n_queues) return 0;
    if (rec->q[qidx].size == 0u) return 0;
    return 1;
}

static void lv__scan(lv_rec *rec, unsigned qidx) {
    if (lv__is_packed(rec)) {
        lv__packed_scan(rec, qidx);
    } else {
        lv__split_scan(rec, qidx);
    }
}

void lv_rec_queue_begin(lv_rec *rec, unsigned qidx) {
    lv__rec_queue *q;
    if (!lv__queue_ok(rec, qidx)) return;
    lv__header(rec);
    rec->last_queue = (int)qidx;
    q = &rec->q[qidx];
    q->begin_seq = ++rec->begin_counter;
    if (q->in_step) return; /* nested begin: keep the open step */
    q->in_step = 1u;
    q->sv_seen_avail = q->seen_avail;
    q->sv_avail_idx = q->avail_idx;
    q->sv_pk_avail = q->pk_avail;
    q->sv_pk_avail_wrap = q->pk_avail_wrap;
    lv__scan(rec, qidx);
}

void lv_rec_queue_abort(lv_rec *rec, unsigned qidx) {
    lv__rec_queue *q;
    unsigned i;
    if (!lv__queue_ok(rec, qidx)) return;
    q = &rec->q[qidx];
    if (!q->in_step) return;
    /* Forget the chains this step's scan added; the rewound cursor re-walks
     * them at the next begin. Their pool space is reclaimed by compaction. */
    for (i = 0; i < LV_REC_MAX_CHAINS; ++i) {
        lv__rec_chain *c = &rec->chains[i];
        if (c->live && c->queue == qidx && c->fresh) c->live = 0;
    }
    q->seen_avail = q->sv_seen_avail;
    q->avail_idx = q->sv_avail_idx;
    q->pk_avail = q->sv_pk_avail;
    q->pk_avail_wrap = q->sv_pk_avail_wrap;
    q->in_step = 0u;
    q->n_descs = q->n_avail = q->n_notes = 0u;
    q->overflow = q->read_failed = q->snap_overflow = q->pk_desync = 0u;
    if (rec->last_queue == (int)qidx) lv__retarget_last_queue(rec);
}

static void lv__emit_descs(lv_rec *rec, const lv__rec_queue *q, int packed) {
    unsigned i;
    int first = 1;
    lv__puts(rec, ",\"descs\":[");
    for (i = 0; i < q->n_descs; ++i) {
        const lv__rec_desc *d = &q->descs[i];
        if (d->kind != (packed ? 2u : 0u)) continue;
        if (!first) lv__puts(rec, ",");
        first = 0;
        if (packed) {
            lv__printf(rec, "{\"slot\":%u,\"addr\":\"0x%llx\",\"len\":%lu,\"id\":%u,\"flags\":\"0x%x\"}",
                       (unsigned)d->slot, (unsigned long long)d->addr, (unsigned long)d->len,
                       (unsigned)d->aux, (unsigned)d->flags);
        } else {
            lv__printf(rec, "{\"idx\":%u,\"addr\":\"0x%llx\",\"len\":%lu,\"flags\":\"0x%x\",\"next\":%u}",
                       (unsigned)d->idx, (unsigned long long)d->addr, (unsigned long)d->len,
                       (unsigned)d->flags, (unsigned)d->aux);
        }
    }
    lv__puts(rec, "],\"indirect\":[");
    first = 1;
    for (i = 0; i < q->n_descs; ++i) {
        const lv__rec_desc *d = &q->descs[i];
        if (d->kind != (packed ? 3u : 1u)) continue;
        if (!first) lv__puts(rec, ",");
        first = 0;
        if (packed) {
            lv__printf(rec,
                       "{\"slot\":%u,\"idx\":%u,\"addr\":\"0x%llx\",\"len\":%lu,\"id\":%u,\"flags\":\"0x%x\"}",
                       (unsigned)d->slot, (unsigned)d->idx, (unsigned long long)d->addr,
                       (unsigned long)d->len, (unsigned)d->aux, (unsigned)d->flags);
        } else {
            /* slot: descriptor-table index of the INDIRECT descriptor, keying the table. */
            lv__printf(rec,
                       "{\"slot\":%u,\"idx\":%u,\"addr\":\"0x%llx\",\"len\":%lu,\"flags\":\"0x%x\",\"next\":%u}",
                       (unsigned)d->slot, (unsigned)d->idx, (unsigned long long)d->addr,
                       (unsigned long)d->len, (unsigned)d->flags, (unsigned)d->aux);
        }
    }
    lv__puts(rec, "]");
}

/* Diff one snapshotted segment; emit a [first, last] changed range; refresh the snapshot. */
static int lv__diff_seg(lv_rec *rec, lv__rec_queue *q, lv__rec_seg *s, int first) {
    uint32_t done = 0u;
    int64_t lo = -1, hi = -1;
    while (done < s->len) {
        uint32_t n = s->len - done;
        uint8_t *snap = rec->scratch + s->snap_off + done;
        uint32_t k;
        if (n > (uint32_t)sizeof(rec->tmp)) n = (uint32_t)sizeof(rec->tmp);
        if (!lv__gpa_add_ok(s->gpa, (uint64_t)done, (uint64_t)n)) {
            q->read_failed = 1u;
            break;
        }
        if (lv__rd(rec, q, s->gpa + done, rec->tmp, n) != 0) break;
        if (memcmp(rec->tmp, snap, n) != 0) {
            for (k = 0; k < n; ++k) {
                if (rec->tmp[k] != snap[k]) {
                    if (lo < 0) lo = (int64_t)(done + k);
                    hi = (int64_t)(done + k);
                }
            }
            memcpy(snap, rec->tmp, n);
        }
        done += n;
    }
    if (lo >= 0) {
        if (!first) lv__puts(rec, ",");
        lv__printf(rec, "[\"0x%llx\",%lu]", (unsigned long long)(s->gpa + (uint64_t)lo),
                   (unsigned long)(hi - lo + 1));
        return 0;
    }
    return first;
}

static void lv__emit_dirty(lv_rec *rec, unsigned qidx) {
    lv__rec_queue *q = &rec->q[qidx];
    unsigned i;
    int first = 1;
    lv__puts(rec, ",\"dirty\":[");
    for (i = 0; i < LV_REC_MAX_CHAINS; ++i) {
        lv__rec_chain *c = &rec->chains[i];
        uint32_t k;
        if (!c->live || c->queue != qidx) continue;
        for (k = 0; k < c->n_segs; ++k) {
            lv__rec_seg *s = &rec->segs[c->first_seg + k];
            if (s->snapped) first = lv__diff_seg(rec, q, s, first);
        }
    }
    for (i = 0; i < q->n_notes; ++i) {
        if (!first) lv__puts(rec, ",");
        first = 0;
        lv__printf(rec, "[\"0x%llx\",%llu]", (unsigned long long)q->notes[i].base,
                   (unsigned long long)q->notes[i].len);
    }
    lv__puts(rec, "]");
}

static void lv__emit_used_split(lv_rec *rec, unsigned qidx, uint16_t used_idx, int used_ok) {
    lv__rec_queue *q = &rec->q[qidx];
    uint16_t n, start, k;
    int first = 1;
    lv__puts(rec, ",\"used\":[");
    if (!used_ok) {
        lv__puts(rec, "]");
        return;
    }
    n = (uint16_t)(used_idx - q->seen_used);
    start = q->seen_used;
    if (n > q->size) {
        start = (uint16_t)(used_idx - q->size);
        n = q->size;
    }
    for (k = 0; k < n; ++k) {
        uint16_t slot = (uint16_t)((uint16_t)(start + k) % q->size);
        uint64_t eoff = LV__SPLIT_RING_HEADER_BYTES + (uint64_t)slot * LV__SPLIT_USED_ELEM_BYTES;
        uint8_t raw[LV__SPLIT_USED_ELEM_BYTES];
        uint32_t id, len;
        if (!lv__gpa_add_ok(q->device, eoff, sizeof(raw))) {
            q->read_failed = 1u;
            break;
        }
        if (lv__rd(rec, q, q->device + eoff, raw, sizeof(raw)) != 0) break;
        id = lv__le32(raw + LV__SPLIT_USED_ELEM_ID);
        len = lv__le32(raw + LV__SPLIT_USED_ELEM_LEN);
        if (!first) lv__puts(rec, ",");
        first = 0;
        lv__printf(rec, "{\"id\":%lu,\"len\":%lu}", (unsigned long)id, (unsigned long)len);
        if (id <= 0xFFFFu) lv__chain_free_id(rec, qidx, (uint16_t)id);
    }
    lv__puts(rec, "]");
    q->seen_used = (uint16_t)(start + k);
}

static void lv__emit_used_packed(lv_rec *rec, unsigned qidx) {
    lv__rec_queue *q = &rec->q[qidx];
    unsigned guard = 0u;
    int first = 1;
    uint8_t raw[LV__PACKED_DESC_BYTES];
    lv__puts(rec, ",\"used\":[");
    while (guard < q->size) {
        uint16_t flags, id, slots, s;
        uint32_t used_len;
        uint8_t a, u;
        lv__rec_chain *c;
        uint64_t doff = (uint64_t)q->pk_used * LV__PACKED_DESC_BYTES;
        if (!lv__gpa_add_ok(q->desc, doff, sizeof(raw))) {
            q->read_failed = 1u;
            break;
        }
        if (lv__rd(rec, q, q->desc + doff, raw, sizeof(raw)) != 0) break;
        flags = lv__le16(raw + LV__PACKED_DESC_FLAGS);
        a = (uint8_t)((flags & LV__PK_F_AVAIL) ? 1u : 0u);
        u = (uint8_t)((flags & LV__PK_F_USED) ? 1u : 0u);
        if (a != q->pk_used_wrap || u != q->pk_used_wrap) break;
        id = lv__le16(raw + LV__PACKED_DESC_ID);
        /* Per OASIS VIRTIO 1.4 §2.8.3-§2.8.4, Element Length is reserved unless
         * VIRTQ_DESC_F_WRITE is set on the used descriptor. */
        used_len = (flags & LV__DESC_F_WRITE) != 0u ? lv__le32(raw + LV__PACKED_DESC_LEN) : 0u;
        c = lv__chain_find(rec, qidx, id);
        slots = (c != NULL && c->slots != 0u) ? c->slots : 1u;
        if (!first) lv__puts(rec, ",");
        first = 0;
        lv__printf(rec, "{\"id\":%u,\"len\":%lu,\"slots\":%u}", (unsigned)id,
                   (unsigned long)used_len, (unsigned)slots);
        lv__chain_free_id(rec, qidx, id);
        for (s = 0; s < slots; ++s) {
            if (q->pk_used == q->pk_avail && q->pk_used_wrap == q->pk_avail_wrap) {
                q->pk_desync = 1u;
                lv__pk_advance(q, &q->pk_avail, &q->pk_avail_wrap);
            }
            lv__pk_advance(q, &q->pk_used, &q->pk_used_wrap);
        }
        guard += slots;
    }
    lv__puts(rec, "]");
}

void lv_rec_queue_end(lv_rec *rec, unsigned qidx, int irq_fired, int needs_reset) {
    lv__rec_queue *q;
    int packed;
    uint16_t split_used_idx = 0u;
    int split_used_ok = 0;
    if (!lv__queue_ok(rec, qidx)) return;
    lv__header(rec);
    q = &rec->q[qidx];
    packed = lv__is_packed(rec);
    /* Pick up chains made available since begin (on packed rings, begin must
     * precede descriptor consumption because used writes overwrite slots in place). */
    lv__scan(rec, qidx);
    if (!packed) {
        if (lv__gpa_add_ok(q->device, LV__SPLIT_RING_IDX, LV__WIRE_LE16_BYTES)) {
            split_used_ok = (lv__rd16_ok(rec, q, q->device + LV__SPLIT_RING_IDX, &split_used_idx) == 0);
        } else {
            q->read_failed = 1u;
        }
    }
    if (q->overflow) lv_rec_note(rec, "lv-rec: step buffer overflow; raise LV_REC_MAX_STEP_*");
    if (q->snap_overflow) {
        lv_rec_note(rec, "lv-rec: snapshot capacity exceeded; some buffers were not diffed");
    }
    if (q->read_failed) {
        lv_rec_note(rec, "lv-rec: read_guest failed for a ring or descriptor");
        q->read_failed = 0u;
    }
    if (!packed && split_used_ok &&
        (uint16_t)(split_used_idx - q->seen_used) > q->size) {
        lv_rec_note(rec, "lv-rec: more than queue_size used elements since the last "
                         "lv_rec_queue_end; only the last queue_size are visible");
    }

    lv__printf(rec, "{\"type\":\"%s\",\"queue\":%u", packed ? "packed" : "split", qidx);
    if (packed) {
        uint8_t ev[LV__PACKED_EVENT_BYTES];
        lv__rd(rec, q, q->driver, ev, sizeof(ev));
        lv__printf(rec, ",\"event_off_wrap\":%u,\"event_flags\":%u",
                   (unsigned)lv__le16(ev + LV__PACKED_EVENT_DESC),
                   (unsigned)lv__le16(ev + LV__PACKED_EVENT_FLAGS));
    } else {
        uint16_t flags = 0u, used_event = 0u;
        uint64_t ue_off = LV__SPLIT_RING_HEADER_BYTES + (uint64_t)q->size * LV__SPLIT_AVAIL_ENTRY_BYTES;
        if (lv__gpa_add_ok(q->driver, LV__SPLIT_RING_FLAGS, LV__WIRE_LE16_BYTES)) {
            flags = lv__rd16(rec, q, q->driver + LV__SPLIT_RING_FLAGS);
        } else {
            q->read_failed = 1u;
        }
        if (lv__gpa_add_ok(q->driver, ue_off, LV__SPLIT_EVENT_BYTES)) {
            used_event = lv__rd16(rec, q, q->driver + ue_off);
        } else {
            q->read_failed = 1u;
        }
        lv__printf(rec, ",\"avail_flags\":%u,\"avail_idx\":%u,\"used_event\":%u", (unsigned)flags,
                   (unsigned)q->avail_idx, (unsigned)used_event);
    }
    lv__emit_descs(rec, q, packed);
    if (!packed) {
        unsigned i;
        lv__puts(rec, ",\"avail_ring\":[");
        for (i = 0; i < q->n_avail; ++i) {
            lv__printf(rec, "%s{\"slot\":%u,\"head\":%u}", i ? "," : "", (unsigned)q->avail[i].slot,
                       (unsigned)q->avail[i].head);
        }
        lv__puts(rec, "]");
    }
    lv__emit_dirty(rec, qidx);
    if (packed) {
        lv__emit_used_packed(rec, qidx);
    } else {
        lv__emit_used_split(rec, qidx, split_used_idx, split_used_ok);
    }
    lv__printf(rec, ",\"irq\":%s,\"needs_reset\":%s", irq_fired ? "true" : "false",
               needs_reset ? "true" : "false");
    lv__end_record(rec);

    if (q->read_failed) {
        lv_rec_note(rec, "lv-rec: read_guest failed during end-of-step observation");
    }
    if (q->pk_desync) {
        lv_rec_note(rec, "lv-rec: packed used descriptor observed ahead of avail cursor "
                         "(call lv_rec_queue_begin before consuming descriptors); "
                         "avail cursor resynchronized");
    }

    {
        unsigned i;
        for (i = 0; i < LV_REC_MAX_CHAINS; ++i) {
            if (rec->chains[i].queue == qidx) rec->chains[i].fresh = 0u;
        }
    }
    q->in_step = 0u;
    q->n_descs = q->n_avail = q->n_notes = 0u;
    q->overflow = q->read_failed = q->snap_overflow = q->pk_desync = 0u;
    if (rec->last_queue == (int)qidx) lv__retarget_last_queue(rec);
}

void lv_rec_note_write_q(lv_rec *rec, unsigned qidx, uint64_t gpa, uint64_t len) {
    lv__rec_queue *q;
    if (rec == NULL || qidx >= rec->n_queues || len == 0u) return;
    q = &rec->q[qidx];
    if (q->n_notes > 0u) {
        lv_rec_range *last = &q->notes[q->n_notes - 1u];
        if (UINT64_MAX - last->len >= last->base &&
            last->base + last->len == gpa &&
            UINT64_MAX - len >= gpa) { /* coalesce sequential writes without u64 wrap */
            last->len += len;
            return;
        }
    }
    if (q->n_notes >= LV_REC_MAX_NOTES) {
        q->overflow = 1u;
        return;
    }
    q->notes[q->n_notes].base = gpa;
    q->notes[q->n_notes].len = len;
    q->n_notes++;
}

void lv_rec_note_write(lv_rec *rec, uint64_t gpa, uint64_t len) {
    if (rec == NULL || len == 0u) return;
    if (rec->last_queue < 0) {
        if (!rec->stray_note_reported) {
            rec->stray_note_reported = 1;
            lv_rec_note(rec, "lv-rec: lv_rec_note_write outside any open queue step was "
                             "dropped; use lv_rec_note_write_q");
        }
        return;
    }
    lv_rec_note_write_q(rec, (unsigned)rec->last_queue, gpa, len);
}

/* ---------- lifecycle ---------- */

const char *lv_rec_strerror(int code) {
    switch (code) {
    case LV_REC_OK: return "success";
    case LV_REC_E_ARGS: return "invalid arguments (rec/cfg/transport/read_guest/sink/ram)";
    case LV_REC_E_QUEUES: return "n_queues exceeds LV_REC_MAX_QUEUES (rebuild with a larger value)";
    case LV_REC_E_RAM: return "n_ram exceeds LV_REC_MAX_RAM (rebuild with a larger value)";
    case LV_REC_E_NO_MEMORY: return "out of memory";
    default: return "unknown error";
    }
}

int lv_rec_init(lv_rec *rec, const lv_rec_config *cfg) {
    unsigned i;
    if (rec == NULL || cfg == NULL || cfg->read_guest == NULL) return LV_REC_E_ARGS;
    if (cfg->out == NULL && cfg->write == NULL) return LV_REC_E_ARGS;
    if (cfg->transport != LV_REC_PCI && cfg->transport != LV_REC_MMIO) return LV_REC_E_ARGS;
    if (cfg->n_ram == 0u || cfg->ram == NULL) return LV_REC_E_ARGS;
    if (cfg->n_queues > LV_REC_MAX_QUEUES) return LV_REC_E_QUEUES;
    if (cfg->n_ram > LV_REC_MAX_RAM) return LV_REC_E_RAM;
    memset(rec, 0, sizeof(*rec));
    rec->cfg = *cfg;
    if (cfg->producer != NULL) {
        size_t plen = strlen(cfg->producer);
        if (plen >= sizeof(rec->producer)) plen = sizeof(rec->producer) - 1u;
        memcpy(rec->producer, cfg->producer, plen);
        rec->producer[plen] = '\0';
        rec->has_producer = 1u;
        rec->cfg.producer = rec->producer;
    } else {
        rec->cfg.producer = NULL;
    }
    rec->n_ram = cfg->n_ram;
    for (i = 0; i < rec->n_ram; ++i) rec->ram[i] = cfg->ram[i];
    rec->cfg.ram = rec->ram;
    rec->n_queues = cfg->n_queues;
    for (i = 0; i < rec->n_queues; ++i) {
        rec->q[i].max_size = cfg->queue_max_sizes != NULL ? cfg->queue_max_sizes[i] : 0u;
    }
    rec->cfg.queue_max_sizes = NULL;
    rec->last_queue = -1;
    rec->scratch = (uint8_t *)cfg->scratch;
    rec->scratch_len = cfg->scratch != NULL ? cfg->scratch_len : 0u;
    lv__device_reset(rec);
    return 0;
}

#ifndef LV_REC_NO_MALLOC
lv_rec *lv_rec_open(const lv_rec_config *cfg) {
    lv_rec *rec = (lv_rec *)malloc(sizeof(lv_rec));
    int rc;
    if (rec == NULL) {
        fprintf(stderr, "lv-rec: lv_rec_open: %s\n", lv_rec_strerror(LV_REC_E_NO_MEMORY));
        return NULL;
    }
    rc = lv_rec_init(rec, cfg);
    if (rc != LV_REC_OK) {
        if (rc == LV_REC_E_QUEUES) {
            fprintf(stderr, "lv-rec: lv_rec_open: n_queues=%u exceeds LV_REC_MAX_QUEUES=%u; "
                    "rebuild with -DLV_REC_MAX_QUEUES=%u\n", cfg->n_queues,
                    (unsigned)LV_REC_MAX_QUEUES, cfg->n_queues);
        } else if (rc == LV_REC_E_RAM) {
            fprintf(stderr, "lv-rec: lv_rec_open: n_ram=%u exceeds LV_REC_MAX_RAM=%u; "
                    "rebuild with -DLV_REC_MAX_RAM=%u\n", cfg->n_ram, (unsigned)LV_REC_MAX_RAM,
                    cfg->n_ram);
        } else {
            fprintf(stderr, "lv-rec: lv_rec_open: %s\n", lv_rec_strerror(rc));
        }
        free(rec);
        return NULL;
    }
    rec->owns_self = 1;
    if (rec->scratch == NULL && (cfg->flags & LV_REC_F_NO_DIFF) == 0u) {
        size_t n = cfg->scratch_len != 0u ? cfg->scratch_len : (size_t)LV_REC_DEFAULT_SCRATCH;
        rec->scratch = (uint8_t *)malloc(n);
        if (rec->scratch == NULL) {
            fprintf(stderr, "lv-rec: lv_rec_open: %s\n", lv_rec_strerror(LV_REC_E_NO_MEMORY));
            free(rec);
            return NULL;
        }
        rec->scratch_len = n;
        rec->owns_scratch = 1;
    }
    return rec;
}
#endif

int lv_rec_close(lv_rec *rec) {
    int err;
    if (rec == NULL) return -1;
    lv__header(rec);
    if (rec->cfg.out != NULL) {
        if (fflush(rec->cfg.out) != 0 || ferror(rec->cfg.out) != 0) rec->error = 1;
    }
    err = rec->error;
#ifndef LV_REC_NO_MALLOC
    if (rec->owns_scratch) free(rec->scratch);
    if (rec->owns_self) free(rec);
#endif
    return err ? -1 : 0;
}

#endif /* LV_TRACE_RECORDER_IMPLEMENTATION_DONE */
#endif /* LV_TRACE_RECORDER_IMPLEMENTATION */
