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
 * recorder_scenarios.c -- focused regression scenarios for lv_trace_recorder.h,
 * driven by test_recorder.py. Each scenario writes one trace (queue-only mode
 * unless noted) that the Python side inspects and, where meaningful, audits.
 *
 *   lastq-abort   begin(q0); begin(q1); abort(q1); lv_rec_note_write(...):
 *                 the write belongs to q0's open step, not to aborted q1.
 *   lastq-end     same, but q1 is closed with end instead of abort.
 *   stray-note    lv_rec_note_write with no open step: dropped, and exactly
 *                 one "lv-rec:" note is emitted (even when repeated).
 *   utf8          producer and note strings with valid and invalid UTF-8.
 *   limits        lv_rec_open / lv_rec_init reject n_queues / n_ram above the
 *                 compile-time capacities instead of clamping (prints a
 *                 summary line; no trace).
 *   packed-ffff   packed ring whose buffers use id 0xFFFF (and a second id),
 *                 including one id reused while still in flight.
 *   qreset-gate   PCI queue_reset (common 0x3A) writes: ignored without
 *                 VIRTIO_F_RING_RESET, restart the queue cursors with it.
 *   dev-events    queue_reset_done / suspend_done / resume_done records.
 *
 * Usage: recorder_scenarios <scenario> [-o trace.jsonl]
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LV_TRACE_RECORDER_IMPLEMENTATION
#include "lv_trace_recorder.h"

#define RAM_SIZE 0x20000u
#define F_VERSION_1 (1ull << 32)
#define F_RING_PACKED (1ull << 34)
#define F_RING_RESET (1ull << 40)
#define PK_AVAIL (1u << 7)
#define PK_USED (1u << 15)

static uint8_t ram[RAM_SIZE];

static int guest_read(void *ctx, uint64_t gpa, void *buf, size_t len) {
    (void)ctx;
    if (gpa > RAM_SIZE || len > RAM_SIZE - gpa) return -1;
    memcpy(buf, ram + gpa, len);
    return 0;
}

static void w16(uint64_t a, uint16_t v) {
    ram[a] = (uint8_t)v;
    ram[a + 1u] = (uint8_t)(v >> 8);
}
static void w32(uint64_t a, uint32_t v) {
    w16(a, (uint16_t)v);
    w16(a + 2u, (uint16_t)(v >> 16));
}
static void w64(uint64_t a, uint64_t v) {
    w32(a, (uint32_t)v);
    w32(a + 4u, (uint32_t)(v >> 32));
}

/* Split descriptor + avail entry. */
static void split_desc(uint64_t table, uint16_t idx, uint64_t addr, uint32_t len, uint16_t flags,
                       uint16_t next) {
    uint64_t d = table + 16u * (uint64_t)idx;
    w64(d, addr);
    w32(d + 8u, len);
    w16(d + 12u, flags);
    w16(d + 14u, next);
}
static void split_publish(uint64_t avail, uint16_t qsize, uint16_t *avail_idx, uint16_t head) {
    w16(avail + 4u + 2u * (uint64_t)(*avail_idx % qsize), head);
    (*avail_idx)++;
    w16(avail + 2u, *avail_idx);
}
static void split_used(uint64_t used, uint16_t qsize, uint16_t *used_idx, uint32_t id, uint32_t len) {
    uint64_t e = used + 4u + 8u * (uint64_t)(*used_idx % qsize);
    w32(e, id);
    w32(e + 4u, len);
    (*used_idx)++;
    w16(used + 2u, *used_idx);
}

static void base_cfg(lv_rec_config *cfg, FILE *out, const lv_rec_range *r, const uint16_t *maxs,
                     unsigned nq, uint64_t features) {
    memset(cfg, 0, sizeof(*cfg));
    cfg->transport = LV_REC_PCI;
    cfg->device_features = features;
    cfg->ram = r;
    cfg->n_ram = 1u;
    cfg->queue_max_sizes = maxs;
    cfg->n_queues = nq;
    cfg->read_guest = guest_read;
    cfg->out = out;
    cfg->producer = "recorder-scenarios";
}

/* Two split queues; q0 has one writable 16-byte buffer at 0x9000, q1 nothing. */
static int scenario_lastq(FILE *out, int close_with_end) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[2] = {8u, 8u};
    uint16_t a0 = 0u, u0 = 0u;
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 2u, F_VERSION_1);
    cfg.flags = LV_REC_F_NO_DIFF; /* exact reporting via lv_rec_note_write only */
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_driver_features(rec, F_VERSION_1);
    lv_rec_set_queue(rec, 0, 8u, 0x1000u, 0x2000u, 0x3000u);
    lv_rec_set_queue(rec, 1, 8u, 0x5000u, 0x6000u, 0x7000u);
    split_desc(0x1000u, 0u, 0x9000u, 16u, 2u /* WRITE */, 0u);
    split_publish(0x2000u, 8u, &a0, 0u);

    /* The device services q0 and, meanwhile, peeks at q1 (nothing to pop). */
    lv_rec_queue_begin(rec, 0);
    lv_rec_queue_begin(rec, 1);
    if (close_with_end) {
        lv_rec_queue_end(rec, 1, 0, 0);
    } else {
        lv_rec_queue_abort(rec, 1);
    }
    memset(ram + 0x9000u, 0xAB, 8u);
    lv_rec_note_write(rec, 0x9000u, 8u); /* belongs to q0's still-open step */
    split_used(0x3000u, 8u, &u0, 0u, 8u);
    lv_rec_queue_end(rec, 0, 1, 0);

    /* q1 serviced later: nothing available, nothing written. */
    lv_rec_queue_begin(rec, 1);
    lv_rec_queue_end(rec, 1, 0, 0);
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

static int scenario_stray_note(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    uint16_t a0 = 0u, u0 = 0u;
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1);
    cfg.flags = LV_REC_F_NO_DIFF;
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_driver_features(rec, F_VERSION_1);
    lv_rec_set_queue(rec, 0, 8u, 0x1000u, 0x2000u, 0x3000u);
    split_desc(0x1000u, 0u, 0x9000u, 16u, 2u, 0u);
    split_publish(0x2000u, 8u, &a0, 0u);
    lv_rec_note_write(rec, 0x9000u, 4u); /* before any begin */
    lv_rec_queue_begin(rec, 0);
    lv_rec_note_write(rec, 0x9000u, 8u); /* inside the step: kept */
    split_used(0x3000u, 8u, &u0, 0u, 8u);
    lv_rec_queue_end(rec, 0, 1, 0);
    lv_rec_note_write(rec, 0x9000u, 4u); /* after end: dropped, no second note */
    lv_rec_note_write(rec, 0x9004u, 4u);
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

static int scenario_utf8(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1);
    cfg.producer = "caf\xe9 dev \xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80";
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_note(rec, "overlong \xc0\xaf surrogate \xed\xa0\x80 big \xf4\x90\x80\x80 "
                     "trunc \xe2\x82 end \xff");
    lv_rec_note(rec, "ctl \x01 quote \" backslash \\ del \x7f ok");
    lv_rec_note(rec, "tail \xe2\x82");
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

static int fail_write_cb(void *ctx, const char *data, size_t len) {
    (void)ctx;
    (void)data;
    (void)len;
    return -1;
}

static int scenario_limits(void) {
    static lv_rec storage;
    static uint8_t scratch[64];
    static uint16_t maxs[LV_REC_MAX_QUEUES + 1];
    static lv_rec_range rr[LV_REC_MAX_RAM + 1];
    lv_rec_config cfg;
    lv_rec *rec;
    int rc_q, rc_r, rc_ok, rc_args, rc_nram0, rc_trans, rc_close_cb;
    int setq_bad_ignored, snap_off_ok;
    unsigned i;
    for (i = 0; i < LV_REC_MAX_QUEUES + 1u; ++i) maxs[i] = 8u;
    for (i = 0; i < LV_REC_MAX_RAM + 1u; ++i) {
        rr[i].base = 0x100000u * (uint64_t)i;
        rr[i].len = 0x1000u;
    }
    base_cfg(&cfg, stdout, rr, maxs, LV_REC_MAX_QUEUES + 1u, F_VERSION_1);
    cfg.scratch = scratch;
    cfg.scratch_len = sizeof(scratch);
    rc_q = lv_rec_init(&storage, &cfg);
    rec = lv_rec_open(&cfg);
    if (rec != NULL) {
        printf("FAIL open accepted n_queues=%u\n", cfg.n_queues);
        return 1;
    }
    cfg.n_queues = LV_REC_MAX_QUEUES;
    cfg.n_ram = LV_REC_MAX_RAM + 1u;
    rc_r = lv_rec_init(&storage, &cfg);
    rec = lv_rec_open(&cfg);
    if (rec != NULL) {
        printf("FAIL open accepted n_ram=%u\n", cfg.n_ram);
        return 1;
    }
    cfg.n_ram = 1u;
    cfg.ram = NULL;
    rc_args = lv_rec_init(&storage, &cfg);
    cfg.ram = rr;
    cfg.n_ram = 0u;
    rc_nram0 = lv_rec_init(&storage, &cfg);
    cfg.n_ram = 1u;
    cfg.transport = 99;
    rc_trans = lv_rec_init(&storage, &cfg);
    cfg.transport = LV_REC_PCI;
    cfg.n_ram = LV_REC_MAX_RAM; /* exactly at both limits: accepted */
    rc_ok = lv_rec_init(&storage, &cfg);
    lv_rec_set_queue(&storage, 0, 0u, 0x1000u, 0x2000u, 0x3000u);
    lv_rec_set_queue(&storage, 0, 32769u, 0x1000u, 0x2000u, 0x3000u);
    setq_bad_ignored = (storage.q[0].api_configured == 0u && storage.q[0].size == 8u);
    cfg.out = NULL;
    cfg.write = fail_write_cb;
    if (lv_rec_init(&storage, &cfg) != LV_REC_OK) return 1;
    rc_close_cb = lv_rec_close(&storage);
    snap_off_ok = (sizeof(((lv__rec_seg *)0)->snap_off) == sizeof(size_t));
    printf("init_queues=%d init_ram=%d init_args=%d init_nram0=%d init_trans=%d "
           "init_at_limit=%d setq_bad_ignored=%d close_cb=%d snap_off_ok=%d "
           "max_queues=%u max_ram=%u\n",
           rc_q, rc_r, rc_args, rc_nram0, rc_trans, rc_ok, setq_bad_ignored, rc_close_cb,
           snap_off_ok, (unsigned)LV_REC_MAX_QUEUES, (unsigned)LV_REC_MAX_RAM);
    printf("strerror_queues=%s\n", lv_rec_strerror(rc_q));
    return (rc_q == LV_REC_E_QUEUES && rc_r == LV_REC_E_RAM && rc_args == LV_REC_E_ARGS &&
            rc_nram0 == LV_REC_E_ARGS && rc_trans == LV_REC_E_ARGS && rc_ok == LV_REC_OK &&
            setq_bad_ignored && rc_close_cb == -1 && snap_off_ok) ? 0 : 1;
}

static void pk_desc(uint16_t slot, uint64_t addr, uint32_t len, uint16_t id, uint16_t flags) {
    uint64_t d = 0x1000u + 16u * (uint64_t)slot;
    w64(d, addr);
    w32(d + 8u, len);
    w16(d + 12u, id);
    w16(d + 14u, flags);
}

/*
 * Packed ring, size 8, wrap counter 1 throughout:
 *   step 1: driver exposes buffer 0xFFFF (2 descriptors, slots 0-1); the
 *           device takes nothing yet.
 *   step 2: driver exposes buffer 1 (slot 2); the device completes 0xFFFF
 *           (used descriptor in slot 0, 2 slots) and 1 (slot 2).
 *   step 3: driver reuses id 0xFFFF for a new buffer (slot 3); the device
 *           completes it (slot 3).
 */
static int scenario_packed_ffff(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    uint64_t feats = F_VERSION_1 | F_RING_PACKED;
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, feats);
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_driver_features(rec, feats);
    lv_rec_set_queue(rec, 0, 8u, 0x1000u, 0x2000u, 0x3000u);

    pk_desc(1u, 0x9100u, 16u, 0xFFFFu, PK_AVAIL | 2u);
    pk_desc(0u, 0x9000u, 16u, 0xFFFFu, PK_AVAIL | 2u | 1u);
    lv_rec_queue_begin(rec, 0);
    lv_rec_queue_end(rec, 0, 0, 0);

    pk_desc(2u, 0x9200u, 16u, 1u, PK_AVAIL | 2u);
    lv_rec_queue_begin(rec, 0);
    memset(ram + 0x9000u, 0x11, 4u);
    pk_desc(0u, 0x9000u, 4u, 0xFFFFu, PK_AVAIL | PK_USED | 2u);
    memset(ram + 0x9200u, 0x22, 4u);
    pk_desc(2u, 0x9200u, 4u, 1u, PK_AVAIL | PK_USED | 2u);
    lv_rec_queue_end(rec, 0, 1, 0);

    pk_desc(3u, 0x9300u, 16u, 0xFFFFu, PK_AVAIL | 2u);
    lv_rec_queue_begin(rec, 0);
    memset(ram + 0x9300u, 0x33, 6u);
    pk_desc(3u, 0x9300u, 6u, 0xFFFFu, PK_AVAIL | PK_USED | 2u);
    lv_rec_queue_end(rec, 0, 1, 0);
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* Queue-only split queue with register-shadowed status: a queue_reset write
 * must be ignored unless VIRTIO_F_RING_RESET was negotiated. In each half the
 * driver publishes 2 chains, the device completes them, then the driver
 * writes queue_reset = 1. Without RING_RESET the next begin/end sees nothing
 * new; with it the driver re-initializes the rings and the next step reports
 * both avail slots from index 0 again (cursors restarted). */
static int scenario_qreset_gate(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    lv_rec_config cfg;
    lv_rec *rec;
    int half;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1 | F_RING_RESET);
    cfg.flags = LV_REC_F_NO_DIFF;
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_queue(rec, 0, 8u, 0x1000u, 0x2000u, 0x3000u);
    for (half = 0; half < 2; ++half) {
        uint16_t a0 = 0u, u0 = 0u;
        uint64_t feats = F_VERSION_1 | (half ? F_RING_RESET : 0u);
        memset(ram, 0, 0x4000u);
        /* driver features via the PCI common config (tracked by the recorder) */
        lv_rec_reg_access(rec, 1, 0x14u, 1u, 0u);
        lv_rec_reg_access(rec, 1, 0x14u, 1u, 3u);
        lv_rec_reg_access(rec, 1, 0x08u, 4u, 0u);
        lv_rec_reg_access(rec, 1, 0x0Cu, 4u, (uint32_t)feats);
        lv_rec_reg_access(rec, 1, 0x08u, 4u, 1u);
        lv_rec_reg_access(rec, 1, 0x0Cu, 4u, (uint32_t)(feats >> 32));
        lv_rec_reg_access(rec, 1, 0x14u, 1u, 0x0Bu);
        lv_rec_reg_access(rec, 1, 0x14u, 1u, 0x0Fu);
        split_desc(0x1000u, 0u, 0x9000u, 16u, 2u, 0u);
        split_desc(0x1000u, 1u, 0x9100u, 16u, 2u, 0u);
        split_publish(0x2000u, 8u, &a0, 0u);
        split_publish(0x2000u, 8u, &a0, 1u);
        lv_rec_queue_begin(rec, 0);
        split_used(0x3000u, 8u, &u0, 0u, 0u);
        split_used(0x3000u, 8u, &u0, 1u, 0u);
        lv_rec_queue_end(rec, 0, 0, 0);
        lv_rec_reg_access(rec, 1, 0x16u, 2u, 0u);
        lv_rec_reg_access(rec, 1, 0x3Au, 2u, 1u); /* queue_reset */
        if (half) {
            /* reset honoured: the driver re-initializes the rings from index 0 */
            memset(ram + 0x2000u, 0, 0x2000u);
            a0 = 0u;
            split_publish(0x2000u, 8u, &a0, 0u);
            split_publish(0x2000u, 8u, &a0, 1u);
        }
        lv_rec_queue_begin(rec, 0);
        lv_rec_queue_end(rec, 0, 0, 0);
    }
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

static int scenario_dev_events(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1);
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_queue_reset_done(rec, 0);
    lv_rec_queue_reset_done(rec, 9); /* undeclared queue: ignored (keeps the trace valid) */
    lv_rec_suspend_done(rec, 1);
    lv_rec_resume_done(rec, 0);
    lv_rec_queue_reset_done(NULL, 0); /* NULL recorder: no-op */
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* C-04: packed used descriptor Element Length is reserved unless VIRTQ_DESC_F_WRITE is set. */
static int scenario_packed_write_flag(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    uint64_t feats = F_VERSION_1 | F_RING_PACKED;
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, feats);
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_driver_features(rec, feats);
    lv_rec_set_queue(rec, 0, 8u, 0x1000u, 0x2000u, 0x3000u);

    /* Slot 0: writable buffer (id=0), completed WITH DESC_F_WRITE and len=12. */
    pk_desc(0u, 0x9000u, 16u, 0u, PK_AVAIL | 2u);
    /* Slot 1: read-only buffer (id=1), completed WITHOUT DESC_F_WRITE and garbage len=0xDEAD. */
    pk_desc(1u, 0x9100u, 16u, 1u, PK_AVAIL);
    lv_rec_queue_begin(rec, 0);
    memset(ram + 0x9000u, 0x55, 12u);
    pk_desc(0u, 0x9000u, 12u, 0u, PK_AVAIL | PK_USED | 2u);
    pk_desc(1u, 0x9100u, 0xDEADu, 1u, PK_AVAIL | PK_USED);
    lv_rec_queue_end(rec, 0, 1, 0);
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

typedef struct fault_ctx {
    uint64_t fail_lo;
    uint64_t fail_hi;
    int enabled;
    int synth_high_indirect;
    int saw_zero_read;
} fault_ctx;

static int fault_read_guest(void *ctx, uint64_t gpa, void *buf, size_t len) {
    fault_ctx *f = (fault_ctx *)ctx;
    if (f != NULL) {
        if (f->synth_high_indirect && gpa == 0xFFFFFFFFFFFFFFF0ull && len == 16u) {
            uint8_t d[16];
            memset(d, 0, sizeof(d));
            d[12] = 1u; /* VIRTQ_DESC_F_NEXT */
            d[14] = 1u; /* next = 1 -> addr + 16 wraps u64 to 0! */
            memcpy(buf, d, 16u);
            return 0;
        }
        if (f->synth_high_indirect && gpa == 0u) {
            f->saw_zero_read = 1;
        }
        if (f->enabled && len > 0u) {
            if (gpa < f->fail_hi && gpa + (uint64_t)len > f->fail_lo) return -1;
        }
    }
    return guest_read(NULL, gpa, buf, len);
}

/* C-14 + W4 (lv__diff_seg partial chunks): read_guest failures during lv_rec_queue_end
 * must still emit earlier dirty chunks AND report an lv-rec: degradation note. */
static int scenario_end_read_fail(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    uint16_t a0 = 0u, u0 = 0u;
    fault_ctx fctx = {0u, 0u, 0, 0, 0};
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1);
    cfg.read_guest = fault_read_guest;
    cfg.guest_ctx = &fctx;
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_driver_features(rec, F_VERSION_1);
    lv_rec_set_queue(rec, 0, 8u, 0x1000u, 0x2000u, 0x3000u);

    /* Step 1: 8192-byte buffer at 0x9000 (2 chunks of 4096). Write at 0x900A, then fail
     * reads in chunk 1 [0xA000, 0xB000) during queue_end. */
    split_desc(0x1000u, 0u, 0x9000u, 8192u, 2u, 0u);
    split_publish(0x2000u, 8u, &a0, 0u);
    lv_rec_queue_begin(rec, 0);
    ram[0x900Au] = 0x77u;
    split_used(0x3000u, 8u, &u0, 0u, 11u);
    fctx.fail_lo = 0xA000u;
    fctx.fail_hi = 0xB000u;
    fctx.enabled = 1;
    lv_rec_queue_end(rec, 0, 1, 0);
    fctx.enabled = 0;

    /* Step 2: begin succeeds, then used ring entry read fails during queue_end. */
    split_desc(0x1000u, 1u, 0xC000u, 16u, 2u, 0u);
    split_publish(0x2000u, 8u, &a0, 1u);
    lv_rec_queue_begin(rec, 0);
    split_used(0x3000u, 8u, &u0, 1u, 4u);
    fctx.fail_lo = 0x3004u;
    fctx.fail_hi = 0x3040u;
    fctx.enabled = 1;
    lv_rec_queue_end(rec, 0, 1, 0);
    fctx.enabled = 0;

    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* C-15: packed end-without-begin must emit a resync note and recover on the next step. */
static int scenario_packed_desync(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    uint64_t feats = F_VERSION_1 | F_RING_PACKED;
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, feats);
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_driver_features(rec, feats);
    lv_rec_set_queue(rec, 0, 8u, 0x1000u, 0x2000u, 0x3000u);

    /* Step 1: slot 0 becomes available AND used without calling lv_rec_queue_begin. */
    pk_desc(0u, 0x9000u, 4u, 10u, PK_AVAIL | PK_USED | 2u);
    lv_rec_queue_end(rec, 0, 1, 0);

    /* Step 2: normal begin/end on slot 1 must succeed without wedging pk_avail. */
    pk_desc(1u, 0x9100u, 16u, 11u, PK_AVAIL | 2u);
    lv_rec_queue_begin(rec, 0);
    memset(ram + 0x9100u, 0x42, 6u);
    pk_desc(1u, 0x9100u, 6u, 11u, PK_AVAIL | PK_USED | 2u);
    lv_rec_queue_end(rec, 0, 1, 0);
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* C-17: NULL text / NULL data / len == 0 must be safely ignored. */
static int scenario_null_api(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    static const uint8_t bytes[2] = {0xABu, 0xCDu};
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1);
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_note(rec, NULL);
    lv_rec_note(NULL, "ignored");
    lv_rec_config_change(rec, 0u, NULL, 4u);
    lv_rec_config_change(rec, 0u, bytes, 0u);
    lv_rec_config_change(NULL, 0u, bytes, 2u);
    lv_rec_config_change(rec, 4u, bytes, 2u);
    lv_rec_note(rec, "alive");
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* W1: cfg->producer is copied into lv_rec during open/init, so freeing/overwriting it is safe. */
static int scenario_producer_copy(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    lv_rec_config cfg;
    lv_rec *rec;
    char *heap_prod = (char *)malloc(32u);
    if (heap_prod == NULL) return 2;
    strcpy(heap_prod, "heap-producer-v1");
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1);
    cfg.producer = heap_prod;
    if ((rec = lv_rec_open(&cfg)) == NULL) {
        free(heap_prod);
        return 2;
    }
    memset(heap_prod, 'Z', 31u);
    free(heap_prod);
    lv_rec_note(rec, "after-free");
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* W2 (PCI): reset clears driver_features/status/enabled; post-FEATURES_OK feature writes,
 * invalid queue_size (0, > max_size, 0x10000), and post-enable queue config writes are ignored. */
static int scenario_shadow_pci(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    lv_rec_config cfg;
    lv_rec *rec;
    uint16_t a0 = 0u, u0 = 0u;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1 | F_RING_PACKED);
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;

    /* Bringup 1: negotiate RING_PACKED. */
    lv_rec_reg_access(rec, 1, 0x14u, 1u, 0u);
    lv_rec_reg_access(rec, 1, 0x14u, 1u, 3u);
    lv_rec_reg_access(rec, 1, 0x08u, 4u, 1u);
    lv_rec_reg_access(rec, 1, 0x0Cu, 4u, 0x5u); /* bits 32 | 34 */
    lv_rec_reg_access(rec, 1, 0x14u, 1u, 0x0Bu); /* FEATURES_OK */
    /* Rejected post-FEATURES_OK feature write (attempts to clear bit 34): must be ignored. */
    lv_rec_reg_access(rec, 1, 0x0Cu, 4u, 0x1u);
    lv_rec_reg_access(rec, 1, 0x16u, 2u, 0u);
    lv_rec_reg_access(rec, 1, 0x18u, 2u, 8u);
    /* Rejected queue_size writes: 0, > max_size (16), > 32768 (32769). */
    lv_rec_reg_access(rec, 1, 0x18u, 2u, 0u);
    lv_rec_reg_access(rec, 1, 0x18u, 2u, 16u);
    lv_rec_reg_access(rec, 1, 0x18u, 2u, 32769u);
    lv_rec_reg_access(rec, 1, 0x20u, 4u, 0x1000u);
    lv_rec_reg_access(rec, 1, 0x24u, 4u, 0u);
    lv_rec_reg_access(rec, 1, 0x28u, 4u, 0x2000u);
    lv_rec_reg_access(rec, 1, 0x2Cu, 4u, 0u);
    lv_rec_reg_access(rec, 1, 0x30u, 4u, 0x3000u);
    lv_rec_reg_access(rec, 1, 0x34u, 4u, 0u);
    lv_rec_reg_access(rec, 1, 0x1Cu, 2u, 1u); /* queue_enable = 1 */
    /* Rejected post-enable writes: queue_size and queue_desc must be ignored. */
    lv_rec_reg_access(rec, 1, 0x18u, 2u, 4u);
    lv_rec_reg_access(rec, 1, 0x20u, 4u, 0x7000u);
    lv_rec_reg_access(rec, 1, 0x14u, 1u, 0x0Fu);

    pk_desc(0u, 0x9000u, 16u, 0u, PK_AVAIL | 2u);
    lv_rec_queue_begin(rec, 0);
    memset(ram + 0x9000u, 0x11, 4u);
    pk_desc(0u, 0x9000u, 4u, 0u, PK_AVAIL | PK_USED | 2u);
    lv_rec_queue_end(rec, 0, 1, 0);

    /* Device reset: must clear driver_features, status, and enabled. */
    lv_rec_reg_access(rec, 1, 0x14u, 1u, 0u);
    /* Bringup 2: split queue only (VERSION_1 without RING_PACKED), new ring GPAs. */
    lv_rec_reg_access(rec, 1, 0x14u, 1u, 3u);
    lv_rec_reg_access(rec, 1, 0x08u, 4u, 1u);
    lv_rec_reg_access(rec, 1, 0x0Cu, 4u, 0x1u); /* bit 32 only */
    lv_rec_reg_access(rec, 1, 0x14u, 1u, 0x0Bu);
    lv_rec_reg_access(rec, 1, 0x16u, 2u, 0u);
    lv_rec_reg_access(rec, 1, 0x18u, 2u, 4u);
    lv_rec_reg_access(rec, 1, 0x20u, 4u, 0x4000u);
    lv_rec_reg_access(rec, 1, 0x28u, 4u, 0x5000u);
    lv_rec_reg_access(rec, 1, 0x30u, 4u, 0x6000u);
    lv_rec_reg_access(rec, 1, 0x1Cu, 2u, 1u);
    lv_rec_reg_access(rec, 1, 0x14u, 1u, 0x0Fu);

    split_desc(0x4000u, 0u, 0x9200u, 16u, 2u, 0u);
    split_publish(0x5000u, 4u, &a0, 0u);
    lv_rec_queue_begin(rec, 0);
    memset(ram + 0x9200u, 0x22, 8u);
    split_used(0x6000u, 4u, &u0, 0u, 8u);
    lv_rec_queue_end(rec, 0, 1, 0);
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* W2 (MMIO): invalid QueueNum (0, 0x10000, > max_size) and post-QueueReady writes ignored. */
static int scenario_shadow_mmio(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    lv_rec_config cfg;
    lv_rec *rec;
    uint16_t a0 = 0u, u0 = 0u;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1);
    cfg.transport = LV_REC_MMIO;
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;

    lv_rec_reg_access(rec, 1, 0x070u, 4u, 0u);
    lv_rec_reg_access(rec, 1, 0x070u, 4u, 3u);
    lv_rec_reg_access(rec, 1, 0x024u, 4u, 1u);
    lv_rec_reg_access(rec, 1, 0x020u, 4u, 1u);
    lv_rec_reg_access(rec, 1, 0x070u, 4u, 0x0Bu);
    lv_rec_reg_access(rec, 1, 0x030u, 4u, 0u);
    lv_rec_reg_access(rec, 1, 0x038u, 4u, 4u);       /* valid QueueNum = 4 */
    lv_rec_reg_access(rec, 1, 0x038u, 4u, 0u);       /* rejected */
    lv_rec_reg_access(rec, 1, 0x038u, 4u, 0x10000u); /* rejected (no u16 truncation!) */
    lv_rec_reg_access(rec, 1, 0x038u, 4u, 99u);      /* rejected (> max_size) */
    lv_rec_reg_access(rec, 1, 0x080u, 4u, 0x1000u);
    lv_rec_reg_access(rec, 1, 0x090u, 4u, 0x2000u);
    lv_rec_reg_access(rec, 1, 0x0A0u, 4u, 0x3000u);
    lv_rec_reg_access(rec, 1, 0x044u, 4u, 1u);       /* QueueReady = 1 */
    /* Rejected post-ready writes. */
    lv_rec_reg_access(rec, 1, 0x038u, 4u, 8u);
    lv_rec_reg_access(rec, 1, 0x080u, 4u, 0x8000u);
    lv_rec_reg_access(rec, 1, 0x070u, 4u, 0x0Fu);

    split_desc(0x1000u, 0u, 0x9000u, 16u, 2u, 0u);
    split_publish(0x2000u, 4u, &a0, 0u);
    lv_rec_queue_begin(rec, 0);
    memset(ram + 0x9000u, 0x33, 5u);
    split_used(0x3000u, 4u, &u0, 0u, 5u);
    lv_rec_queue_end(rec, 0, 1, 0);
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* W4: u64 coalescing wraparound, indirect GPA wraparound, indirect idx >= 32768 cap,
 * indirect > LV_REC_MAX_INDIRECT overflow, split avail->idx read failure, and packed
 * scanned + slots >= q->size guard. */
static int scenario_wrap_and_indirect(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[2] = {8u, 4u};
    uint16_t a0 = 0u, u0 = 0u;
    fault_ctx fctx = {0u, 0u, 0, 0, 0};
    lv_rec_config cfg;
    lv_rec *rec;
    unsigned i;
    base_cfg(&cfg, out, &r, maxs, 2u, F_VERSION_1 | (1ull << 28));
    cfg.read_guest = fault_read_guest;
    cfg.guest_ctx = &fctx;
    cfg.flags = LV_REC_F_NO_DIFF;
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_driver_features(rec, F_VERSION_1 | (1ull << 28));
    lv_rec_set_queue(rec, 0, 8u, 0x1000u, 0x2000u, 0x3000u);

    /* Step 1: note_write_q coalescing wraparound guard + normal split desc. */
    split_desc(0x1000u, 0u, 0x9000u, 16u, 2u, 0u);
    split_publish(0x2000u, 8u, &a0, 0u);
    lv_rec_queue_begin(rec, 0);
    lv_rec_note_write_q(rec, 0, 0xFFFFFFFFFFFFFFF0ull, 0x20u);
    lv_rec_note_write_q(rec, 0, 0x10ull, 0x8u);
    split_used(0x3000u, 8u, &u0, 0u, 0u);
    lv_rec_queue_end(rec, 0, 0, 0);

    /* Step 2: avail->idx read fails -> must not clobber avail_idx to 0. */
    fctx.fail_lo = 0x2002u;
    fctx.fail_hi = 0x2004u;
    fctx.enabled = 1;
    lv_rec_queue_begin(rec, 0);
    lv_rec_queue_end(rec, 0, 0, 0);
    fctx.enabled = 0;

    /* Step 3: split indirect with icur == 32768 (must cap & flag overflow, never emit 32768). */
    split_desc(0xA000u, 0u, 0x9000u, 16u, 1u | 2u /* NEXT|WRITE */, 32768u);
    split_desc(0x1000u, 1u, 0xA000u, 32770u * 16u, 4u /* INDIRECT */, 0u);
    split_publish(0x2000u, 8u, &a0, 1u);
    lv_rec_queue_begin(rec, 0);
    split_used(0x3000u, 8u, &u0, 1u, 0u);
    lv_rec_queue_end(rec, 0, 0, 0);

    /* Step 4: split indirect table with addr = 0xFFFFFFFFFFFFFFF0, len = 32 (next=1 wraps). */
    fctx.synth_high_indirect = 1;
    fctx.saw_zero_read = 0;
    split_desc(0x1000u, 2u, 0xFFFFFFFFFFFFFFF0ull, 32u, 4u /* INDIRECT */, 0u);
    split_publish(0x2000u, 8u, &a0, 2u);
    lv_rec_queue_begin(rec, 0);
    split_used(0x3000u, 8u, &u0, 2u, 0u);
    lv_rec_queue_end(rec, 0, 0, 0);
    fctx.synth_high_indirect = 0;
    if (fctx.saw_zero_read) {
        lv_rec_note(rec, "BUG: wrapped indirect read reached gpa 0");
    }

    /* Step 5: split indirect chain exceeding LV_REC_MAX_INDIRECT (1025 entries at 0x10000). */
    for (i = 0; i < LV_REC_MAX_INDIRECT + 1u; ++i) {
        uint16_t fl = (uint16_t)(2u | (i < LV_REC_MAX_INDIRECT ? 1u : 0u));
        split_desc(0x10000u, (uint16_t)i, 0x9000u, 16u, fl, (uint16_t)(i + 1u));
    }
    split_desc(0x1000u, 3u, 0x10000u, (LV_REC_MAX_INDIRECT + 1u) * 16u, 4u /* INDIRECT */, 0u);
    split_publish(0x2000u, 8u, &a0, 3u);
    lv_rec_queue_begin(rec, 0);
    split_used(0x3000u, 8u, &u0, 3u, 0u);
    lv_rec_queue_end(rec, 0, 0, 0);

    return lv_rec_close(rec) == 0 ? 0 : 1;
}

/* W4: packed chain loop guard (scanned + slots >= q->size). */
static int scenario_packed_loop_guard(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {4u};
    uint64_t feats = F_VERSION_1 | F_RING_PACKED;
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, feats);
    cfg.flags = LV_REC_F_NO_DIFF;
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;
    lv_rec_set_driver_features(rec, feats);
    lv_rec_set_queue(rec, 0, 4u, 0x1000u, 0x2000u, 0x3000u);

    /* Chain 1 occupies slots 0..1 (scanned becomes 2). Chain 2 starts at slot 2 with NEXT
     * set on slots 2, 3, 0, 1: inner loop must stop when scanned + slots == 4 (total 4 descs). */
    pk_desc(0u, 0x9000u, 16u, 0u, PK_AVAIL | 1u /* NEXT */);
    pk_desc(1u, 0x9100u, 16u, 0u, PK_AVAIL | 2u);
    pk_desc(2u, 0x9200u, 16u, 1u, PK_AVAIL | 1u /* NEXT */);
    pk_desc(3u, 0x9300u, 16u, 1u, PK_AVAIL | 1u /* NEXT */);
    lv_rec_queue_begin(rec, 0);
    lv_rec_queue_end(rec, 0, 0, 0);
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

static int scenario_oom_and_ferror(void) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    lv_rec_config cfg;
    lv_rec *rec;
    FILE *ro;
    int rc_ro = 0;
    /* 1. lv_rec_open with impossible scratch size must fail cleanly (return NULL, no leak). */
    base_cfg(&cfg, stdout, &r, maxs, 1u, F_VERSION_1);
    cfg.scratch_len = (size_t)-1;
    rec = lv_rec_open(&cfg);
    if (rec != NULL) {
        lv_rec_close(rec);
        printf("FAIL open accepted impossible scratch\n");
        return 1;
    }
    /* 2. Writing to a read-only FILE* must set error and make lv_rec_close return -1. */
    ro = fopen("/dev/null", "r");
    if (ro != NULL) {
        base_cfg(&cfg, ro, &r, maxs, 1u, F_VERSION_1);
        cfg.flags = LV_REC_F_NO_DIFF | LV_REC_F_FLUSH_EACH;
        rec = lv_rec_open(&cfg);
        if (rec == NULL) {
            fclose(ro);
            return 1;
        }
        lv_rec_note(rec, "should-fail");
        rc_ro = lv_rec_close(rec);
        fclose(ro);
    } else {
        rc_ro = -1;
    }
    printf("oom_null=1 ro_close=%d\n", rc_ro);
    return rc_ro == -1 ? 0 : 1;
}

/* Regression: mask register values to the access width (e.g. MMIO SHMLenLow
 * returning (uint64_t)-1 on a 4-byte read must emit 0xffffffff, not u64 max). */
static int scenario_reg_width_mask(FILE *out) {
    lv_rec_range r = {0u, RAM_SIZE};
    uint16_t maxs[1] = {8u};
    lv_rec_config cfg;
    lv_rec *rec;
    base_cfg(&cfg, out, &r, maxs, 1u, F_VERSION_1);
    cfg.transport = LV_REC_MMIO;
    if ((rec = lv_rec_open(&cfg)) == NULL) return 2;

    lv_rec_reg_access(rec, 1, 0x070u, 4u, 0u);
    lv_rec_reg_access(rec, 1, 0x0ACu, 4u, 0u);                  /* SHMSel = 0 */
    lv_rec_reg_access(rec, 0, 0x0B0u, 4u, (uint64_t)-1);        /* SHMLenLow -> 0xffffffff */
    lv_rec_reg_access(rec, 0, 0x0B4u, 4u, (uint64_t)-1);        /* SHMLenHigh -> 0xffffffff */
    lv_rec_reg_access(rec, 0, 0x100u, 1u, 0xDEADBEEF000000A5ull); /* 1B config read -> 0xa5 */
    lv_rec_reg_access(rec, 0, 0x102u, 2u, 0xDEADBEEF00001234ull); /* 2B config read -> 0x1234 */
    return lv_rec_close(rec) == 0 ? 0 : 1;
}

int main(int argc, char **argv) {
    const char *name = argc > 1 ? argv[1] : "";
    const char *out_path = NULL;
    FILE *out = NULL;
    int rc, a;
    for (a = 2; a < argc; ++a) {
        if (strcmp(argv[a], "-o") == 0 && a + 1 < argc) {
            out_path = argv[++a];
        } else {
            fprintf(stderr, "usage: %s <scenario> [-o trace.jsonl]\n", argv[0]);
            return 2;
        }
    }
    if (strcmp(name, "limits") == 0) return scenario_limits();
    if (strcmp(name, "oom-ferror") == 0) return scenario_oom_and_ferror();
    if (out_path == NULL || (out = fopen(out_path, "w")) == NULL) {
        fprintf(stderr, "usage: %s <scenario> -o trace.jsonl\n", argv[0]);
        return 2;
    }
    if (strcmp(name, "lastq-abort") == 0) {
        rc = scenario_lastq(out, 0);
    } else if (strcmp(name, "lastq-end") == 0) {
        rc = scenario_lastq(out, 1);
    } else if (strcmp(name, "stray-note") == 0) {
        rc = scenario_stray_note(out);
    } else if (strcmp(name, "utf8") == 0) {
        rc = scenario_utf8(out);
    } else if (strcmp(name, "packed-ffff") == 0) {
        rc = scenario_packed_ffff(out);
    } else if (strcmp(name, "qreset-gate") == 0) {
        rc = scenario_qreset_gate(out);
    } else if (strcmp(name, "dev-events") == 0) {
        rc = scenario_dev_events(out);
    } else if (strcmp(name, "packed-write-flag") == 0) {
        rc = scenario_packed_write_flag(out);
    } else if (strcmp(name, "end-read-fail") == 0) {
        rc = scenario_end_read_fail(out);
    } else if (strcmp(name, "packed-desync") == 0) {
        rc = scenario_packed_desync(out);
    } else if (strcmp(name, "null-api") == 0) {
        rc = scenario_null_api(out);
    } else if (strcmp(name, "producer-copy") == 0) {
        rc = scenario_producer_copy(out);
    } else if (strcmp(name, "shadow-pci") == 0) {
        rc = scenario_shadow_pci(out);
    } else if (strcmp(name, "shadow-mmio") == 0) {
        rc = scenario_shadow_mmio(out);
    } else if (strcmp(name, "wrap-and-indirect") == 0) {
        rc = scenario_wrap_and_indirect(out);
    } else if (strcmp(name, "packed-loop-guard") == 0) {
        rc = scenario_packed_loop_guard(out);
    } else if (strcmp(name, "reg-width-mask") == 0) {
        rc = scenario_reg_width_mask(out);
    } else {
        fprintf(stderr, "unknown scenario '%s'\n", name);
        rc = 2;
    }
    fclose(out);
    return rc;
}
