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
 * recorder_selftest.c -- stress program for lv_trace_recorder.h, driven by
 * test_recorder.py. Built with tiny capacities and LV_REC_NO_MALLOC so the
 * pool compaction and caller-storage paths run constantly.
 *
 * A synthetic split queue (size 4) in queue-only mode (lv_rec_set_queue, no
 * register accesses). The driver keeps two single-descriptor writable
 * buffers (8 bytes) outstanding, rotating heads 0..3. In step i the device
 * fills the oldest unfilled buffer with 7 pattern bytes plus one byte equal
 * to what is already there (a same-value write), and completes the buffer it
 * filled in step i-1 (buffers stay in flight across a step boundary).
 *
 * Expected trace, step i: used = [buffer filled in step i-1, len 8] (none at
 * i = 0), dirty = [buffer filled in step i] with len 7 (diff mode: the
 * same-value byte is invisible) or len 8 (notes mode: exact).
 *
 * --scratch N limits the snapshot scratch to N bytes (<= 24) to exercise the
 * "snapshot capacity exceeded" note path.
 *
 * --abort makes the device peek before every step: lv_rec_queue_begin, pop
 * nothing, lv_rec_queue_abort. The peek sees the newly available chains but
 * must emit no record and leave them pending, so the trace is byte-identical
 * to the run without --abort. It also calls lv_rec_queue_abort with no open
 * step and with an out-of-range queue index (both no-ops).
 *
 * Usage: recorder_selftest [--notes] [--abort] [--steps N] [--scratch N] -o trace.jsonl
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LV_REC_NO_MALLOC
#define LV_REC_MAX_QUEUES 1
#define LV_REC_MAX_CHAINS 4
#define LV_REC_MAX_SEGS 8
#define LV_REC_MAX_STEP_DESCS 8
#define LV_REC_MAX_STEP_AVAIL 8
#define LV_TRACE_RECORDER_IMPLEMENTATION
#include "lv_trace_recorder.h"

#define RAM_SIZE 0x10000u
#define QSIZE 4u
#define DESC 0x1000u
#define AVAIL 0x2000u
#define USED 0x3000u
#define DATA 0x4000u
#define BUFLEN 8u

static uint8_t ram[RAM_SIZE];
static lv_rec rec_storage;
static uint8_t scratch[3u * BUFLEN]; /* fewer bytes than chains*buffer: forces compaction */

static int guest_read(void *ctx, uint64_t gpa, void *buf, size_t len) {
    (void)ctx;
    if (gpa > RAM_SIZE || len > RAM_SIZE - gpa) return -1;
    memcpy(buf, ram + gpa, len);
    return 0;
}

static void w16(uint64_t a, uint16_t v) {
    ram[a] = (uint8_t)v;
    ram[a + 1] = (uint8_t)(v >> 8);
}
static void w32(uint64_t a, uint32_t v) {
    w16(a, (uint16_t)v);
    w16(a + 2, (uint16_t)(v >> 16));
}
static void w64(uint64_t a, uint64_t v) {
    w32(a, (uint32_t)v);
    w32(a + 4, (uint32_t)(v >> 32));
}
static uint16_t r16(uint64_t a) { return (uint16_t)(ram[a] | (ram[a + 1] << 8)); }

static uint16_t avail_idx;
static uint16_t free_heads[QSIZE];
static unsigned n_free;

static void post(uint16_t head) {
    uint64_t buf = DATA + (uint64_t)head * 16u;
    memset(ram + buf, 0, BUFLEN);
    w64(DESC + head * 16u, buf);
    w32(DESC + head * 16u + 8u, BUFLEN);
    w16(DESC + head * 16u + 12u, 2u); /* WRITE */
    w16(DESC + head * 16u + 14u, 0u);
    w16(AVAIL + 4u + 2u * (avail_idx % QSIZE), head);
    avail_idx++;
    w16(AVAIL + 2u, avail_idx);
}

static uint16_t pop_free(void) {
    uint16_t h = free_heads[0];
    memmove(free_heads, free_heads + 1, (n_free - 1u) * sizeof(free_heads[0]));
    n_free--;
    return h;
}

int main(int argc, char **argv) {
    const char *out_path = NULL;
    unsigned long steps = 64u, i, scratch_len = sizeof(scratch);
    int notes = 0;
    int peek_abort = 0;
    FILE *out;
    lv_rec_config cfg;
    lv_rec *rec = &rec_storage;
    lv_rec_range ram_range = {0u, RAM_SIZE};
    uint16_t qmax = QSIZE;
    uint16_t next_avail = 0u, used_idx = 0u;
    int have_filled = 0;
    uint16_t filled_head = 0u;
    int a;

    for (a = 1; a < argc; ++a) {
        if (strcmp(argv[a], "--notes") == 0) {
            notes = 1;
        } else if (strcmp(argv[a], "--abort") == 0) {
            peek_abort = 1;
        } else if (strcmp(argv[a], "--steps") == 0 && a + 1 < argc) {
            steps = strtoul(argv[++a], NULL, 10);
        } else if (strcmp(argv[a], "--scratch") == 0 && a + 1 < argc) {
            scratch_len = strtoul(argv[++a], NULL, 10);
            if (scratch_len > sizeof(scratch)) scratch_len = sizeof(scratch);
        } else if (strcmp(argv[a], "-o") == 0 && a + 1 < argc) {
            out_path = argv[++a];
        } else {
            fprintf(stderr, "usage: %s [--notes] [--abort] [--steps N] [--scratch N] "
                    "-o trace.jsonl\n", argv[0]);
            return 2;
        }
    }
    if (out_path == NULL || (out = fopen(out_path, "w")) == NULL) return 2;

    memset(&cfg, 0, sizeof(cfg));
    cfg.transport = LV_REC_PCI;
    cfg.device_features = 1ull << 32;
    cfg.ram = &ram_range;
    cfg.n_ram = 1;
    cfg.queue_max_sizes = &qmax;
    cfg.n_queues = 1;
    cfg.read_guest = guest_read;
    cfg.out = out;
    cfg.producer = "recorder-selftest";
    cfg.flags = notes ? LV_REC_F_NO_DIFF : 0u;
    cfg.scratch = scratch;
    cfg.scratch_len = scratch_len;
    if (lv_rec_init(rec, &cfg) != 0) return 2;
    lv_rec_set_driver_features(rec, 1ull << 32);
    lv_rec_set_queue(rec, 0, QSIZE, DESC, AVAIL, USED);

    for (n_free = 0; n_free < QSIZE; ++n_free) free_heads[n_free] = (uint16_t)n_free;
    post(pop_free());
    post(pop_free());

    for (i = 0; i < steps; ++i) {
        int completed = 0;
        if (peek_abort) {
            lv_rec_queue_abort(rec, 0);   /* no open step: no-op */
            lv_rec_queue_abort(rec, 7);   /* out-of-range queue: no-op */
            /* Lazy device: look at the queue, decide not to pop anything. */
            lv_rec_queue_begin(rec, 0);
            lv_rec_queue_abort(rec, 0);
        }
        lv_rec_queue_begin(rec, 0);
        /* complete the buffer filled in the previous step */
        if (have_filled) {
            uint16_t slot = (uint16_t)(used_idx % QSIZE);
            w32(USED + 4u + 8u * slot, filled_head);
            w32(USED + 8u + 8u * slot, BUFLEN);
            used_idx++;
            w16(USED + 2u, used_idx);
            completed = 1;
        }
        /* fill the next available buffer, keep it in flight */
        if (next_avail != r16(AVAIL + 2u)) {
            uint16_t head = r16(AVAIL + 4u + 2u * (next_avail % QSIZE));
            uint64_t buf = DATA + (uint64_t)head * 16u;
            unsigned k;
            next_avail++;
            for (k = 0; k < BUFLEN - 1u; ++k) ram[buf + k] = (uint8_t)(0x41u + ((i + k) % 26u));
            ram[buf + BUFLEN - 1u] = ram[buf + BUFLEN - 1u]; /* same-value write */
            if (notes) lv_rec_note_write(rec, buf, BUFLEN);
            filled_head = head;
            have_filled = 1;
        }
        lv_rec_queue_end(rec, 0, completed, 0);
        if (completed) {
            /* driver reclaims the completed head and posts the next free one */
            free_heads[n_free++] = r16(USED + 4u + 8u * (uint16_t)((used_idx - 1u) % QSIZE));
            post(pop_free());
        }
    }
    if (lv_rec_close(rec) != 0) return 1;
    fclose(out);
    return 0;
}
