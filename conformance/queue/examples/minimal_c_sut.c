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
 * Minimal Split-only (OASIS VIRTIO 1.4 §2.7) device adapter for the queue
 * conformance runner, written from scratch as a template for a real device.
 * It supports VERSION_1, EVENT_IDX and IN_ORDER, but neither Packed rings nor
 * indirect descriptors, so the run filters those vectors out (`[SKIP]`).
 *
 *   cc -std=c99 -O2 -Wall -Wextra -Werror -pedantic -Wshadow -Wconversion \
 *      -DVQ_CONF_LIBRARY_ONLY -I conformance/queue/c \
 *      conformance/queue/examples/minimal_c_sut.c \
 *      conformance/queue/c/conformance_runner.c -o minimal_c_sut
 *   ./minimal_c_sut conformance/queue/vectors
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "conformance_runner.h"

#define DESC_F_NEXT 1u
#define DESC_F_WRITE 2u
#define DESC_F_INDIRECT 4u
#define AVAIL_F_NO_INTERRUPT 1u

typedef struct dev {
    uint8_t *ram; /* flat guest RAM; a real device translates GPAs instead */
    uint32_t ram_size;
    vq_conf_queue_cfg q;
    int configured, broken;
    uint16_t last_avail; /* next avail->ring[] entry to pop */
    uint16_t used_idx;   /* value last written to used->idx */
    uint8_t counter;     /* device-defined response bytes */
} dev;

static uint16_t ld16(const dev *d, uint64_t gpa) {
    const uint8_t *p = d->ram + (size_t)gpa;
    return (uint16_t)(p[0] | (p[1] << 8));
}
static uint32_t ld32(const dev *d, uint64_t gpa) {
    return (uint32_t)ld16(d, gpa) | ((uint32_t)ld16(d, gpa + 2u) << 16);
}
static void st16(dev *d, uint64_t gpa, uint16_t v) {
    d->ram[gpa] = (uint8_t)v;
    d->ram[gpa + 1u] = (uint8_t)(v >> 8);
}
static void st32(dev *d, uint64_t gpa, uint32_t v) {
    st16(d, gpa, (uint16_t)v);
    st16(d, gpa + 2u, (uint16_t)(v >> 16));
}
/* Overflow-safe: is [gpa, gpa + len) inside guest RAM? */
static int in_ram(const dev *d, uint64_t gpa, uint64_t len) {
    return gpa <= d->ram_size && len <= d->ram_size - gpa;
}

static int dev_create(void *user_ctx, uint32_t ram_size, void **out) {
    dev *d = calloc(1, sizeof(*d));
    (void)user_ctx;
    if (d == NULL || (d->ram = calloc(ram_size ? ram_size : 1u, 1)) == NULL) {
        free(d);
        return -1;
    }
    d->ram_size = ram_size;
    *out = d;
    return 0;
}

static void dev_destroy(void *h) {
    dev *d = h;
    if (d != NULL) free(d->ram);
    free(d);
}

/* Queue enable after feature negotiation: refuse what the device lacks. */
static int dev_init_queue(void *h, const vq_conf_queue_cfg *cfg) {
    dev *d = h;
    if (cfg == NULL || cfg->queue_size == 0u || cfg->queue_size > 32768u)
        return -1;
    if (cfg->is_packed || (cfg->features & (VQ_CONF_F_RING_PACKED | VQ_CONF_F_INDIRECT_DESC)))
        return -2;
    d->q = *cfg;
    d->configured = 1;
    d->broken = 0;
    d->last_avail = d->used_idx = 0;
    return 0;
}

/* Device reset (§2.4): drop all queue state; guest RAM is untouched. */
static int dev_reset(void *h) {
    dev *d = h;
    d->configured = d->broken = 0;
    d->last_avail = d->used_idx = 0;
    return 0;
}

static int dev_write(void *h, uint64_t gpa, const uint8_t *src, size_t len) {
    dev *d = h;
    if (!in_ram(d, gpa, len)) return -1;
    if (len) memcpy(d->ram + gpa, src, len);
    return 0;
}

static int dev_read(void *h, uint64_t gpa, uint8_t *dst, size_t len) {
    const dev *d = h;
    if (!in_ram(d, gpa, len)) return -1;
    if (len) memcpy(dst, d->ram + gpa, len);
    return 0;
}

/*
 * Walks the direct chain at `head`. Pass 1 (`fill == 0`) only validates, so a
 * malformed chain is rejected before the device touches guest RAM; pass 2
 * fills every writable buffer and returns the byte count in `*written`.
 */
static int walk_chain(dev *d, uint16_t head, int fill, uint32_t *written) {
    uint16_t cur = head, hops;
    int seen_write = 0;
    *written = 0;
    for (hops = 0; hops < d->q.queue_size; hops++) {
        uint64_t dp = d->q.desc_gpa + 16u * (uint64_t)cur;
        uint64_t addr = (uint64_t)ld32(d, dp) | ((uint64_t)ld32(d, dp + 4u) << 32);
        uint32_t len = ld32(d, dp + 8u), i;
        uint16_t flags = ld16(d, dp + 12u), next = ld16(d, dp + 14u);
        if ((flags & DESC_F_INDIRECT) || !in_ram(d, addr, len)) return -1;
        if (flags & DESC_F_WRITE) {
            seen_write = 1;
            if (len > UINT32_MAX - *written) return -1; /* used.len overflow */
            for (i = 0; fill && i < len; i++) d->ram[addr + i] = d->counter++;
            *written += len;
        } else if (seen_write) {
            return -1; /* readable after writable (§2.7.4.2) */
        }
        /* A real device would parse readable request bytes here. */
        if (!(flags & DESC_F_NEXT)) return 0;
        if (next >= d->q.queue_size) return -1;
        cur = next;
    }
    return -1; /* longer than queue_size: a loop */
}

/* Notification: pop every avail entry, complete it, then decide the IRQ. */
static int dev_kick(void *h, uint32_t split_offset, vq_conf_kick_result *r) {
    dev *d = h;
    uint16_t qs = d->q.queue_size, old_used = d->used_idx, avail_idx;
    uint64_t avail = d->q.driver_gpa, used = d->q.device_gpa;
    int event_idx = (d->q.features & VQ_CONF_F_EVENT_IDX) != 0;
    (void)split_offset;
    if (!d->configured) return -1;
    avail_idx = ld16(d, avail + 2u);
    if (d->broken || (uint16_t)(avail_idx - d->last_avail) > qs) goto broken;
    while (d->last_avail != avail_idx) {
        uint16_t head = ld16(d, avail + 4u + 2u * (uint64_t)(d->last_avail % qs));
        uint64_t ue = used + 4u + 8u * (uint64_t)(d->used_idx % qs);
        uint32_t len;
        if (head >= qs || walk_chain(d, head, 0, &len) != 0) goto broken;
        if (walk_chain(d, head, 1, &len) != 0) goto broken;
        d->last_avail++;
        st32(d, ue, head); /* used elem first, then publish used->idx */
        st32(d, ue + 4u, len);
        st16(d, used + 2u, ++d->used_idx);
        if (r->num_completions < VQ_CONF_MAX_COMPLETIONS_PER_STEP) {
            r->completions[r->num_completions].id = head;
            r->completions[r->num_completions++].len = len;
        }
    }
    if (event_idx) st16(d, used + 4u + 8u * (uint64_t)qs, d->last_avail); /* avail_event */
    if (d->used_idx != old_used) {
        if (event_idx) { /* vring_need_event(used_event, new, old) */
            uint16_t ev = ld16(d, avail + 4u + 2u * (uint64_t)qs);
            r->irq_fired = (uint16_t)(d->used_idx - ev - 1u) < (uint16_t)(d->used_idx - old_used);
        } else {
            r->irq_fired = !(ld16(d, avail) & AVAIL_F_NO_INTERRUPT);
        }
    }
    r->final_used_idx = d->used_idx;
    return 0;
broken: /* DEVICE_NEEDS_RESET: a real device sets the status bit + config IRQ */
    d->broken = 1;
    r->needs_reset = 1;
    r->final_used_idx = d->used_idx;
    return 0;
}

int main(int argc, char **argv) {
    static const vq_conf_sut_ops ops = {"minimal-split-sut", dev_create, dev_init_queue,
                                        dev_reset, dev_write, dev_read, dev_kick, dev_destroy};
    vq_conf_run_opts opts = VQ_CONF_RUN_OPTS_INIT;
    vq_conf_summary s;
    int rc;
    if (argc != 2) {
        fprintf(stderr, "usage: %s <vectors-dir-or-suite.json>\n", argv[0]);
        return 2;
    }
    if (vq_conf_abi_version() != VQ_CONF_ABI_VERSION) {
        fprintf(stderr, "ABI mismatch: runner %d, header %d\n", vq_conf_abi_version(),
                VQ_CONF_ABI_VERSION);
        return 2;
    }
    opts.check_flags = VQ_CONF_CHECK_STRUCTURAL_ONLY | VQ_CONF_RUN_CONTINUE_ON_ERROR;
    opts.supported_features = VQ_CONF_F_VERSION_1 | VQ_CONF_F_EVENT_IDX | VQ_CONF_F_IN_ORDER;
    rc = vq_conf_run_directory(&ops, NULL, argv[1], &opts, &s);
    printf("suites_checked=%u vectors_checked=%u vectors_skipped=%u vectors_failed=%u "
           "steps_checked=%u negative_selftests_passed=%u\n",
           (unsigned)s.suites_checked, (unsigned)s.vectors_checked, (unsigned)s.vectors_skipped,
           (unsigned)s.vectors_failed, (unsigned)s.steps_checked,
           (unsigned)s.negative_selftests_passed);
    return rc == 0 && s.vectors_failed == 0 ? 0 : 1;
}
