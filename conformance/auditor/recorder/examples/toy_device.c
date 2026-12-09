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
 * toy_device.c -- a minimal, fully synthetic VIRTIO device ("case-flip
 * device") with one virtqueue (split or packed) behind a PCI
 * common-configuration or virtio-mmio register handler, plus a tiny simulated driver that brings it up and
 * submits a few requests.
 *
 * For every available chain the device reads the device-readable bytes,
 * flips the ASCII case of each byte (XOR 0x20), writes the result into the
 * device-writable buffers (up to their capacity), and reports
 * used.len = bytes written.
 *
 * The lv-trace-v1 instrumentation is the lines tagged lv-rec in a trailing
 * comment: grep -n "lv-rec" toy_device.c
 *
 * Build:  cc -std=c99 -Wall -Werror -I conformance/auditor/recorder \
 *            conformance/auditor/recorder/examples/toy_device.c -o toy_device
 * Run:    ./toy_device -o trace.jsonl            (conformant)
 *         ./toy_device --bug -o bad.jsonl        (over-reports used.len)
 *         ./toy_device --bug=readonly-write ...  (writes into a driver-readable buffer)
 *         ./toy_device --packed ...              (VIRTIO_F_RING_PACKED instead of split)
 *         ./toy_device --mmio ...                (virtio-mmio instead of PCI)
 *         ./toy_device --lazy ...                (ignores the 1st and 3rd kick and
 *                                                 services those buffers later;
 *                                                 uses lv_rec_queue_abort)
 *         ./toy_device --ring-reset ...          (VIRTIO_F_RING_RESET: after the
 *                                                 5 rounds the driver resets the
 *                                                 queue, re-enables it, and runs
 *                                                 the 5 rounds again)
 *         ./toy_device --suspend ...             (VIRTIO_F_SUSPEND: after the 5
 *                                                 rounds the driver suspends and
 *                                                 resumes the device, then runs
 *                                                 the 5 rounds again)
 *
 * Optional device events (queue reset / suspend / resume completion) are
 * tagged "lv-rec: optional".
 *
 * The bug modes only mutate this toy device; they exist to show what the
 * auditor reports.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LV_TRACE_RECORDER_IMPLEMENTATION /* lv-rec */
#include "lv_trace_recorder.h"           /* lv-rec */

/* ------------------------------------------------------------------ */
/* Synthetic guest RAM                                                 */
/* ------------------------------------------------------------------ */

#define RAM_SIZE 0x100000u
static uint8_t ram[RAM_SIZE];

/* The device's own DMA helpers; guest_read doubles as the recorder callback. */
static int guest_read(void *ctx, uint64_t gpa, void *buf, size_t len) {
    (void)ctx;
    if (gpa > RAM_SIZE || len > RAM_SIZE - gpa) return -1;
    memcpy(buf, ram + gpa, len);
    return 0;
}

static int guest_write(uint64_t gpa, const void *buf, size_t len) {
    if (gpa > RAM_SIZE || len > RAM_SIZE - gpa) return -1;
    memcpy(ram + gpa, buf, len);
    return 0;
}

static uint16_t rd16(uint64_t gpa) {
    uint8_t b[2] = {0, 0};
    guest_read(NULL, gpa, b, 2u);
    return (uint16_t)((unsigned)b[0] | ((unsigned)b[1] << 8));
}
static uint32_t rd32(uint64_t gpa) {
    uint8_t b[4] = {0, 0, 0, 0};
    guest_read(NULL, gpa, b, 4u);
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}
static uint64_t rd64(uint64_t gpa) { return (uint64_t)rd32(gpa) | ((uint64_t)rd32(gpa + 4u) << 32); }
static void wr16(uint64_t gpa, uint16_t v) {
    uint8_t b[2] = {(uint8_t)v, (uint8_t)(v >> 8)};
    guest_write(gpa, b, 2u);
}
static void wr32(uint64_t gpa, uint32_t v) {
    uint8_t b[4] = {(uint8_t)v, (uint8_t)(v >> 8), (uint8_t)(v >> 16), (uint8_t)(v >> 24)};
    guest_write(gpa, b, 4u);
}
static void wr64(uint64_t gpa, uint64_t v) {
    wr32(gpa, (uint32_t)v);
    wr32(gpa + 4u, (uint32_t)(v >> 32));
}

/* ------------------------------------------------------------------ */
/* The device                                                          */
/* ------------------------------------------------------------------ */

#define F_INDIRECT_DESC (1ull << 28)
#define F_VERSION_1 (1ull << 32)
#define F_RING_PACKED (1ull << 34)
#define F_RING_RESET (1ull << 40)
#define F_SUSPEND (1ull << 43)
#define S_DRIVER_OK 0x04u
#define S_SUSPEND 0x10u
#define QUEUE_MAX 8u

#define DESC_F_NEXT 1u
#define DESC_F_WRITE 2u
#define DESC_F_INDIRECT 4u
#define PK_F_AVAIL (1u << 7)
#define PK_F_USED (1u << 15)
#define AVAIL_F_NO_INTERRUPT 1u

enum { BUG_NONE, BUG_USED_LEN, BUG_READONLY_WRITE };

typedef struct toy {
    int bug;
    uint64_t offered;
    uint32_t dfsel, gfsel;
    uint64_t driver_features;
    uint8_t status;
    uint16_t qsel, qsize, qenable;
    uint64_t qdesc, qdriver, qdevice;
    /* split cursors */
    uint16_t next_avail, used_idx;
    /* packed cursors */
    uint16_t pk_next;
    uint8_t pk_wrap;
    uint16_t pk_used;
    uint8_t pk_used_wrap;
    uint16_t qmax;
    uint8_t isr;
    int mmio;
    int lazy;      /* --lazy: ignore the 1st and 3rd kick (peek, pop nothing) */
    unsigned kicks;
    unsigned irqs;
} toy;

static toy dev;
static lv_rec *rec; /* lv-rec */

typedef struct seg {
    uint64_t gpa;
    uint32_t len;
    int writable;
} seg;

static void device_reset(toy *t) {
    t->dfsel = t->gfsel = 0u;
    t->driver_features = 0u;
    t->status = 0u;
    t->isr = 0u;
    t->qsel = 0u;
    t->qsize = t->qmax;
    t->qenable = 0u;
    t->qdesc = t->qdriver = t->qdevice = 0u;
    t->next_avail = t->used_idx = 0u;
    t->pk_next = 0u;
    t->pk_wrap = 1u;
    t->pk_used = 0u;
    t->pk_used_wrap = 1u;
}

/* VIRTIO_F_RING_RESET: the driver wrote 1 to queue_reset / QueueReset. The toy
 * has nothing in flight, so it resets queue 0 synchronously: the register
 * reads back 0 at once. */
static void queue_reset(toy *t) {
    if ((t->driver_features & F_RING_RESET) == 0u || t->qsel != 0u) return;
    t->qsize = t->qmax;
    t->qenable = 0u;
    t->qdesc = t->qdriver = t->qdevice = 0u;
    t->next_avail = t->used_idx = 0u;
    t->pk_next = 0u;
    t->pk_wrap = 1u;
    t->pk_used = 0u;
    t->pk_used_wrap = 1u;
    lv_rec_queue_reset_done(rec, 0); /* lv-rec: optional */
}

/* Device status write. With VIRTIO_F_SUSPEND, setting SUSPEND while running
 * requests a suspend and setting it again while suspended requests a resume
 * (OASIS 3.4). The toy completes both synchronously (it never holds buffers):
 * suspended reads back without DRIVER_OK, resumed reads back as DRIVER_OK. */
static void status_write(toy *t, uint8_t v) {
    if (v == 0u) {
        device_reset(t);
    } else if ((t->driver_features & F_SUSPEND) != 0u && (v & S_SUSPEND) != 0u &&
               (t->status & S_DRIVER_OK) != 0u && (t->status & S_SUSPEND) == 0u) {
        t->status = (uint8_t)(v & ~S_DRIVER_OK);
        lv_rec_suspend_done(rec, 1); /* lv-rec: optional */
    } else if ((t->driver_features & F_SUSPEND) != 0u && (v & S_SUSPEND) != 0u &&
               (t->status & S_SUSPEND) != 0u) {
        t->status = (uint8_t)((v | S_DRIVER_OK) & ~S_SUSPEND);
        lv_rec_resume_done(rec, 1); /* lv-rec: optional */
    } else {
        t->status = v;
    }
}

static void put_bytes(uint64_t *field, uint32_t byte_off, unsigned width, uint64_t v) {
    unsigned i;
    for (i = 0; i < width && byte_off + i < 8u; ++i) {
        unsigned sh = 8u * (byte_off + i);
        *field = (*field & ~(0xFFull << sh)) | (((v >> (8u * i)) & 0xFFull) << sh);
    }
}

/* PCI common configuration (OASIS 4.1.4.3), queue 0 only. */
static uint64_t common_read(toy *t, uint32_t off, unsigned width) {
    uint64_t v = 0u;
    switch (off) {
    case 0x00: v = t->dfsel; break;
    case 0x04: v = t->dfsel < 2u ? (uint32_t)(t->offered >> (32u * t->dfsel)) : 0u; break;
    case 0x08: v = t->gfsel; break;
    case 0x0C: v = t->gfsel < 2u ? (uint32_t)(t->driver_features >> (32u * t->gfsel)) : 0u; break;
    case 0x12: v = 1u; break; /* num_queues */
    case 0x14: v = t->status; break;
    case 0x15: v = 0u; break; /* config_generation */
    case 0x16: v = t->qsel; break;
    case 0x18: v = t->qsel == 0u ? t->qsize : 0u; break;
    case 0x1C: v = t->qsel == 0u ? t->qenable : 0u; break;
    case 0x1E: v = 0u; break; /* queue_notify_off */
    case 0x3A: v = 0u; break; /* queue_reset: resets complete synchronously */
    default: v = 0u; break;
    }
    lv_rec_reg_access(rec, 0, off, width, v); /* lv-rec */
    return v;
}

static void common_write(toy *t, uint32_t off, unsigned width, uint64_t v) {
    lv_rec_reg_access(rec, 1, off, width, v); /* lv-rec */
    switch (off) {
    case 0x00: t->dfsel = (uint32_t)v; break;
    case 0x08: t->gfsel = (uint32_t)v; break;
    case 0x0C:
        if (t->gfsel < 2u) put_bytes(&t->driver_features, 4u * t->gfsel, 4u, v);
        break;
    case 0x14: status_write(t, (uint8_t)v); break;
    case 0x16: t->qsel = (uint16_t)v; break;
    case 0x18: if (t->qsel == 0u) t->qsize = (uint16_t)v; break;
    case 0x1C: if (t->qsel == 0u) t->qenable = (uint16_t)v; break;
    case 0x3A: if (v == 1u) queue_reset(t); break;
    default:
        if (t->qsel != 0u) break;
        if (off >= 0x20u && off < 0x28u) put_bytes(&t->qdesc, off - 0x20u, width, v);
        if (off >= 0x28u && off < 0x30u) put_bytes(&t->qdriver, off - 0x28u, width, v);
        if (off >= 0x30u && off < 0x38u) put_bytes(&t->qdevice, off - 0x30u, width, v);
        break;
    }
}

/* Process one request: read the readable segments, write case-flipped bytes. */
static uint32_t process_request(toy *t, const seg *segs, size_t n) {
    uint8_t req[256];
    size_t req_len = 0u, i, w_cap = 0u, written = 0u;
    const seg *first_readable = NULL;
    for (i = 0; i < n; ++i) {
        if (segs[i].writable) {
            w_cap += segs[i].len;
            continue;
        }
        if (first_readable == NULL) first_readable = &segs[i];
        if (req_len + segs[i].len <= sizeof(req) &&
            guest_read(NULL, segs[i].gpa, req + req_len, segs[i].len) == 0) {
            req_len += segs[i].len;
        }
    }
    for (i = 0; i < n && written < req_len; ++i) {
        size_t take, k;
        if (!segs[i].writable) continue;
        take = segs[i].len < req_len - written ? segs[i].len : req_len - written;
        for (k = 0; k < take; ++k) req[written + k] = (uint8_t)(req[written + k] ^ 0x20u);
        guest_write(segs[i].gpa, req + written, take);
        written += take;
    }
    if (t->bug == BUG_READONLY_WRITE && first_readable != NULL) {
        uint8_t b = 0u;
        if (guest_read(NULL, first_readable->gpa, &b, 1u) == 0) {
            b = (uint8_t)(b ^ 0xFFu); /* BUG: device writes driver data */
            guest_write(first_readable->gpa, &b, 1u);
        }
    }
    if (t->bug == BUG_USED_LEN) return (uint32_t)(w_cap + 16u); /* BUG: over-reports used.len */
    return (uint32_t)written;
}

/* Collect the segments of one descriptor (expanding an indirect table). Split
 * indirect entries chain with NEXT; packed indirect entries are sequential and
 * carry their flags at byte 14. */
static size_t collect(int packed, uint64_t addr, uint32_t len, uint16_t flags, seg *segs, size_t n,
                      size_t cap) {
    if ((flags & DESC_F_INDIRECT) != 0u) {
        uint32_t i = 0u, hops = 0u;
        while (i < len / 16u && hops++ < len / 16u && n < cap) {
            uint64_t e = addr + 16ull * (uint64_t)i;
            uint16_t f = rd16(e + (packed ? 14u : 12u));
            segs[n].gpa = rd64(e);
            segs[n].len = rd32(e + 8u);
            segs[n].writable = (f & DESC_F_WRITE) != 0u;
            n++;
            if (packed) {
                i++;
            } else {
                if ((f & DESC_F_NEXT) == 0u) break;
                i = rd16(e + 14u);
            }
        }
        return n;
    }
    if (n < cap) {
        segs[n].gpa = addr;
        segs[n].len = len;
        segs[n].writable = (flags & DESC_F_WRITE) != 0u;
        n++;
    }
    return n;
}

static int service_split(toy *t) {
    uint16_t avail_idx = rd16(t->qdriver + 2u);
    int completed = 0;
    while (t->next_avail != avail_idx) {
        uint16_t head = rd16(t->qdriver + 4u + 2u * (t->next_avail % t->qsize));
        uint16_t cur = head, hops = 0u, slot;
        seg segs[16];
        size_t n = 0u;
        uint32_t used_len;
        t->next_avail++;
        while (hops++ < t->qsize && cur < t->qsize) {
            uint64_t d = t->qdesc + 16u * cur;
            uint16_t flags = rd16(d + 12u);
            n = collect(0, rd64(d), rd32(d + 8u), flags, segs, n, 16u);
            if ((flags & DESC_F_NEXT) == 0u || (flags & DESC_F_INDIRECT) != 0u) break;
            cur = rd16(d + 14u);
        }
        used_len = process_request(t, segs, n);
        slot = (uint16_t)(t->used_idx % t->qsize);
        wr32(t->qdevice + 4u + 8u * slot, head);
        wr32(t->qdevice + 8u + 8u * slot, used_len);
        t->used_idx++;
        wr16(t->qdevice + 2u, t->used_idx);
        completed++;
    }
    return completed && (rd16(t->qdriver) & AVAIL_F_NO_INTERRUPT) == 0u;
}

static void pk_advance(toy *t, uint16_t *idx, uint8_t *wrap) {
    if (++*idx >= t->qsize) {
        *idx = 0u;
        *wrap = (uint8_t)(*wrap ^ 1u);
    }
}

static int service_packed(toy *t) {
    int completed = 0;
    for (;;) {
        uint64_t d = t->qdesc + 16ull * (uint64_t)t->pk_next;
        uint16_t flags = rd16(d + 14u), id = 0u, slots = 0u;
        seg segs[16];
        size_t n = 0u;
        uint32_t used_len;
        uint64_t u;
        if (((flags & PK_F_AVAIL) != 0u) != t->pk_wrap || ((flags & PK_F_USED) != 0u) == t->pk_wrap) break;
        for (;;) {
            d = t->qdesc + 16ull * (uint64_t)t->pk_next;
            flags = rd16(d + 14u);
            id = rd16(d + 12u);
            n = collect(1, rd64(d), rd32(d + 8u), flags, segs, n, 16u);
            slots++;
            pk_advance(t, &t->pk_next, &t->pk_wrap);
            if ((flags & DESC_F_NEXT) == 0u || slots >= t->qsize) break;
        }
        used_len = process_request(t, segs, n);
        u = t->qdesc + 16ull * (uint64_t)t->pk_used;
        wr16(u + 12u, id);
        wr32(u + 8u, used_len);
        wr16(u + 14u, (uint16_t)((t->pk_used_wrap ? (PK_F_AVAIL | PK_F_USED) : 0u) |
                                 (used_len > 0u ? DESC_F_WRITE : 0u)));
        while (slots--) pk_advance(t, &t->pk_used, &t->pk_used_wrap);
        completed++;
    }
    /* driver event suppression: flags 0 = enable, 1 = disable */
    return completed && rd16(t->qdriver + 2u) != 1u;
}

/* The driver kicked queue `q`: service it. */
static void notify(toy *t, uint16_t q) {
    int irq;
    if (q != 0u || !t->qenable || (t->status & 4u) == 0u) return;
    lv_rec_queue_begin(rec, 0); /* lv-rec */
    if (t->lazy && (t->kicks == 0u || t->kicks == 2u)) {
        /* A lazy device looks at the queue and leaves the buffers for later. */
        t->kicks++;
        lv_rec_queue_abort(rec, 0); /* lv-rec */
        return;
    }
    t->kicks++;
    irq = (t->driver_features & F_RING_PACKED) ? service_packed(t) : service_split(t);
    if (irq) {
        t->irqs++; /* a real device would raise its interrupt here */
        t->isr = (uint8_t)(t->isr | 1u);
    }
    lv_rec_queue_end(rec, 0, irq, 0); /* lv-rec */
}

/* PCI notification region write (OASIS 4.1.4.4). */
static void pci_notify_write(toy *t, uint32_t off, unsigned width, uint64_t v) {
    lv_rec_reg_access_ex(rec, LV_REC_SPACE_NOTIFY, 1, off, width, v); /* lv-rec */
    notify(t, (uint16_t)v);
}

/* MMIO register block (OASIS 4.2.2), queue 0 only. */
#define TOY_MMIO_DEVICE_ID 4u
static uint64_t mmio_read(toy *t, uint32_t off, unsigned width) {
    uint64_t v = 0u;
    switch (off) {
    case 0x000: v = 0x74726976u; break; /* "virt" */
    case 0x004: v = 2u; break;
    case 0x008: v = TOY_MMIO_DEVICE_ID; break;
    case 0x010: v = t->dfsel < 2u ? (uint32_t)(t->offered >> (32u * t->dfsel)) : 0u; break;
    case 0x034: v = t->qsel == 0u ? t->qmax : 0u; break;
    case 0x044: v = t->qsel == 0u ? t->qenable : 0u; break;
    case 0x060: v = t->isr; break;
    case 0x070: v = t->status; break;
    case 0x0C0: v = 0u; break; /* QueueReset: resets complete synchronously */
    default: v = 0u; break;
    }
    lv_rec_reg_access(rec, 0, off, width, v); /* lv-rec */
    return v;
}

static void mmio_write(toy *t, uint32_t off, unsigned width, uint64_t v) {
    lv_rec_reg_access(rec, 1, off, width, v); /* lv-rec */
    switch (off) {
    case 0x014: t->dfsel = (uint32_t)v; break;
    case 0x020: if (t->gfsel < 2u) put_bytes(&t->driver_features, 4u * t->gfsel, 4u, v); break;
    case 0x024: t->gfsel = (uint32_t)v; break;
    case 0x030: t->qsel = (uint16_t)v; break;
    case 0x038: if (t->qsel == 0u) t->qsize = (uint16_t)v; break;
    case 0x044: if (t->qsel == 0u) t->qenable = (uint16_t)v; break;
    case 0x050: notify(t, (uint16_t)v); break;
    case 0x064: t->isr = (uint8_t)(t->isr & (uint8_t)~v); break;
    case 0x070: status_write(t, (uint8_t)v); break;
    case 0x0C0: if (v == 1u) queue_reset(t); break;
    default:
        if (t->qsel != 0u) break;
        if (off >= 0x080u && off < 0x088u) put_bytes(&t->qdesc, off - 0x080u, width, v);
        if (off >= 0x090u && off < 0x098u) put_bytes(&t->qdriver, off - 0x090u, width, v);
        if (off >= 0x0A0u && off < 0x0A8u) put_bytes(&t->qdevice, off - 0x0A0u, width, v);
        break;
    }
}

/* ------------------------------------------------------------------ */
/* The simulated driver (guest side)                                   */
/* ------------------------------------------------------------------ */

#define DESC_GPA 0x1000u
#define DRIVER_GPA 0x2000u
#define DEVICE_GPA 0x3000u
#define INDIRECT_GPA 0x4000u
#define DATA_GPA 0x10000u

typedef struct drv {
    int packed;
    uint16_t avail_idx;    /* split */
    uint16_t pk_idx;       /* packed */
    uint8_t pk_wrap;
    uint64_t data_top;
} drv;

static uint64_t drv_alloc(drv *g, const char *text, uint32_t len) {
    uint64_t gpa = g->data_top;
    g->data_top += (len + 15u) & ~15u;
    memset(ram + gpa, 0, len);
    if (text != NULL) memcpy(ram + gpa, text, strlen(text) < len ? strlen(text) : len);
    return gpa;
}

static void drv_bringup_pci(toy *t, uint64_t features) {
    common_write(t, 0x14, 1, 0);  /* reset */
    common_write(t, 0x14, 1, 1);  /* ACKNOWLEDGE */
    common_write(t, 0x14, 1, 3);  /* DRIVER */
    common_write(t, 0x00, 4, 0);
    (void)common_read(t, 0x04, 4);
    common_write(t, 0x00, 4, 1);
    (void)common_read(t, 0x04, 4);
    common_write(t, 0x08, 4, 0);
    common_write(t, 0x0C, 4, (uint32_t)features);
    common_write(t, 0x08, 4, 1);
    common_write(t, 0x0C, 4, (uint32_t)(features >> 32));
    common_write(t, 0x14, 1, 11); /* FEATURES_OK */
    (void)common_read(t, 0x14, 1);
    (void)common_read(t, 0x12, 2);
    common_write(t, 0x16, 2, 0);
    (void)common_read(t, 0x18, 2);
    common_write(t, 0x18, 2, QUEUE_MAX);
    common_write(t, 0x20, 4, DESC_GPA);
    common_write(t, 0x24, 4, 0);
    common_write(t, 0x28, 4, DRIVER_GPA);
    common_write(t, 0x2C, 4, 0);
    common_write(t, 0x30, 4, DEVICE_GPA);
    common_write(t, 0x34, 4, 0);
    common_write(t, 0x1C, 2, 1);
    common_write(t, 0x14, 1, 15); /* DRIVER_OK */
}

static void drv_bringup_mmio(toy *t, uint64_t features) {
    (void)mmio_read(t, 0x000, 4); /* MagicValue */
    (void)mmio_read(t, 0x004, 4); /* Version */
    (void)mmio_read(t, 0x008, 4); /* DeviceID */
    mmio_write(t, 0x070, 4, 0);   /* reset */
    mmio_write(t, 0x070, 4, 1);   /* ACKNOWLEDGE */
    mmio_write(t, 0x070, 4, 3);   /* DRIVER */
    mmio_write(t, 0x014, 4, 0);
    (void)mmio_read(t, 0x010, 4);
    mmio_write(t, 0x014, 4, 1);
    (void)mmio_read(t, 0x010, 4);
    mmio_write(t, 0x024, 4, 0);
    mmio_write(t, 0x020, 4, (uint32_t)features);
    mmio_write(t, 0x024, 4, 1);
    mmio_write(t, 0x020, 4, (uint32_t)(features >> 32));
    mmio_write(t, 0x070, 4, 11);  /* FEATURES_OK */
    (void)mmio_read(t, 0x070, 4);
    mmio_write(t, 0x030, 4, 0);
    (void)mmio_read(t, 0x044, 4); /* QueueReady must read 0 */
    (void)mmio_read(t, 0x034, 4); /* QueueNumMax */
    mmio_write(t, 0x038, 4, QUEUE_MAX);
    mmio_write(t, 0x080, 4, DESC_GPA);
    mmio_write(t, 0x084, 4, 0);
    mmio_write(t, 0x090, 4, DRIVER_GPA);
    mmio_write(t, 0x094, 4, 0);
    mmio_write(t, 0x0A0, 4, DEVICE_GPA);
    mmio_write(t, 0x0A4, 4, 0);
    mmio_write(t, 0x044, 4, 1);   /* QueueReady */
    mmio_write(t, 0x070, 4, 15);  /* DRIVER_OK */
}

static void drv_bringup(drv *g, uint64_t features) {
    if (dev.mmio) {
        drv_bringup_mmio(&dev, features);
    } else {
        drv_bringup_pci(&dev, features);
    }
    memset(ram + DESC_GPA, 0, 0x3000u);
    g->packed = (features & F_RING_PACKED) != 0u;
    g->avail_idx = 0u;
    g->pk_idx = 0u;
    g->pk_wrap = 1u;
    g->data_top = DATA_GPA;
}

typedef struct buf {
    uint64_t gpa;
    uint32_t len;
    uint16_t flags; /* DESC_F_WRITE and/or DESC_F_INDIRECT */
} buf;

/* Expose one chain of `n` buffers; descriptor slots start at `first`. */
static void drv_add(drv *g, uint16_t first, const buf *b, unsigned n) {
    unsigned i;
    if (!g->packed) {
        for (i = 0; i < n; ++i) {
            uint64_t d = DESC_GPA + 16u * ((first + i) % QUEUE_MAX);
            wr64(d, b[i].gpa);
            wr32(d + 8u, b[i].len);
            wr16(d + 12u, (uint16_t)(b[i].flags | (i + 1u < n ? DESC_F_NEXT : 0u)));
            wr16(d + 14u, (uint16_t)((first + i + 1u) % QUEUE_MAX));
        }
        wr16(DRIVER_GPA + 4u + 2u * (g->avail_idx % QUEUE_MAX), first);
        g->avail_idx++;
        wr16(DRIVER_GPA + 2u, g->avail_idx);
        return;
    }
    {
        uint16_t head_flags = 0u;
        uint64_t head = 0u;
        for (i = 0; i < n; ++i) {
            uint64_t d = DESC_GPA + 16u * g->pk_idx;
            uint16_t f = (uint16_t)(b[i].flags | (i + 1u < n ? DESC_F_NEXT : 0u));
            f = (uint16_t)(f | (g->pk_wrap ? PK_F_AVAIL : PK_F_USED));
            wr64(d, b[i].gpa);
            wr32(d + 8u, b[i].len);
            wr16(d + 12u, first); /* buffer id */
            if (i == 0u) {
                head = d;
                head_flags = f; /* publish the head last */
            } else {
                wr16(d + 14u, f);
            }
            if (++g->pk_idx >= QUEUE_MAX) {
                g->pk_idx = 0u;
                g->pk_wrap = (uint8_t)(g->pk_wrap ^ 1u);
            }
        }
        wr16(head + 14u, head_flags);
    }
}

static void drv_kick(void) {
    if (dev.mmio) {
        mmio_write(&dev, 0x050, 4, 0);  /* QueueNotify */
        if (dev.isr) {
            (void)mmio_read(&dev, 0x060, 4);      /* InterruptStatus */
            mmio_write(&dev, 0x064, 4, dev.isr); /* InterruptACK */
        }
    } else {
        pci_notify_write(&dev, 0u, 2u, 0u);
        dev.isr = 0u; /* MSI-X style: no ISR handshake needed for this toy */
    }
}

static void drv_run(drv *g) {
    buf b[3];
    /* Round 1: two requests, each one readable + one writable buffer. */
    b[0].gpa = drv_alloc(g, "hello, device!!!", 16u); b[0].len = 16u; b[0].flags = 0u;
    b[1].gpa = drv_alloc(g, NULL, 16u); b[1].len = 16u; b[1].flags = DESC_F_WRITE;
    drv_add(g, 0u, b, 2u);
    b[0].gpa = drv_alloc(g, "second request", 14u); b[0].len = 14u; b[0].flags = 0u;
    b[1].gpa = drv_alloc(g, NULL, 32u); b[1].len = 32u; b[1].flags = DESC_F_WRITE;
    drv_add(g, 2u, b, 2u);
    drv_kick();

    /* Round 2: one readable buffer, response scattered over two writable buffers. */
    b[0].gpa = drv_alloc(g, "Scatter Me Plz", 14u); b[0].len = 14u; b[0].flags = 0u;
    b[1].gpa = drv_alloc(g, NULL, 4u); b[1].len = 4u; b[1].flags = DESC_F_WRITE;
    b[2].gpa = drv_alloc(g, NULL, 12u); b[2].len = 12u; b[2].flags = DESC_F_WRITE;
    drv_add(g, 4u, b, 3u);
    drv_kick();

    /* Round 3: an indirect descriptor table (readable + writable entry). */
    {
        uint64_t in = drv_alloc(g, "indirect!!", 10u), out = drv_alloc(g, NULL, 10u);
        wr64(INDIRECT_GPA, in);
        wr32(INDIRECT_GPA + 8u, 10u);
        wr64(INDIRECT_GPA + 16u, out);
        wr32(INDIRECT_GPA + 24u, 10u);
        if (!g->packed) { /* split entry: flags@12 next@14 */
            wr16(INDIRECT_GPA + 12u, DESC_F_NEXT);
            wr16(INDIRECT_GPA + 14u, 1u);
            wr16(INDIRECT_GPA + 28u, DESC_F_WRITE);
            wr16(INDIRECT_GPA + 30u, 0u);
        } else {          /* packed entry: id@12 flags@14 */
            wr16(INDIRECT_GPA + 12u, 0u);
            wr16(INDIRECT_GPA + 14u, 0u);
            wr16(INDIRECT_GPA + 28u, 0u);
            wr16(INDIRECT_GPA + 30u, DESC_F_WRITE);
        }
        b[0].gpa = INDIRECT_GPA; b[0].len = 32u; b[0].flags = DESC_F_INDIRECT;
        drv_add(g, 7u, b, 1u);
        drv_kick();
    }

    /* Round 4: interrupts suppressed by the driver, then re-enabled. */
    if (!g->packed) {
        wr16(DRIVER_GPA, AVAIL_F_NO_INTERRUPT);
    } else {
        wr16(DRIVER_GPA + 2u, 1u); /* RING_EVENT_FLAGS_DISABLE */
    }
    b[0].gpa = drv_alloc(g, "quiet", 5u); b[0].len = 5u; b[0].flags = 0u;
    b[1].gpa = drv_alloc(g, NULL, 8u); b[1].len = 8u; b[1].flags = DESC_F_WRITE;
    drv_add(g, 0u, b, 2u);
    drv_kick();
    wr16(g->packed ? DRIVER_GPA + 2u : DRIVER_GPA, 0u);

    /* Round 5: a write-only buffer (no request bytes, so used.len = 0). */
    b[0].gpa = drv_alloc(g, NULL, 8u); b[0].len = 8u; b[0].flags = DESC_F_WRITE;
    drv_add(g, 2u, b, 1u);
    drv_kick();
}

/* VIRTIO_F_RING_RESET: reset queue 0, re-initialize its rings, re-enable it. */
static void drv_queue_reset(drv *g) {
    if (dev.mmio) {
        mmio_write(&dev, 0x030, 4, 0);
        mmio_write(&dev, 0x0C0, 4, 1);  /* QueueReset */
        (void)mmio_read(&dev, 0x0C0, 4); /* reads 0: reset complete */
        (void)mmio_read(&dev, 0x044, 4); /* QueueReady reads 0 */
    } else {
        common_write(&dev, 0x16, 2, 0);
        common_write(&dev, 0x3A, 2, 1);  /* queue_reset */
        (void)common_read(&dev, 0x3A, 2); /* reads 0: reset complete */
        (void)common_read(&dev, 0x1C, 2); /* queue_enable reads 0 */
    }
    memset(ram + DESC_GPA, 0, 0x3000u);
    g->avail_idx = 0u;
    g->pk_idx = 0u;
    g->pk_wrap = 1u;
    if (dev.mmio) {
        mmio_write(&dev, 0x038, 4, QUEUE_MAX);
        mmio_write(&dev, 0x080, 4, DESC_GPA);
        mmio_write(&dev, 0x084, 4, 0);
        mmio_write(&dev, 0x090, 4, DRIVER_GPA);
        mmio_write(&dev, 0x094, 4, 0);
        mmio_write(&dev, 0x0A0, 4, DEVICE_GPA);
        mmio_write(&dev, 0x0A4, 4, 0);
        mmio_write(&dev, 0x044, 4, 1);
    } else {
        common_write(&dev, 0x18, 2, QUEUE_MAX);
        common_write(&dev, 0x20, 4, DESC_GPA);
        common_write(&dev, 0x24, 4, 0);
        common_write(&dev, 0x28, 4, DRIVER_GPA);
        common_write(&dev, 0x2C, 4, 0);
        common_write(&dev, 0x30, 4, DEVICE_GPA);
        common_write(&dev, 0x34, 4, 0);
        common_write(&dev, 0x1C, 2, 1);
    }
}

/* VIRTIO_F_SUSPEND: suspend (DRIVER_OK|SUSPEND from DRIVER_OK), then resume
 * (DRIVER_OK|SUSPEND again from the suspended state). */
static void drv_suspend_resume(void) {
    int k;
    for (k = 0; k < 2; ++k) {
        if (dev.mmio) {
            mmio_write(&dev, 0x070, 4, 0x1F);
            (void)mmio_read(&dev, 0x070, 4);
        } else {
            common_write(&dev, 0x14, 1, 0x1F);
            (void)common_read(&dev, 0x14, 1);
        }
    }
}

int main(int argc, char **argv) {
    const char *out_path = NULL;
    uint64_t features = F_VERSION_1 | F_INDIRECT_DESC;
    FILE *out = stdout;
    drv g;
    int i, ring_reset = 0, suspend = 0, close_rc;

    memset(&dev, 0, sizeof(dev));
    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--bug") == 0 || strcmp(argv[i], "--bug=used-len") == 0) {
            dev.bug = BUG_USED_LEN;
        } else if (strcmp(argv[i], "--bug=readonly-write") == 0) {
            dev.bug = BUG_READONLY_WRITE;
        } else if (strcmp(argv[i], "--mmio") == 0) {
            dev.mmio = 1;
        } else if (strcmp(argv[i], "--packed") == 0) {
            features |= F_RING_PACKED;
        } else if (strcmp(argv[i], "--lazy") == 0) {
            dev.lazy = 1;
        } else if (strcmp(argv[i], "--ring-reset") == 0) {
            ring_reset = 1;
            features |= F_RING_RESET;
        } else if (strcmp(argv[i], "--suspend") == 0) {
            suspend = 1;
            features |= F_SUSPEND;
        } else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
            out_path = argv[++i];
        } else {
            fprintf(stderr, "usage: %s [--bug[=used-len|=readonly-write]] [--packed] [--mmio] [--lazy] "
                    "[--ring-reset] [--suspend] [-o trace.jsonl]\n", argv[0]);
            return 2;
        }
    }
    if (out_path != NULL && (out = fopen(out_path, "w")) == NULL) {
        perror(out_path);
        return 2;
    }
    dev.offered = features;
    dev.qmax = QUEUE_MAX;
    device_reset(&dev);

    lv_rec_config rc = {.transport = dev.mmio ? LV_REC_MMIO : LV_REC_PCI, .device_features = features, /* lv-rec */
        .read_guest = guest_read, .out = out, .ram = &(lv_rec_range){0u, RAM_SIZE}, .n_ram = 1,         /* lv-rec */
        .queue_max_sizes = &dev.qmax, .n_queues = 1, .mmio_device_id = TOY_MMIO_DEVICE_ID};            /* lv-rec */
    if ((rec = lv_rec_open(&rc)) == NULL) { if (out != stdout) fclose(out); return 1; } /* lv-rec */

    drv_bringup(&g, features);
    drv_run(&g);
    if (ring_reset) {
        drv_queue_reset(&g);
        drv_run(&g);
    }
    if (suspend) {
        drv_suspend_resume();
        drv_run(&g);
    }
    if (dev.mmio) { /* driver resets the device */
        mmio_write(&dev, 0x070, 4, 0);
    } else {
        common_write(&dev, 0x14, 1, 0);
    }

    close_rc = lv_rec_close(rec); /* lv-rec */
    if (out != stdout && fclose(out) != 0) close_rc = -1;
    if (close_rc != 0) return 1;
    fprintf(stderr, "toy_device: %u used-buffer notifications sent\n", dev.irqs);
    return 0;
}
