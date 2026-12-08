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

#define _POSIX_C_SOURCE 200809L

#include "conformance_runner.h"

#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>

/* =========================================================================
 * 1. OASIS VIRTIO 1.4 & VTR1 Wire Constants
 * ========================================================================= */

#define VQ_DESC_F_NEXT       UINT16_C(1)
#define VQ_DESC_F_WRITE      UINT16_C(2)
#define VQ_DESC_F_INDIRECT   UINT16_C(4)
#define VQ_DESC_F_AVAIL_BIT  (UINT16_C(1) << 7)
#define VQ_DESC_F_USED_BIT   (UINT16_C(1) << 15)

#define VQ_AVAIL_F_NO_IRQ    UINT16_C(1)

#define VQ_EVENT_ENABLE      UINT8_C(0)
#define VQ_EVENT_DISABLE     UINT8_C(1)
#define VQ_EVENT_DESC        UINT8_C(2)
#define VQ_EVENT_RESERVED    UINT8_C(3)

#define VTR1_VERSION         UINT8_C(1)
#define VTR1_CAT_GUEST       UINT8_C(0)

#define VTR1_TAG_NEGOTIATE_FEATURES     UINT8_C(0x01)
#define VTR1_TAG_SETUP_QUEUE            UINT8_C(0x02)
#define VTR1_TAG_ACTIVATE_DEVICE        UINT8_C(0x03)
#define VTR1_TAG_PUBLISH_CHAIN          UINT8_C(0x04)
#define VTR1_TAG_KICK_QUEUE             UINT8_C(0x08)
#define VTR1_TAG_RESET_DEVICE           UINT8_C(0x09)
#define VTR1_TAG_PUBLISH_INDIRECT_CHAIN UINT8_C(0x0A)
#define VTR1_TAG_PUBLISH_PACKED_CHAIN   UINT8_C(0x0B)

#define VTR1_POLICY_ENFORCE_RW_ORDER    UINT8_C(0x02)
#define VTR1_POLICY_ALLOW_ZERO_LEN      UINT8_C(0x04)
#define VTR1_POLICY_REQUIRE_POW2        UINT8_C(0x08)
#define VTR1_HEADER_RING_PACKED         UINT8_C(0x10)

#define DEFAULT_DESC_GPA     UINT64_C(0x1000)
#define DEFAULT_DRIVER_GPA   UINT64_C(0x2000)
#define DEFAULT_DEVICE_GPA   UINT64_C(0x3000)
#define INDIRECT_ARENA_GPA   UINT64_C(0x8000)
#define DATA_ARENA_GPA       UINT64_C(0x9000)

/* =========================================================================
 * 2. Little-Endian Readers/Writers, Canary, FNV-1a, Base64, & SHA-256
 * ========================================================================= */

static uint16_t rd_le16(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static uint32_t rd_le32(const uint8_t *p) {
    return (uint32_t)p[0] |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static uint64_t rd_le64(const uint8_t *p) {
    return (uint64_t)rd_le32(p) | ((uint64_t)rd_le32(p + 4) << 32);
}

static void wr_le16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
}

static void wr_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static void wr_le64(uint8_t *p, uint64_t v) {
    wr_le32(p, (uint32_t)(v & UINT32_C(0xFFFFFFFF)));
    wr_le32(p + 4, (uint32_t)(v >> 32));
}

uint8_t vq_conf_canary_byte(uint64_t gpa) {
    uint8_t mix = (uint8_t)(gpa ^ (gpa >> 8) ^ (gpa >> 17) ^ (gpa >> 29));
    uint8_t raw = (uint8_t)(0xA5u ^ mix);
    return (raw == 0u) ? 0xA5u : raw;
}

uint8_t vq_conf_canonical_response_byte(const uint8_t *req_bytes,
                                        size_t req_len,
                                        size_t index) {
    uint8_t src = (req_len == 0u || req_bytes == NULL) ? 0xA5u : req_bytes[index % req_len];
    uint8_t salt = (uint8_t)((index & 0xFFu) * 17u);
    return (uint8_t)(src ^ 0x5Cu ^ salt);
}

static uint64_t fnv1a64_init(void) {
    return UINT64_C(0xcbf29ce484222325);
}

static uint64_t fnv1a64_update(uint64_t h, const uint8_t *data, size_t len) {
    size_t i;
    for (i = 0; i < len; ++i) {
        h ^= (uint64_t)data[i];
        h *= UINT64_C(0x100000001b3);
    }
    return h;
}

static int b64_val(unsigned char c) {
    if (c >= 'A' && c <= 'Z') return (int)(c - 'A');
    if (c >= 'a' && c <= 'z') return (int)(c - 'a' + 26);
    if (c >= '0' && c <= '9') return (int)(c - '0' + 52);
    if (c == '+') return 62;
    if (c == '/') return 63;
    return -1;
}

static int base64_decode(const char *in, uint8_t **out_buf, size_t *out_len) {
    size_t in_len = strlen(in);
    uint8_t *buf;
    size_t o = 0;
    size_t i = 0;

    if (in_len == 0 || (in_len % 4u) != 0u) {
        return -1;
    }
    buf = (uint8_t *)malloc((in_len / 4u) * 3u + 1u);
    if (buf == NULL) {
        return -1;
    }
    while (i < in_len) {
        unsigned char c0 = (unsigned char)in[i];
        unsigned char c1 = (unsigned char)in[i + 1u];
        unsigned char c2 = (unsigned char)in[i + 2u];
        unsigned char c3 = (unsigned char)in[i + 3u];
        int v0 = b64_val(c0);
        int v1 = b64_val(c1);
        int v2 = (c2 == '=') ? 0 : b64_val(c2);
        int v3 = (c3 == '=') ? 0 : b64_val(c3);
        uint32_t triple;

        if (v0 < 0 || v1 < 0 || v2 < 0 || v3 < 0) {
            free(buf);
            return -1;
        }
        if (c2 == '=' && (c3 != '=' || i + 4u != in_len)) {
            free(buf);
            return -1;
        }
        if (c3 == '=' && i + 4u != in_len) {
            free(buf);
            return -1;
        }
        triple = ((uint32_t)v0 << 18) | ((uint32_t)v1 << 12) |
                 ((uint32_t)v2 << 6) | (uint32_t)v3;
        buf[o++] = (uint8_t)((triple >> 16) & 0xFFu);
        if (c2 != '=') buf[o++] = (uint8_t)((triple >> 8) & 0xFFu);
        if (c3 != '=') buf[o++] = (uint8_t)(triple & 0xFFu);
        i += 4u;
    }
    *out_buf = buf;
    *out_len = o;
    return 0;
}

static uint32_t rotr32(uint32_t x, unsigned int n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_hex(const uint8_t *msg, size_t len, char out_hex[65]) {
    static const uint32_t k[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
        0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
        0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
        0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
        0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
        0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
        0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
        0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
        0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };
    uint32_t h[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    size_t padded_len = ((len + 9u + 63u) / 64u) * 64u;
    uint8_t *buf = (uint8_t *)calloc(padded_len, 1u);
    uint64_t bit_len = (uint64_t)len * 8u;
    size_t off;
    int i;

    if (buf == NULL) {
        out_hex[0] = '\0';
        return;
    }
    if (len > 0u) {
        memcpy(buf, msg, len);
    }
    buf[len] = 0x80u;
    for (i = 0; i < 8; ++i) {
        buf[padded_len - 1u - (size_t)i] = (uint8_t)((bit_len >> (i * 8)) & 0xFFu);
    }

    for (off = 0; off < padded_len; off += 64u) {
        uint32_t w[64];
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
        uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];

        for (i = 0; i < 16; ++i) {
            const uint8_t *p = buf + off + (size_t)i * 4u;
            w[i] = ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
                   ((uint32_t)p[2] << 8) | (uint32_t)p[3];
        }
        for (i = 16; i < 64; ++i) {
            uint32_t s0 = rotr32(w[i - 15], 7u) ^ rotr32(w[i - 15], 18u) ^ (w[i - 15] >> 3u);
            uint32_t s1 = rotr32(w[i - 2], 17u) ^ rotr32(w[i - 2], 19u) ^ (w[i - 2] >> 10u);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        for (i = 0; i < 64; ++i) {
            uint32_t s1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + s1 + ch + k[i] + w[i];
            uint32_t s0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = s0 + maj;
            hh = g;
            g = f;
            f = e;
            e = d + t1;
            d = c;
            c = b;
            b = a;
            a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    free(buf);
    snprintf(out_hex, 65u,
             "%08x%08x%08x%08x%08x%08x%08x%08x",
             h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
}

/* =========================================================================
 * 3. Minimal Strict C99 JSON Parser
 * ========================================================================= */

typedef enum jval_kind {
    J_NULL = 0,
    J_BOOL,
    J_INT,
    J_STR,
    J_ARR,
    J_OBJ
} jval_kind;

typedef struct jval jval;

typedef struct jkv {
    char *key;
    jval *val;
} jkv;

struct jval {
    jval_kind kind;
    int       b;
    int64_t   i;
    char     *s;
    jval    **arr;
    size_t    len;
    jkv      *obj;
};

/* Maximum JSON nesting depth (the suites nest 6 levels deep). */
#define JSON_MAX_DEPTH 128u

typedef struct jcursor {
    const char *src;
    size_t      pos;
    size_t      len;
    unsigned    depth;      /* current array / object nesting */
    int         too_deep;   /* set when JSON_MAX_DEPTH was exceeded */
} jcursor;

static jcursor jcursor_make(const char *src, size_t len) {
    jcursor c;
    memset(&c, 0, sizeof(c));
    c.src = src;
    c.len = len;
    return c;
}

static void jval_free(jval *v) {
    size_t idx;
    if (v == NULL) return;
    if (v->kind == J_STR) {
        free(v->s);
    } else if (v->kind == J_ARR) {
        for (idx = 0; idx < v->len; ++idx) {
            jval_free(v->arr[idx]);
        }
        free(v->arr);
    } else if (v->kind == J_OBJ) {
        for (idx = 0; idx < v->len; ++idx) {
            free(v->obj[idx].key);
            jval_free(v->obj[idx].val);
        }
        free(v->obj);
    }
    free(v);
}

static void jskip_ws(jcursor *c) {
    while (c->pos < c->len) {
        char ch = c->src[c->pos];
        if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r') {
            c->pos++;
        } else {
            break;
        }
    }
}

static int jparse_hex4(const char *p, uint32_t *out) {
    uint32_t v = 0;
    int i;
    for (i = 0; i < 4; ++i) {
        char ch = p[i];
        v <<= 4u;
        if (ch >= '0' && ch <= '9') v |= (uint32_t)(ch - '0');
        else if (ch >= 'a' && ch <= 'f') v |= (uint32_t)(ch - 'a' + 10);
        else if (ch >= 'A' && ch <= 'F') v |= (uint32_t)(ch - 'A' + 10);
        else return -1;
    }
    *out = v;
    return 0;
}

static char *jparse_raw_str(jcursor *c) {
    size_t cap = 64u;
    size_t slen = 0u;
    char *out;

    jskip_ws(c);
    if (c->pos >= c->len || c->src[c->pos] != '"') return NULL;
    c->pos++;
    out = (char *)malloc(cap);
    if (out == NULL) return NULL;

    while (c->pos < c->len) {
        char ch = c->src[c->pos++];
        if (ch == '"') {
            out[slen] = '\0';
            return out;
        }
        if (slen + 8u >= cap) {
            char *nb;
            cap *= 2u;
            nb = (char *)realloc(out, cap);
            if (nb == NULL) {
                free(out);
                return NULL;
            }
            out = nb;
        }
        if (ch == '\\') {
            char esc;
            if (c->pos >= c->len) {
                free(out);
                return NULL;
            }
            esc = c->src[c->pos++];
            switch (esc) {
                case '"':  out[slen++] = '"'; break;
                case '\\': out[slen++] = '\\'; break;
                case '/':  out[slen++] = '/'; break;
                case 'b':  out[slen++] = '\b'; break;
                case 'f':  out[slen++] = '\f'; break;
                case 'n':  out[slen++] = '\n'; break;
                case 'r':  out[slen++] = '\r'; break;
                case 't':  out[slen++] = '\t'; break;
                case 'u': {
                    uint32_t cp = 0u;
                    if (c->pos + 4u > c->len || jparse_hex4(c->src + c->pos, &cp) != 0) {
                        free(out);
                        return NULL;
                    }
                    c->pos += 4u;
                    if (cp == 0u || (cp >= 0xDC00u && cp <= 0xDFFFu)) {
                        /* Reject embedded NUL (`\u0000`) and lone low surrogates. */
                        free(out);
                        return NULL;
                    }
                    if (cp >= 0xD800u && cp <= 0xDBFFu) {
                        uint32_t lo = 0u;
                        if (c->pos + 6u > c->len ||
                            c->src[c->pos] != '\\' || c->src[c->pos + 1u] != 'u' ||
                            jparse_hex4(c->src + c->pos + 2u, &lo) != 0 ||
                            lo < 0xDC00u || lo > 0xDFFFu) {
                            free(out);
                            return NULL;
                        }
                        c->pos += 6u;
                        cp = 0x10000u + (((cp - 0xD800u) << 10u) | (lo - 0xDC00u));
                    }
                    if (cp <= 0x7Fu) {
                        out[slen++] = (char)cp;
                    } else if (cp <= 0x7FFu) {
                        out[slen++] = (char)(0xC0u | (cp >> 6u));
                        out[slen++] = (char)(0x80u | (cp & 0x3Fu));
                    } else if (cp <= 0xFFFFu) {
                        out[slen++] = (char)(0xE0u | (cp >> 12u));
                        out[slen++] = (char)(0x80u | ((cp >> 6u) & 0x3Fu));
                        out[slen++] = (char)(0x80u | (cp & 0x3Fu));
                    } else {
                        out[slen++] = (char)(0xF0u | (cp >> 18u));
                        out[slen++] = (char)(0x80u | ((cp >> 12u) & 0x3Fu));
                        out[slen++] = (char)(0x80u | ((cp >> 6u) & 0x3Fu));
                        out[slen++] = (char)(0x80u | (cp & 0x3Fu));
                    }
                    break;
                }
                default:
                    free(out);
                    return NULL;
            }
        } else {
            if ((unsigned char)ch < 0x20u) {
                /* RFC 8259 §7: unescaped control characters (U+0000..U+001F) are invalid. */
                free(out);
                return NULL;
            }
            out[slen++] = ch;
        }
    }
    free(out);
    return NULL;
}

static jval *jparse_value(jcursor *c);

static jval *jparse_array(jcursor *c) {
    jval *v = (jval *)calloc(1u, sizeof(jval));
    size_t cap = 8u;
    if (v == NULL) return NULL;
    v->kind = J_ARR;
    v->arr = (jval **)malloc(cap * sizeof(jval *));
    if (v->arr == NULL) {
        free(v);
        return NULL;
    }
    c->pos++; /* '[' */
    jskip_ws(c);
    if (c->pos < c->len && c->src[c->pos] == ']') {
        c->pos++;
        return v;
    }
    while (c->pos < c->len) {
        jval *elem = jparse_value(c);
        if (elem == NULL) {
            jval_free(v);
            return NULL;
        }
        if (v->len == cap) {
            jval **na;
            cap *= 2u;
            na = (jval **)realloc(v->arr, cap * sizeof(jval *));
            if (na == NULL) {
                jval_free(elem);
                jval_free(v);
                return NULL;
            }
            v->arr = na;
        }
        v->arr[v->len++] = elem;
        jskip_ws(c);
        if (c->pos < c->len && c->src[c->pos] == ',') {
            c->pos++;
            continue;
        }
        if (c->pos < c->len && c->src[c->pos] == ']') {
            c->pos++;
            return v;
        }
        break;
    }
    jval_free(v);
    return NULL;
}

static jval *jparse_object(jcursor *c) {
    jval *v = (jval *)calloc(1u, sizeof(jval));
    size_t cap = 8u;
    if (v == NULL) return NULL;
    v->kind = J_OBJ;
    v->obj = (jkv *)malloc(cap * sizeof(jkv));
    if (v->obj == NULL) {
        free(v);
        return NULL;
    }
    c->pos++; /* '{' */
    jskip_ws(c);
    if (c->pos < c->len && c->src[c->pos] == '}') {
        c->pos++;
        return v;
    }
    while (c->pos < c->len) {
        char *key = jparse_raw_str(c);
        jval *val;
        size_t ki;
        if (key == NULL) {
            jval_free(v);
            return NULL;
        }
        /* Reject duplicate object keys (prevents ambiguous lookups). */
        for (ki = 0u; ki < v->len; ++ki) {
            if (strcmp(v->obj[ki].key, key) == 0) {
                free(key);
                jval_free(v);
                return NULL;
            }
        }
        jskip_ws(c);
        if (c->pos >= c->len || c->src[c->pos] != ':') {
            free(key);
            jval_free(v);
            return NULL;
        }
        c->pos++;
        val = jparse_value(c);
        if (val == NULL) {
            free(key);
            jval_free(v);
            return NULL;
        }
        if (v->len == cap) {
            jkv *no;
            cap *= 2u;
            no = (jkv *)realloc(v->obj, cap * sizeof(jkv));
            if (no == NULL) {
                free(key);
                jval_free(val);
                jval_free(v);
                return NULL;
            }
            v->obj = no;
        }
        v->obj[v->len].key = key;
        v->obj[v->len].val = val;
        v->len++;
        jskip_ws(c);
        if (c->pos < c->len && c->src[c->pos] == ',') {
            c->pos++;
            continue;
        }
        if (c->pos < c->len && c->src[c->pos] == '}') {
            c->pos++;
            return v;
        }
        break;
    }
    jval_free(v);
    return NULL;
}

static jval *jparse_nested(jcursor *c, int is_obj) {
    jval *v;
    if (c->depth >= JSON_MAX_DEPTH) {
        c->too_deep = 1;
        return NULL;
    }
    c->depth++;
    v = is_obj ? jparse_object(c) : jparse_array(c);
    c->depth--;
    return v;
}

static jval *jparse_value(jcursor *c) {
    char ch;
    jskip_ws(c);
    if (c->pos >= c->len) return NULL;
    ch = c->src[c->pos];
    if (ch == '{') return jparse_nested(c, 1);
    if (ch == '[') return jparse_nested(c, 0);
    if (ch == '"') {
        char *s = jparse_raw_str(c);
        jval *v;
        if (s == NULL) return NULL;
        v = (jval *)calloc(1u, sizeof(jval));
        if (v == NULL) {
            free(s);
            return NULL;
        }
        v->kind = J_STR;
        v->s = s;
        return v;
    }
    if (c->pos + 4u <= c->len && strncmp(c->src + c->pos, "true", 4u) == 0) {
        jval *v = (jval *)calloc(1u, sizeof(jval));
        if (v == NULL) return NULL;
        v->kind = J_BOOL;
        v->b = 1;
        c->pos += 4u;
        return v;
    }
    if (c->pos + 5u <= c->len && strncmp(c->src + c->pos, "false", 5u) == 0) {
        jval *v = (jval *)calloc(1u, sizeof(jval));
        if (v == NULL) return NULL;
        v->kind = J_BOOL;
        v->b = 0;
        c->pos += 5u;
        return v;
    }
    if (c->pos + 4u <= c->len && strncmp(c->src + c->pos, "null", 4u) == 0) {
        jval *v = (jval *)calloc(1u, sizeof(jval));
        if (v == NULL) return NULL;
        v->kind = J_NULL;
        c->pos += 4u;
        return v;
    }
    if (ch == '-' || (ch >= '0' && ch <= '9')) {
        int neg = 0;
        uint64_t acc = 0u;
        uint64_t limit;
        char d0;
        jval *v;

        if (ch == '-') {
            neg = 1;
            c->pos++;
            if (c->pos >= c->len) return NULL;
        }
        d0 = c->src[c->pos];
        if (d0 < '0' || d0 > '9') return NULL;
        if (d0 == '0') {
            c->pos++;
            /* RFC 8259 §6: leading zeros (e.g. `02`, `-01`) are invalid. */
            if (c->pos < c->len && c->src[c->pos] >= '0' && c->src[c->pos] <= '9') {
                return NULL;
            }
        } else {
            limit = neg ? ((uint64_t)INT64_MAX + 1u) : (uint64_t)INT64_MAX;
            while (c->pos < c->len && c->src[c->pos] >= '0' && c->src[c->pos] <= '9') {
                uint64_t dig = (uint64_t)(c->src[c->pos] - '0');
                if (acc > (limit - dig) / 10u) return NULL;
                acc = acc * 10u + dig;
                c->pos++;
            }
        }
        /* Conformance suites use exact integers only; reject fractions/exponents. */
        if (c->pos < c->len &&
            (c->src[c->pos] == '.' || c->src[c->pos] == 'e' || c->src[c->pos] == 'E')) {
            return NULL;
        }
        v = (jval *)calloc(1u, sizeof(jval));
        if (v == NULL) return NULL;
        v->kind = J_INT;
        if (!neg) {
            v->i = (int64_t)acc;
        } else if (acc == (uint64_t)INT64_MAX + 1u) {
            v->i = INT64_MIN;
        } else {
            v->i = -(int64_t)acc;
        }
        return v;
    }
    return NULL;
}

static const jval *jobj_get(const jval *obj, const char *key) {
    size_t i;
    if (obj == NULL || obj->kind != J_OBJ) return NULL;
    for (i = 0; i < obj->len; ++i) {
        if (strcmp(obj->obj[i].key, key) == 0) {
            return obj->obj[i].val;
        }
    }
    return NULL;
}

/* =========================================================================
 * 4. Built-in OASIS VIRTIO 1.4 Split & Packed Reference SUT
 * ========================================================================= */

/* Overflow-safe check that `[gpa, gpa + len)` lies inside `[0, ram_size)`. */
static int range_in_ram(uint64_t gpa, uint64_t len, uint64_t ram_size) {
    return gpa <= ram_size && len <= ram_size - gpa;
}

/*
 * Checks that every ring area of a queue lies inside guest RAM (OASIS §2.7.2 /
 * §2.8.10 layouts, including the Split `used_event` / `avail_event` words).
 * On failure stores the offending area in `*which` and returns 0.
 */
static int queue_rings_fit(uint8_t is_packed,
                           uint16_t queue_size,
                           uint64_t desc_gpa,
                           uint64_t driver_gpa,
                           uint64_t device_gpa,
                           uint64_t ram_size,
                           const char **which) {
    uint64_t q = (uint64_t)queue_size;
    if (!range_in_ram(desc_gpa, 16u * q, ram_size)) {
        *which = is_packed ? "descriptor ring" : "descriptor table";
        return 0;
    }
    if (is_packed) {
        if (!range_in_ram(driver_gpa, 4u, ram_size)) {
            *which = "driver event suppression area";
            return 0;
        }
        if (!range_in_ram(device_gpa, 4u, ram_size)) {
            *which = "device event suppression area";
            return 0;
        }
    } else {
        if (!range_in_ram(driver_gpa, 6u + 2u * q, ram_size)) {
            *which = "available ring";
            return 0;
        }
        if (!range_in_ram(device_gpa, 6u + 8u * q, ram_size)) {
            *which = "used ring";
            return 0;
        }
    }
    return 1;
}

typedef struct ref_sut {
    uint8_t          *ram;
    uint32_t          ram_size;
    vq_conf_queue_cfg qcfg;
    uint8_t           configured;
    uint8_t           needs_reset;
    /* Split queue state */
    uint16_t          split_next_avail;
    uint16_t          split_used_idx;
    uint8_t           split_has_last_irq_idx;
    uint16_t          split_last_irq_idx;
    /* Packed queue state */
    uint16_t          packed_idx;
    uint8_t           packed_wrap;
    /* Negative-demo payload mutation (0 = faithful synthetic reference). */
    uint8_t           payload_xor;
} ref_sut;

static int ref_create(void *user_ctx, uint32_t ram_size, void **sut_handle_out) {
    ref_sut *s;
    (void)user_ctx;
    if (ram_size < 65536u || ram_size > 16777216u) return -1;
    s = (ref_sut *)calloc(1u, sizeof(ref_sut));
    if (s == NULL) return -1;
    s->ram = (uint8_t *)malloc(ram_size);
    if (s->ram == NULL) {
        free(s);
        return -1;
    }
    s->ram_size = ram_size;
    s->packed_wrap = 1u;
    *sut_handle_out = s;
    return 0;
}

static int ref_reset_device(void *sut_handle) {
    ref_sut *s = (ref_sut *)sut_handle;
    if (s == NULL) return -1;
    s->configured = 0u;
    s->needs_reset = 0u;
    s->split_next_avail = 0u;
    s->split_used_idx = 0u;
    s->split_has_last_irq_idx = 0u;
    s->split_last_irq_idx = 0u;
    s->packed_idx = 0u;
    s->packed_wrap = 1u;
    return 0;
}

static int ref_init_queue(void *sut_handle, const vq_conf_queue_cfg *cfg) {
    ref_sut *s = (ref_sut *)sut_handle;
    const char *which = NULL;
    if (s == NULL || cfg == NULL) return -1;
    if (cfg->queue_size == 0u || cfg->queue_size > 32768u) return -1;
    if (!queue_rings_fit(cfg->is_packed, cfg->queue_size, cfg->desc_gpa, cfg->driver_gpa,
                         cfg->device_gpa, (uint64_t)s->ram_size, &which)) {
        return -1;
    }
    s->qcfg = *cfg;
    s->configured = 1u;
    s->needs_reset = 0u;
    s->split_next_avail = 0u;
    s->split_used_idx = 0u;
    s->split_has_last_irq_idx = 0u;
    s->split_last_irq_idx = 0u;
    s->packed_idx = 0u;
    s->packed_wrap = 1u;
    return 0;
}

static int ref_write_guest_ram(void *sut_handle,
                               uint64_t gpa,
                               const uint8_t *src,
                               size_t len) {
    ref_sut *s = (ref_sut *)sut_handle;
    if (s == NULL || gpa > s->ram_size || len > (size_t)s->ram_size - (size_t)gpa) {
        return -1;
    }
    if (len > 0u) {
        memcpy(s->ram + (size_t)gpa, src, len);
    }
    return 0;
}

static int ref_read_guest_ram(void *sut_handle,
                              uint64_t gpa,
                              uint8_t *dst,
                              size_t len) {
    ref_sut *s = (ref_sut *)sut_handle;
    if (s == NULL || gpa > s->ram_size || len > (size_t)s->ram_size - (size_t)gpa) {
        return -1;
    }
    if (len > 0u) {
        memcpy(dst, s->ram + (size_t)gpa, len);
    }
    return 0;
}

static void ref_destroy(void *sut_handle) {
    ref_sut *s = (ref_sut *)sut_handle;
    if (s != NULL) {
        free(s->ram);
        free(s);
    }
}

typedef struct vq_seg {
    uint64_t gpa;
    uint32_t len;
} vq_seg;

/* Maximum descriptors (readable + writable) the reference accepts per chain. */
#define REF_MAX_SEGS 256u
/* Maximum total readable or writable bytes per chain (bounds malloc & used.len). */
#define REF_CHAIN_PAYLOAD_LIMIT UINT32_C(16777216)

/* One chain's buffers, split into readable and writable descriptors. */
typedef struct ref_chain {
    vq_seg   r[REF_MAX_SEGS];
    vq_seg   w[REF_MAX_SEGS];
    size_t   n_r;
    size_t   n_w;
    uint32_t r_total;
    uint32_t w_total;
    int      seen_write;
} ref_chain;

/*
 * Appends one descriptor buffer. Returns -1 (the device then sets
 * `needs_reset`) when the buffer is outside guest RAM, the chain exceeds
 * REF_MAX_SEGS descriptors or REF_CHAIN_PAYLOAD_LIMIT total readable/writable
 * bytes, or a readable buffer follows a writable one (OASIS §2.7.4.2 / §2.8.17).
 */
static int ref_chain_add(ref_chain *ch, uint64_t gpa, uint32_t len, int writable,
                         uint32_t ram_size) {
    vq_seg *seg;
    if (!range_in_ram(gpa, (uint64_t)len, (uint64_t)ram_size)) return -1;
    if (ch->n_r + ch->n_w >= REF_MAX_SEGS) return -1;
    if (writable) {
        if (len > REF_CHAIN_PAYLOAD_LIMIT - ch->w_total) return -1;
        ch->seen_write = 1;
        ch->w_total += len;
        seg = &ch->w[ch->n_w++];
    } else {
        if (ch->seen_write) return -1;
        if (len > REF_CHAIN_PAYLOAD_LIMIT - ch->r_total) return -1;
        ch->r_total += len;
        seg = &ch->r[ch->n_r++];
    }
    seg->gpa = gpa;
    seg->len = len;
    return 0;
}

static uint32_t apply_canonical_consumer(uint8_t *ram,
                                         uint32_t ram_size,
                                         const vq_seg *r_segs,
                                         size_t n_r,
                                         const vq_seg *w_segs,
                                         size_t n_w,
                                         uint32_t split_offset,
                                         uint8_t payload_xor) {
    size_t req_len = 0u;
    uint64_t w_cap = 0u;
    uint8_t *req_buf = NULL;
    size_t i;
    uint32_t target_len;
    size_t written = 0u;

    for (i = 0; i < n_r; ++i) {
        if (r_segs[i].len > SIZE_MAX - req_len) return 0u;
        req_len += (size_t)r_segs[i].len;
    }
    for (i = 0; i < n_w; ++i) w_cap += (uint64_t)w_segs[i].len;

    if (req_len > 0u) {
        size_t cur = 0u;
        req_buf = (uint8_t *)malloc(req_len);
        if (req_buf == NULL) return 0u;
        for (i = 0; i < n_r; ++i) {
            if (r_segs[i].len > 0u &&
                range_in_ram(r_segs[i].gpa, (uint64_t)r_segs[i].len, (uint64_t)ram_size)) {
                memcpy(req_buf + cur, ram + (size_t)r_segs[i].gpa, (size_t)r_segs[i].len);
                cur += (size_t)r_segs[i].len;
            }
        }
        req_len = cur;
    }

    (void)split_offset;
    target_len = (w_cap > (uint64_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)w_cap;

    for (i = 0; i < n_w && written < (size_t)target_len; ++i) {
        size_t seg_rem = (size_t)w_segs[i].len;
        size_t need = (size_t)target_len - written;
        size_t take = (seg_rem < need) ? seg_rem : need;
        size_t b;
        for (b = 0; b < take; ++b) {
            uint64_t dst_gpa = w_segs[i].gpa + (uint64_t)b;
            if (dst_gpa < (uint64_t)ram_size) {
                ram[(size_t)dst_gpa] = (uint8_t)(
                    vq_conf_canonical_response_byte(req_buf, req_len, written + b) ^
                    payload_xor);
            }
        }
        written += take;
    }

    free(req_buf);
    return (uint32_t)written;
}

static int vq_need_event(uint16_t event_idx, uint16_t new_idx, uint16_t old_idx) {
    return (uint16_t)(new_idx - event_idx - 1u) < (uint16_t)(new_idx - old_idx);
}

static void advance_packed(uint16_t idx,
                           uint8_t wrap,
                           uint16_t size,
                           uint32_t steps,
                           uint16_t *out_idx,
                           uint8_t *out_wrap) {
    uint32_t total = (uint32_t)idx + steps;
    uint32_t flips = (total / (uint32_t)size) & 1u;
    *out_idx = (uint16_t)(total % (uint32_t)size);
    *out_wrap = (uint8_t)(flips ? (wrap ^ 1u) : wrap);
}

static int packed_flags_is_avail(uint16_t flags, uint8_t wrap) {
    uint8_t a = (uint8_t)((flags >> 7) & 1u);
    uint8_t u = (uint8_t)((flags >> 15) & 1u);
    return (a == wrap) && (u != wrap);
}

static int ref_kick_split(ref_sut *s,
                          uint32_t split_offset,
                          vq_conf_kick_result *out) {
    uint16_t qsz = s->qcfg.queue_size;
    uint64_t desc_gpa = s->qcfg.desc_gpa;
    uint64_t avail_gpa = s->qcfg.driver_gpa;
    uint64_t used_gpa = s->qcfg.device_gpa;
    uint16_t avail_flags = rd_le16(s->ram + (size_t)avail_gpa);
    uint16_t avail_idx = rd_le16(s->ram + (size_t)avail_gpa + 2u);
    uint16_t pending = (uint16_t)(avail_idx - s->split_next_avail);
    ref_chain ch;

    if (pending > qsz) goto needs_reset;

    while (s->split_next_avail != avail_idx) {
        uint16_t a_slot = (uint16_t)(s->split_next_avail % qsz);
        uint16_t head = rd_le16(s->ram + (size_t)avail_gpa + 4u + (size_t)a_slot * 2u);
        uint16_t cur = head;
        uint16_t hops = 0u;
        uint32_t used_len;
        uint16_t u_slot;
        uint8_t *ue_ptr;

        memset(&ch, 0, sizeof(ch));
        if (head >= qsz) goto needs_reset;
        s->split_next_avail = (uint16_t)(s->split_next_avail + 1u);

        for (;;) {
            const uint8_t *dp;
            uint64_t d_addr;
            uint32_t d_len;
            uint16_t d_flags;
            uint16_t d_next;

            if (cur >= qsz || hops >= qsz) goto needs_reset;
            dp = s->ram + (size_t)desc_gpa + (size_t)cur * 16u;
            d_addr = rd_le64(dp);
            d_len = rd_le32(dp + 8u);
            d_flags = rd_le16(dp + 12u);
            d_next = rd_le16(dp + 14u);
            hops++;

            if ((d_flags & VQ_DESC_F_INDIRECT) != 0u) {
                uint32_t sub_cnt;
                uint32_t icur = 0u;
                uint32_t ihops = 0u;
                if ((s->qcfg.features & VQ_CONF_F_INDIRECT_DESC) == 0u ||
                    (d_flags & VQ_DESC_F_NEXT) != 0u ||
                    d_len == 0u || (d_len % 16u) != 0u ||
                    !range_in_ram(d_addr, (uint64_t)d_len, (uint64_t)s->ram_size)) {
                    goto needs_reset;
                }
                sub_cnt = d_len / 16u;
                for (;;) {
                    const uint8_t *idp;
                    uint64_t ia;
                    uint32_t il;
                    uint16_t ifl;
                    uint16_t inx;
                    if (icur >= sub_cnt || ihops >= sub_cnt) goto needs_reset;
                    idp = s->ram + (size_t)d_addr + (size_t)icur * 16u;
                    ia = rd_le64(idp);
                    il = rd_le32(idp + 8u);
                    ifl = rd_le16(idp + 12u);
                    inx = rd_le16(idp + 14u);
                    ihops++;
                    if ((ifl & VQ_DESC_F_INDIRECT) != 0u ||
                        ref_chain_add(&ch, ia, il, (ifl & VQ_DESC_F_WRITE) != 0u,
                                      s->ram_size) != 0) {
                        goto needs_reset;
                    }
                    if ((ifl & VQ_DESC_F_NEXT) == 0u) break;
                    icur = (uint32_t)inx;
                }
                break;
            }

            if (ref_chain_add(&ch, d_addr, d_len, (d_flags & VQ_DESC_F_WRITE) != 0u,
                              s->ram_size) != 0) {
                goto needs_reset;
            }
            if ((d_flags & VQ_DESC_F_NEXT) == 0u) break;
            cur = d_next;
        }

        used_len = apply_canonical_consumer(
            s->ram, s->ram_size, ch.r, ch.n_r, ch.w, ch.n_w, split_offset,
            s->payload_xor);

        u_slot = (uint16_t)(s->split_used_idx % qsz);
        ue_ptr = s->ram + (size_t)used_gpa + 4u + (size_t)u_slot * 8u;
        wr_le32(ue_ptr, (uint32_t)head);
        wr_le32(ue_ptr + 4u, used_len);
        s->split_used_idx = (uint16_t)(s->split_used_idx + 1u);
        wr_le16(s->ram + (size_t)used_gpa + 2u, s->split_used_idx);

        if (out->num_completions < VQ_CONF_MAX_COMPLETIONS_PER_STEP) {
            out->completions[out->num_completions].id = (uint32_t)head;
            out->completions[out->num_completions].len = used_len;
            out->num_completions++;
        }
    }

    /* Update `avail_event` in `used` ring footer when `EVENT_IDX` is negotiated. */
    if ((s->qcfg.features & VQ_CONF_F_EVENT_IDX) != 0u) {
        wr_le16(s->ram + (size_t)used_gpa + 4u + (size_t)qsz * 8u, s->split_next_avail);
    }

    if (out->num_completions > 0u) {
        if ((s->qcfg.features & VQ_CONF_F_EVENT_IDX) != 0u) {
            uint16_t used_event = rd_le16(s->ram + (size_t)avail_gpa + 4u + (size_t)qsz * 2u);
            int fire = (!s->split_has_last_irq_idx)
                           ? vq_need_event(used_event, s->split_used_idx, 0u)
                           : vq_need_event(used_event, s->split_used_idx, s->split_last_irq_idx);
            if (fire) {
                out->irq_fired = 1u;
                s->split_has_last_irq_idx = 1u;
                s->split_last_irq_idx = s->split_used_idx;
            }
        } else if ((avail_flags & VQ_AVAIL_F_NO_IRQ) == 0u) {
            out->irq_fired = 1u;
        }
    }

    out->final_used_idx = s->split_used_idx;
    out->packed_wrap_counter = 0u;
    return 0;

needs_reset:
    s->needs_reset = 1u;
    out->needs_reset = 1u;
    out->final_used_idx = s->split_used_idx;
    out->packed_wrap_counter = 0u;
    return 0;
}

static int ref_kick_packed(ref_sut *s,
                           uint32_t split_offset,
                           vq_conf_kick_result *out) {
    uint16_t qsz = s->qcfg.queue_size;
    uint64_t desc_gpa = s->qcfg.desc_gpa;
    uint64_t drv_ev_gpa = s->qcfg.driver_gpa;
    uint16_t start_idx = s->packed_idx;
    uint8_t start_wrap = s->packed_wrap;
    uint32_t total_slots_advanced = 0u;
    uint32_t guard;
    ref_chain ch;

    for (guard = 0u; guard <= (uint32_t)qsz; ++guard) {
        const uint8_t *hp = s->ram + (size_t)desc_gpa + (size_t)s->packed_idx * 16u;
        uint64_t h_addr = rd_le64(hp);
        uint32_t h_len = rd_le32(hp + 8u);
        uint16_t h_id = rd_le16(hp + 12u);
        uint16_t h_flags = rd_le16(hp + 14u);
        uint16_t head_slot = s->packed_idx;
        uint8_t head_wrap = s->packed_wrap;
        uint16_t buf_id = h_id;
        uint32_t chain_slots = 1u;
        uint32_t used_len;
        uint16_t u_flags;
        uint8_t *head_out;

        if (!packed_flags_is_avail(h_flags, s->packed_wrap)) {
            break;
        }
        memset(&ch, 0, sizeof(ch));

        if ((h_flags & VQ_DESC_F_INDIRECT) != 0u) {
            uint32_t sub_cnt;
            uint32_t i;
            if ((s->qcfg.features & VQ_CONF_F_INDIRECT_DESC) == 0u ||
                (h_flags & VQ_DESC_F_NEXT) != 0u ||
                h_len == 0u || (h_len % 16u) != 0u ||
                !range_in_ram(h_addr, (uint64_t)h_len, (uint64_t)s->ram_size)) {
                goto needs_reset;
            }
            sub_cnt = h_len / 16u;
            for (i = 0u; i < sub_cnt; ++i) {
                const uint8_t *idp = s->ram + (size_t)h_addr + (size_t)i * 16u;
                uint64_t ia = rd_le64(idp);
                uint32_t il = rd_le32(idp + 8u);
                uint16_t ifl = rd_le16(idp + 14u);
                if ((ifl & VQ_DESC_F_INDIRECT) != 0u ||
                    ref_chain_add(&ch, ia, il, (ifl & VQ_DESC_F_WRITE) != 0u,
                                  s->ram_size) != 0) {
                    goto needs_reset;
                }
            }
        } else {
            uint16_t c_idx = s->packed_idx;
            uint8_t c_wrap = s->packed_wrap;
            chain_slots = 0u;
            for (;;) {
                const uint8_t *dp = s->ram + (size_t)desc_gpa + (size_t)c_idx * 16u;
                uint64_t da = rd_le64(dp);
                uint32_t dl = rd_le32(dp + 8u);
                uint16_t did = rd_le16(dp + 12u);
                uint16_t dfl = rd_le16(dp + 14u);

                /* OASIS §2.8.19: VIRTQ_DESC_F_INDIRECT must not appear in a chained descriptor. */
                if (!packed_flags_is_avail(dfl, c_wrap) ||
                    (dfl & VQ_DESC_F_INDIRECT) != 0u ||
                    chain_slots >= (uint32_t)qsz ||
                    ref_chain_add(&ch, da, dl, (dfl & VQ_DESC_F_WRITE) != 0u,
                                  s->ram_size) != 0) {
                    goto needs_reset;
                }
                buf_id = did;
                chain_slots++;
                advance_packed(c_idx, c_wrap, qsz, 1u, &c_idx, &c_wrap);
                if ((dfl & VQ_DESC_F_NEXT) == 0u) break;
            }
        }

        used_len = apply_canonical_consumer(
            s->ram, s->ram_size, ch.r, ch.n_r, ch.w, ch.n_w, split_offset,
            s->payload_xor);

        /* OASIS §2.8.1 / §2.8.3 / §2.8.4: Mark head descriptor USED (`AVAIL == USED == head_wrap`)
         * and set VIRTQ_DESC_F_WRITE iff `used_len > 0`. */
        u_flags = head_wrap ? (VQ_DESC_F_AVAIL_BIT | VQ_DESC_F_USED_BIT) : UINT16_C(0);
        if (used_len > 0u) {
            u_flags |= VQ_DESC_F_WRITE;
        }
        head_out = s->ram + (size_t)desc_gpa + (size_t)head_slot * 16u;
        wr_le64(head_out, 0u);
        wr_le32(head_out + 8u, used_len);
        wr_le16(head_out + 12u, buf_id);
        wr_le16(head_out + 14u, u_flags);

        advance_packed(s->packed_idx, s->packed_wrap, qsz, chain_slots,
                       &s->packed_idx, &s->packed_wrap);
        total_slots_advanced += chain_slots;

        if (out->num_completions < VQ_CONF_MAX_COMPLETIONS_PER_STEP) {
            out->completions[out->num_completions].id = (uint32_t)buf_id;
            out->completions[out->num_completions].len = used_len;
            out->num_completions++;
        }
    }

    if (total_slots_advanced > 0u) {
        uint16_t ev_off_wrap = rd_le16(s->ram + (size_t)drv_ev_gpa);
        uint16_t ev_flags = (uint16_t)(rd_le16(s->ram + (size_t)drv_ev_gpa + 2u) & 0x03u);
        if (ev_flags == VQ_EVENT_ENABLE) {
            out->irq_fired = 1u;
        } else if (ev_flags == VQ_EVENT_DESC &&
                   (s->qcfg.features & VQ_CONF_F_EVENT_IDX) != 0u) {
            uint16_t target_idx = (uint16_t)(ev_off_wrap & 0x7FFFu);
            uint8_t target_wrap = (uint8_t)((ev_off_wrap >> 15) & 1u);
            uint32_t step;
            for (step = 0u; step < total_slots_advanced; ++step) {
                uint16_t v_idx = 0u;
                uint8_t v_wrap = 0u;
                advance_packed(start_idx, start_wrap, qsz, step, &v_idx, &v_wrap);
                if (v_idx == target_idx && v_wrap == target_wrap) {
                    out->irq_fired = 1u;
                    break;
                }
            }
        }
    }

    out->final_used_idx = s->packed_idx;
    out->packed_wrap_counter = s->packed_wrap;
    return 0;

needs_reset:
    s->needs_reset = 1u;
    out->needs_reset = 1u;
    out->final_used_idx = s->packed_idx;
    out->packed_wrap_counter = s->packed_wrap;
    return 0;
}

static int ref_kick_and_quiesce(void *sut_handle,
                                uint32_t consumer_split_offset,
                                vq_conf_kick_result *result_out) {
    ref_sut *s = (ref_sut *)sut_handle;
    if (s == NULL || result_out == NULL || !s->configured) return -1;
    memset(result_out, 0, sizeof(*result_out));
    if (s->needs_reset) {
        result_out->needs_reset = 1u;
        if (s->qcfg.is_packed) {
            result_out->final_used_idx = s->packed_idx;
            result_out->packed_wrap_counter = s->packed_wrap;
        } else {
            result_out->final_used_idx = s->split_used_idx;
            result_out->packed_wrap_counter = 0u;
        }
        return 0;
    }
    if (s->qcfg.is_packed) {
        return ref_kick_packed(s, consumer_split_offset, result_out);
    }
    return ref_kick_split(s, consumer_split_offset, result_out);
}

static const vq_conf_sut_ops G_REFERENCE_SUT_OPS = {
    "oasis-c99-reference",
    ref_create,
    ref_init_queue,
    ref_reset_device,
    ref_write_guest_ram,
    ref_read_guest_ram,
    ref_kick_and_quiesce,
    ref_destroy
};

const vq_conf_sut_ops *vq_conf_reference_sut_ops(void) {
    return &G_REFERENCE_SUT_OPS;
}

/* Negative demo: the synthetic reference with every response byte flipped. */
static int ref_payload_mutant_create(void *user_ctx, uint32_t ram_size, void **sut_handle_out) {
    int rc = ref_create(user_ctx, ram_size, sut_handle_out);
    if (rc == 0) {
        ((ref_sut *)*sut_handle_out)->payload_xor = UINT8_C(0xFF);
    }
    return rc;
}

static const vq_conf_sut_ops G_REFERENCE_PAYLOAD_MUTANT_SUT_OPS = {
    "oasis-c99-reference-payload-mutant",
    ref_payload_mutant_create,
    ref_init_queue,
    ref_reset_device,
    ref_write_guest_ram,
    ref_read_guest_ram,
    ref_kick_and_quiesce,
    ref_destroy
};

const vq_conf_sut_ops *vq_conf_reference_payload_mutant_sut_ops(void) {
    return &G_REFERENCE_PAYLOAD_MUTANT_SUT_OPS;
}

/* =========================================================================
 * 5. Deterministic VTR1 Decoder, Lowerer, & Conformance Step Verifier
 * ========================================================================= */

typedef struct vtr1_desc_spec {
    uint32_t buf_offset;
    uint32_t len;
    uint8_t  write;
} vtr1_desc_spec;

/*
 * Per-vector failure diagnostics. Every rejected check prints one stderr line
 *   [FAIL] vector <id> step <k>[ <policy>]: <check>: <expected vs observed>
 * (or `record <r> (before step <k>)` for trace-lowering failures). Quiet when
 * `verbose == 0` (built-in self-tests that expect rejections).
 */
typedef struct vdiag_ctx {
    int         verbose;
    const char *vid;
    int         in_step;   /* 1 while checking a `KickQueue` step */
    size_t      step;      /* current (or next) `KickQueue` step index */
    size_t      record;    /* current `VTR1` record index */
    int         has_record;
    const char *policy;    /* policy label for per-step checks, or NULL */
    /* Receives the name of the FIRST failing check (even when quiet). */
    const char **fail_check_out;
} vdiag_ctx;

#if defined(__GNUC__) || defined(__clang__)
#define VQ_PRINTF_LIKE(fmt_idx, arg_idx) __attribute__((format(printf, fmt_idx, arg_idx)))
#else
#define VQ_PRINTF_LIKE(fmt_idx, arg_idx)
#endif

static void vdiag(const vdiag_ctx *dg, const char *check, const char *fmt, ...)
    VQ_PRINTF_LIKE(3, 4);

static void vdiag(const vdiag_ctx *dg, const char *check, const char *fmt, ...) {
    va_list ap;
    if (dg == NULL) return;
    if (dg->fail_check_out != NULL && *dg->fail_check_out == NULL) {
        *dg->fail_check_out = check;
    }
    if (!dg->verbose) return;
    fprintf(stderr, "[FAIL] vector %s", (dg->vid != NULL) ? dg->vid : "?");
    if (dg->in_step) {
        fprintf(stderr, " step %zu", dg->step);
    } else if (dg->has_record) {
        fprintf(stderr, " record %zu (before step %zu)", dg->record, dg->step);
    }
    if (dg->policy != NULL) fprintf(stderr, " [%s]", dg->policy);
    fprintf(stderr, ": %s: ", check);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
}

typedef struct lower_state {
    const vdiag_ctx  *dg;
    uint32_t          ram_size;
    uint8_t           device_kind;
    uint8_t           policy_flags;
    uint64_t          negotiated_features;
    uint8_t           activated;
    uint8_t           has_qcfg;
    vq_conf_queue_cfg qcfg;
    uint16_t          avail_idx;
    uint16_t          avail_flags;
    uint16_t          packed_avail_idx;
    uint8_t           packed_avail_wrap;
    uint16_t          next_buffer_id;
    uint16_t          indirect_slot_cursor;
    /*
     * Driver-side view of the used ring, advanced only by what the runner
     * reads back from guest RAM after each kick (guest-visible ring check).
     * Split: last seen `used->idx`. Packed: next used descriptor slot and the
     * driver's Used Ring Wrap Counter.
     */
    uint16_t          ring_used_idx;
    uint8_t           ring_used_wrap;
    /* Packed: descriptor slots occupied by each in-flight Buffer ID. */
    uint8_t          *packed_slots;   /* 65536 entries */
} lower_state;

static uint64_t arena_buf_gpa(uint32_t ram_size, uint32_t offset, uint32_t len) {
    uint64_t cap = (ram_size > DATA_ARENA_GPA + 256u)
                       ? ((uint64_t)ram_size - (DATA_ARENA_GPA + 256u))
                       : 0u;
    uint64_t clamp_len = (len < 4096u) ? (uint64_t)len : UINT64_C(4096);
    uint64_t usable;
    if (cap == 0u || cap <= clamp_len) return DATA_ARENA_GPA;
    usable = cap - clamp_len;
    return DATA_ARENA_GPA + ((uint64_t)offset % usable);
}

static uint64_t alloc_indirect_gpa(lower_state *st, size_t count) {
    uint16_t needed = (count > 0u) ? (uint16_t)count : 1u;
    uint64_t base;
    if ((uint32_t)st->indirect_slot_cursor + (uint32_t)needed > 256u) {
        st->indirect_slot_cursor = 0u;
    }
    base = INDIRECT_ARENA_GPA + (uint64_t)st->indirect_slot_cursor * 16u;
    st->indirect_slot_cursor = (uint16_t)(st->indirect_slot_cursor + needed);
    return base;
}

static int apply_guest_write(const lower_state *st,
                             const vq_conf_sut_ops *ops,
                             void *sut,
                             uint8_t *expected_ram,
                             uint64_t gpa,
                             const uint8_t *data,
                             size_t len) {
    uint32_t ram_size = st->ram_size;
    int rc;
    if (gpa > (uint64_t)ram_size || len > (size_t)ram_size - (size_t)gpa) {
        vdiag(st->dg, "trace lowering",
              "guest write gpa=0x%" PRIx64 " len=%zu exceeds ram_size=0x%" PRIx32,
              gpa, len, ram_size);
        return -1;
    }
    if (len > 0u) {
        memcpy(expected_ram + (size_t)gpa, data, len);
    }
    rc = ops->write_guest_ram(sut, gpa, data, len);
    if (rc != 0) {
        vdiag(st->dg, "write_guest_ram callback",
              "failed (rc=%d) at gpa=0x%" PRIx64 " len=%zu", rc, gpa, len);
    }
    return rc;
}

static int lower_setup_queue(lower_state *st,
                             const vq_conf_sut_ops *ops,
                             void *sut,
                             uint8_t *expected_ram,
                             uint16_t q_idx,
                             uint16_t q_size,
                             uint64_t desc_gpa,
                             uint64_t drv_gpa,
                             uint64_t dev_gpa,
                             uint8_t enable) {
    uint8_t is_packed = (st->negotiated_features & VQ_CONF_F_RING_PACKED) ? 1u : 0u;
    uint8_t zero4[4] = {0, 0, 0, 0};
    const char *which = NULL;

    int rc;

    if (st->activated || !enable || q_size == 0u || q_size > 32768u) {
        vdiag(st->dg, "SetupQueue",
              "invalid queue setup (activated=%u enable=%u queue_size=%u)",
              (unsigned)st->activated, (unsigned)enable, (unsigned)q_size);
        return -1;
    }
    if (!queue_rings_fit(is_packed, q_size, desc_gpa, drv_gpa, dev_gpa,
                         (uint64_t)st->ram_size, &which)) {
        vdiag(st->dg, "SetupQueue",
              "%s %s does not fit in guest RAM (queue_size=%u desc=0x%" PRIx64
              " driver=0x%" PRIx64 " device=0x%" PRIx64 " ram_size=0x%" PRIx32 ")",
              is_packed ? "packed" : "split", which, (unsigned)q_size, desc_gpa, drv_gpa,
              dev_gpa, st->ram_size);
        return -1;
    }
    st->qcfg.queue_index = q_idx;
    st->qcfg.queue_size = q_size;
    st->qcfg.is_packed = is_packed;
    st->qcfg.device_kind = st->device_kind;
    st->qcfg.features = st->negotiated_features;
    st->qcfg.desc_gpa = desc_gpa;
    st->qcfg.driver_gpa = drv_gpa;
    st->qcfg.device_gpa = dev_gpa;
    st->qcfg.ram_size = st->ram_size;
    st->has_qcfg = 1u;
    st->avail_idx = 0u;
    st->avail_flags = 0u;
    st->packed_avail_idx = 0u;
    st->packed_avail_wrap = 1u;
    st->next_buffer_id = 0u;
    st->ring_used_idx = 0u;
    st->ring_used_wrap = 1u;
    memset(st->packed_slots, 0, 65536u);

    rc = ops->init_queue(sut, &st->qcfg);
    if (rc != 0) {
        vdiag(st->dg, "init_queue callback",
              "failed (rc=%d) for %s queue_size=%u features=0x%" PRIx64,
              rc, is_packed ? "packed" : "split", (unsigned)q_size, st->qcfg.features);
        return -1;
    }
    rc = ops->write_guest_ram(sut, 0u, expected_ram, st->ram_size);
    if (rc != 0) {
        vdiag(st->dg, "write_guest_ram callback",
              "failed (rc=%d) restoring guest RAM after init_queue", rc);
        return -1;
    }

    if (is_packed) {
        size_t dbytes = (size_t)q_size * 16u;
        uint8_t *zeros = (uint8_t *)calloc(dbytes, 1u);
        if (zeros == NULL) return -1;
        rc = apply_guest_write(st, ops, sut, expected_ram, desc_gpa, zeros, dbytes);
        free(zeros);
        if (rc != 0) return -1;
        if (apply_guest_write(st, ops, sut, expected_ram, drv_gpa, zero4, 4u) != 0) return -1;
        if (apply_guest_write(st, ops, sut, expected_ram, dev_gpa, zero4, 4u) != 0) return -1;
    } else {
        size_t abytes = 6u + (size_t)q_size * 2u;
        size_t ubytes = 6u + (size_t)q_size * 8u;
        uint8_t *az = (uint8_t *)calloc(abytes, 1u);
        uint8_t *uz = (uint8_t *)calloc(ubytes, 1u);
        if (az == NULL || uz == NULL) {
            free(az);
            free(uz);
            return -1;
        }
        rc = apply_guest_write(st, ops, sut, expected_ram, drv_gpa, az, abytes);
        if (rc == 0) {
            rc = apply_guest_write(st, ops, sut, expected_ram, dev_gpa, uz, ubytes);
        }
        free(az);
        free(uz);
        if (rc != 0) return -1;
    }
    return 0;
}

static int parse_chain_payload(const uint8_t *p,
                               size_t plen,
                               uint16_t *q_idx,
                               uint16_t *head_idx,
                               uint16_t *avail_flags,
                               uint8_t *has_ue,
                               uint16_t *ue_val,
                               vtr1_desc_spec *descs,
                               uint8_t *desc_cnt,
                               const uint8_t **req_ptr,
                               uint16_t *req_len) {
    uint8_t n;
    size_t pos;
    uint8_t i;
    uint16_t rlen;

    if (plen < 12u) return -1;
    *q_idx = rd_le16(p);
    *head_idx = rd_le16(p + 2u);
    *avail_flags = rd_le16(p + 4u);
    *has_ue = p[6];
    *ue_val = rd_le16(p + 7u);
    n = p[9];
    if (*has_ue > 1u || n == 0u) return -1;
    pos = 10u;
    if (pos + (size_t)n * 9u + 2u > plen) return -1;
    for (i = 0u; i < n; ++i) {
        descs[i].buf_offset = rd_le32(p + pos);
        descs[i].len = rd_le32(p + pos + 4u);
        descs[i].write = p[pos + 8u];
        if (descs[i].write > 1u) return -1;
        pos += 9u;
    }
    rlen = rd_le16(p + pos);
    pos += 2u;
    if (pos + (size_t)rlen != plen) return -1;
    *desc_cnt = n;
    *req_ptr = p + pos;
    *req_len = rlen;
    return 0;
}

static int lower_packed_publish(lower_state *st,
                                const vq_conf_sut_ops *ops,
                                void *sut,
                                uint8_t *expected_ram,
                                uint16_t buffer_id,
                                uint8_t indirect,
                                uint8_t ev_flags,
                                uint16_t ev_off,
                                uint8_t ev_wrap,
                                const vtr1_desc_spec *descs,
                                uint8_t n_descs,
                                const uint8_t *req_ptr,
                                uint16_t req_len) {
    uint64_t buf_gpas[256];
    size_t req_cur = 0u;
    uint8_t i;
    uint16_t qsz = st->qcfg.queue_size;
    uint8_t ev_buf[4];
    uint16_t off_wrap;

    if (!st->has_qcfg || n_descs == 0u || n_descs > qsz) {
        vdiag(st->dg, "PublishPackedChain",
              "invalid chain (queue configured=%u desc_count=%u queue_size=%u)",
              (unsigned)st->has_qcfg, (unsigned)n_descs, (unsigned)qsz);
        return -1;
    }
    if (ev_flags == VQ_EVENT_RESERVED) {
        vdiag(st->dg, "PublishPackedChain", "%s", "reserved driver event flags value 3");
        return -1;
    }

    for (i = 0u; i < n_descs; ++i) {
        buf_gpas[i] = arena_buf_gpa(st->ram_size, descs[i].buf_offset, descs[i].len);
        if (!descs[i].write && req_cur < (size_t)req_len && descs[i].len > 0u) {
            size_t rem = (size_t)req_len - req_cur;
            size_t take = (rem < (size_t)descs[i].len) ? rem : (size_t)descs[i].len;
            if (apply_guest_write(st, ops, sut, expected_ram,
                                  buf_gpas[i], req_ptr + req_cur, take) != 0) {
                return -1;
            }
            req_cur += take;
        }
    }

    if (indirect) {
        uint64_t ind_base = alloc_indirect_gpa(st, n_descs);
        uint8_t head_ent[16];
        uint16_t hfl = VQ_DESC_F_INDIRECT |
                       (st->packed_avail_wrap ? VQ_DESC_F_AVAIL_BIT : VQ_DESC_F_USED_BIT);
        for (i = 0u; i < n_descs; ++i) {
            uint8_t ent[16];
            uint16_t ifl = descs[i].write ? VQ_DESC_F_WRITE : 0u;
            wr_le64(ent, buf_gpas[i]);
            wr_le32(ent + 8u, descs[i].len);
            wr_le16(ent + 12u, 0u);
            wr_le16(ent + 14u, ifl);
            if (apply_guest_write(st, ops, sut, expected_ram,
                                  ind_base + (uint64_t)i * 16u, ent, 16u) != 0) {
                return -1;
            }
        }
        wr_le64(head_ent, ind_base);
        wr_le32(head_ent + 8u, (uint32_t)n_descs * 16u);
        wr_le16(head_ent + 12u, buffer_id);
        wr_le16(head_ent + 14u, hfl);
        if (apply_guest_write(st, ops, sut, expected_ram,
                              st->qcfg.desc_gpa + (uint64_t)st->packed_avail_idx * 16u,
                              head_ent, 16u) != 0) {
            return -1;
        }
        advance_packed(st->packed_avail_idx, st->packed_avail_wrap, qsz, 1u,
                       &st->packed_avail_idx, &st->packed_avail_wrap);
        st->packed_slots[buffer_id] = 1u;
    } else {
        int idx;
        for (idx = (int)n_descs - 1; idx >= 0; --idx) {
            uint16_t slot = 0u;
            uint8_t wrap = 0u;
            uint8_t ent[16];
            uint16_t flg;
            uint16_t id_field;
            advance_packed(st->packed_avail_idx, st->packed_avail_wrap, qsz,
                           (uint32_t)idx, &slot, &wrap);
            flg = wrap ? VQ_DESC_F_AVAIL_BIT : VQ_DESC_F_USED_BIT;
            if (descs[idx].write) flg |= VQ_DESC_F_WRITE;
            if ((uint8_t)(idx + 1) < n_descs) flg |= VQ_DESC_F_NEXT;
            id_field = ((uint8_t)(idx + 1) == n_descs) ? buffer_id : 0u;
            wr_le64(ent, buf_gpas[idx]);
            wr_le32(ent + 8u, descs[idx].len);
            wr_le16(ent + 12u, id_field);
            wr_le16(ent + 14u, flg);
            if (apply_guest_write(st, ops, sut, expected_ram,
                                  st->qcfg.desc_gpa + (uint64_t)slot * 16u, ent, 16u) != 0) {
                return -1;
            }
        }
        advance_packed(st->packed_avail_idx, st->packed_avail_wrap, qsz, n_descs,
                       &st->packed_avail_idx, &st->packed_avail_wrap);
        st->packed_slots[buffer_id] = n_descs;
    }

    off_wrap = (uint16_t)((uint32_t)(ev_off & 0x7FFFu) | ((uint32_t)(ev_wrap & 1u) << 15));
    wr_le16(ev_buf, off_wrap);
    wr_le16(ev_buf + 2u, (uint16_t)(ev_flags & 0x03u));
    return apply_guest_write(st, ops, sut, expected_ram,
                             st->qcfg.driver_gpa, ev_buf, 4u);
}

static int lower_split_publish(lower_state *st,
                               const vq_conf_sut_ops *ops,
                               void *sut,
                               uint8_t *expected_ram,
                               uint16_t head_idx,
                               uint16_t avail_flags,
                               uint8_t has_ue,
                               uint16_t ue_val,
                               uint8_t indirect,
                               const vtr1_desc_spec *descs,
                               uint8_t n_descs,
                               const uint8_t *req_ptr,
                               uint16_t req_len) {
    uint64_t buf_gpas[256];
    size_t req_cur = 0u;
    uint8_t i;
    uint16_t qsz;
    uint16_t head;
    uint16_t ring_slot;
    uint8_t slot_le[2];
    uint8_t hdr_le[4];

    if (!st->has_qcfg) {
        vdiag(st->dg, "PublishChain", "%s", "chain published before any queue setup");
        return -1;
    }
    qsz = st->qcfg.queue_size;
    if (n_descs == 0u || n_descs > qsz) {
        vdiag(st->dg, "PublishChain", "invalid desc_count=%u for queue_size=%u",
              (unsigned)n_descs, (unsigned)qsz);
        return -1;
    }
    if (st->qcfg.is_packed) {
        uint16_t bid = st->next_buffer_id;
        uint8_t ev_fl = VQ_EVENT_ENABLE;
        uint16_t ev_off = 0u;
        st->next_buffer_id = (uint16_t)((bid + 1u) % qsz);
        if ((avail_flags & VQ_AVAIL_F_NO_IRQ) != 0u) {
            ev_fl = VQ_EVENT_DISABLE;
        } else if (!indirect && has_ue && (st->qcfg.features & VQ_CONF_F_EVENT_IDX) != 0u) {
            ev_fl = VQ_EVENT_DESC;
            ev_off = (uint16_t)(ue_val % qsz);
        }
        return lower_packed_publish(st, ops, sut, expected_ram, bid, indirect,
                                    ev_fl, ev_off, st->packed_avail_wrap,
                                    descs, n_descs, req_ptr, req_len);
    }

    head = (uint16_t)(head_idx % qsz);
    for (i = 0u; i < n_descs; ++i) {
        buf_gpas[i] = arena_buf_gpa(st->ram_size, descs[i].buf_offset, descs[i].len);
        if (!descs[i].write && req_cur < (size_t)req_len && descs[i].len > 0u) {
            size_t rem = (size_t)req_len - req_cur;
            size_t take = (rem < (size_t)descs[i].len) ? rem : (size_t)descs[i].len;
            if (apply_guest_write(st, ops, sut, expected_ram,
                                  buf_gpas[i], req_ptr + req_cur, take) != 0) {
                return -1;
            }
            req_cur += take;
        }
    }

    if (indirect) {
        uint64_t ind_base = alloc_indirect_gpa(st, n_descs);
        uint8_t hent[16];
        for (i = 0u; i < n_descs; ++i) {
            uint8_t ent[16];
            uint16_t flg = descs[i].write ? VQ_DESC_F_WRITE : 0u;
            uint16_t nxt = ((uint8_t)(i + 1) < n_descs) ? (uint16_t)(i + 1u) : 0u;
            if ((uint8_t)(i + 1) < n_descs) flg |= VQ_DESC_F_NEXT;
            wr_le64(ent, buf_gpas[i]);
            wr_le32(ent + 8u, descs[i].len);
            wr_le16(ent + 12u, flg);
            wr_le16(ent + 14u, nxt);
            if (apply_guest_write(st, ops, sut, expected_ram,
                                  ind_base + (uint64_t)i * 16u, ent, 16u) != 0) {
                return -1;
            }
        }
        wr_le64(hent, ind_base);
        wr_le32(hent + 8u, (uint32_t)n_descs * 16u);
        wr_le16(hent + 12u, VQ_DESC_F_INDIRECT);
        wr_le16(hent + 14u, 0u);
        if (apply_guest_write(st, ops, sut, expected_ram,
                              st->qcfg.desc_gpa + (uint64_t)head * 16u, hent, 16u) != 0) {
            return -1;
        }
    } else {
        for (i = 0u; i < n_descs; ++i) {
            uint8_t ent[16];
            uint16_t slot = (uint16_t)((head + i) % qsz);
            uint16_t nxt = (uint16_t)(((uint8_t)(i + 1) < n_descs)
                                          ? ((uint32_t)head + (uint32_t)i + 1u) % qsz
                                          : 0u);
            uint16_t flg = descs[i].write ? VQ_DESC_F_WRITE : 0u;
            if ((uint8_t)(i + 1) < n_descs) flg |= VQ_DESC_F_NEXT;
            wr_le64(ent, buf_gpas[i]);
            wr_le32(ent + 8u, descs[i].len);
            wr_le16(ent + 12u, flg);
            wr_le16(ent + 14u, nxt);
            if (apply_guest_write(st, ops, sut, expected_ram,
                                  st->qcfg.desc_gpa + (uint64_t)slot * 16u, ent, 16u) != 0) {
                return -1;
            }
        }
    }

    ring_slot = (uint16_t)(st->avail_idx % qsz);
    wr_le16(slot_le, head);
    if (apply_guest_write(st, ops, sut, expected_ram,
                          st->qcfg.driver_gpa + 4u + (uint64_t)ring_slot * 2u,
                          slot_le, 2u) != 0) {
        return -1;
    }

    if (has_ue && (st->qcfg.features & VQ_CONF_F_EVENT_IDX) != 0u) {
        uint8_t ue_le[2];
        wr_le16(ue_le, ue_val);
        if (apply_guest_write(st, ops, sut, expected_ram,
                              st->qcfg.driver_gpa + 4u + (uint64_t)qsz * 2u,
                              ue_le, 2u) != 0) {
            return -1;
        }
    }

    st->avail_idx = (uint16_t)(st->avail_idx + 1u);
    st->avail_flags = avail_flags;
    wr_le16(hdr_le, avail_flags);
    wr_le16(hdr_le + 2u, st->avail_idx);
    return apply_guest_write(st, ops, sut, expected_ram,
                             st->qcfg.driver_gpa, hdr_le, 4u);
}

static int jarr_contains_bool(const jval *arr, int bval) {
    size_t i;
    if (arr == NULL || arr->kind != J_ARR) return 0;
    for (i = 0; i < arr->len; ++i) {
        if (arr->arr[i] != NULL && arr->arr[i]->kind == J_BOOL && arr->arr[i]->b == bval) return 1;
    }
    return 0;
}

static int jarr_all_bools(const jval *arr) {
    size_t i;
    if (arr == NULL || arr->kind != J_ARR || arr->len == 0u) return 0;
    for (i = 0; i < arr->len; ++i) {
        if (arr->arr[i] == NULL || arr->arr[i]->kind != J_BOOL) return 0;
    }
    return 1;
}

static int jval_as_u64_range(const jval *v, uint64_t max_val, uint64_t *out) {
    if (v == NULL || v->kind != J_INT || v->i < 0) return -1;
    if ((uint64_t)v->i > max_val) return -1;
    if (out != NULL) *out = (uint64_t)v->i;
    return 0;
}

static int jstr_is_ascii_id(const char *s) {
    size_t i;
    if (s == NULL || s[0] == '\0') return 0;
    for (i = 0u; s[i] != '\0'; ++i) {
        unsigned char ch = (unsigned char)s[i];
        if (!((ch >= 'a' && ch <= 'z') || (ch >= '0' && ch <= '9') || ch == '_')) {
            return 0;
        }
    }
    return 1;
}

static int jstr_is_hex64(const char *s) {
    size_t i, n;
    if (s == NULL || s[0] != '0' || s[1] != 'x') return 0;
    n = strlen(s + 2);
    if (n == 0u || n > 16u) return 0;
    for (i = 0u; i < n; ++i) {
        unsigned char ch = (unsigned char)s[2u + i];
        if (!((ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f'))) return 0;
    }
    return 1;
}

static int jarr_contains_str(const jval *arr, const char *sval) {
    size_t i;
    if (arr == NULL || arr->kind != J_ARR) return 0;
    for (i = 0; i < arr->len; ++i) {
        if (arr->arr[i] != NULL && arr->arr[i]->kind == J_STR &&
            strcmp(arr->arr[i]->s, sval) == 0) {
            return 1;
        }
    }
    return 0;
}

/* Formats a JSON bool array (`allowed_irq` / `allowed_needs_reset`) as `[false,true]`. */
static const char *fmt_bool_set(const jval *arr, char *buf, size_t buf_len) {
    int has_f = jarr_contains_bool(arr, 0);
    int has_t = jarr_contains_bool(arr, 1);
    snprintf(buf, buf_len, "[%s%s%s]", has_f ? "false" : "", (has_f && has_t) ? "," : "",
             has_t ? "true" : "");
    return buf;
}

/*
 * Per-step check precedence (both runners report only the FIRST failing check):
 *   1. schema (vector integrity);
 *   2. structure: `needs_reset`, completion count, used ids (FIFO order only
 *      with VIRTIO_F_IN_ORDER), `used.len <= max_writable_len`
 *      (`check_step_structure`);
 *   3. write confinement of every dirty guest byte (in `run_single_vector`);
 *   4. guest-visible used ring agrees with the reported completions
 *      (`check_step_used_ring`);
 *   5. notification obligation `MUST` / `MUST_NOT` / `MAY`
 *      (`check_step_notification`);
 *   6. full mode only: canonical `used.len` and dirty-bytes accounting.
 * The interrupt is downstream of the completions: a device that rejected or
 * dropped a chain also skips its interrupt, so the completion diagnostics come
 * first and name the root cause (e.g. `expected=1 got=0`).
 */

/*
 * `match[k]` maps the device's k-th completion to its `expected_completions`
 * entry. With VIRTIO_F_IN_ORDER the device must complete buffers in the order
 * they were made available (OASIS §2.7.9 / §2.8.8), so `match[k] == k`.
 * Without it OASIS lets the device use buffers in any order, so ids are
 * matched as a multiset: each completion takes the first outstanding
 * expected entry with the same id.
 */
typedef struct step_match {
    size_t exp_idx[VQ_CONF_MAX_COMPLETIONS_PER_STEP];
} step_match;

/* Formats the ids of the still-unmatched expected completions. */
static const char *fmt_outstanding_ids(const jval *exp_comps, const uint8_t *used,
                                       char *buf, size_t buf_len) {
    size_t i, n = 0u, off = 0u;
    for (i = 0; i < exp_comps->len; ++i) {
        if (!used[i]) n++;
    }
    buf[0] = '\0';
    if (n == 0u) {
        snprintf(buf, buf_len, "none");
        return buf;
    }
    if (n > 1u) off = (size_t)snprintf(buf, buf_len, "one of [");
    for (i = 0; i < exp_comps->len && off + 24u < buf_len; ++i) {
        const jval *eid;
        if (used[i]) continue;
        eid = jobj_get(exp_comps->arr[i], "id");
        off += (size_t)snprintf(buf + off, buf_len - off, "%s%" PRId64,
                                (n > 1u && buf[off - 1u] != '[') ? "," : "",
                                (eid != NULL && eid->kind == J_INT) ? eid->i : (int64_t)-1);
    }
    if (n > 1u && off + 1u < buf_len) snprintf(buf + off, buf_len - off, "]");
    return buf;
}

/* Schema + structural checks of one `KickQueue` step outcome (steps 1-2). */
static int check_step_structure(const jval *step_obj,
                                const vq_conf_kick_result *kres,
                                int in_order,
                                step_match *match,
                                const vdiag_ctx *dg) {
    const jval *verdicts = jobj_get(step_obj, "allowed_verdicts");
    const jval *exp_comps = jobj_get(step_obj, "expected_completions");
    const jval *ob = jobj_get(step_obj, "notify_obligation");
    const jval *allowed_irq = jobj_get(step_obj, "allowed_irq");
    const jval *allowed_rst = jobj_get(step_obj, "allowed_needs_reset");
    uint8_t used[VQ_CONF_MAX_COMPLETIONS_PER_STEP];
    char set_buf[24];
    char ids_buf[160];
    size_t i;

    if (!jarr_contains_str(verdicts, "OK")) {
        vdiag(dg, "schema", "%s", "allowed_verdicts does not contain \"OK\"");
        return -1;
    }
    if (ob == NULL || ob->kind != J_STR) {
        vdiag(dg, "schema", "%s", "notify_obligation missing or not a string");
        return -1;
    }
    if (!jarr_all_bools(allowed_irq)) {
        vdiag(dg, "schema", "%s", "allowed_irq missing, empty, or contains non-boolean element");
        return -1;
    }
    if (!jarr_all_bools(allowed_rst)) {
        vdiag(dg, "schema", "%s",
              "allowed_needs_reset missing, empty, or contains non-boolean element");
        return -1;
    }
    /* Obligation / `allowed_irq` schema consistency (vector integrity). */
    if (strcmp(ob->s, "MUST") == 0) {
        if (!jarr_contains_bool(allowed_irq, 1) || jarr_contains_bool(allowed_irq, 0)) {
            vdiag(dg, "schema", "MUST obligation requires allowed_irq=[true], got %s",
                  fmt_bool_set(allowed_irq, set_buf, sizeof(set_buf)));
            return -1;
        }
    } else if (strcmp(ob->s, "MUST_NOT") == 0) {
        if (!jarr_contains_bool(allowed_irq, 0) || jarr_contains_bool(allowed_irq, 1)) {
            vdiag(dg, "schema", "MUST_NOT obligation requires allowed_irq=[false], got %s",
                  fmt_bool_set(allowed_irq, set_buf, sizeof(set_buf)));
            return -1;
        }
    } else if (strcmp(ob->s, "MAY") == 0) {
        /* RFC 2119 `SHOULD NOT`: BOTH `false` and `true` MUST be permitted! */
        if (!jarr_contains_bool(allowed_irq, 0) || !jarr_contains_bool(allowed_irq, 1)) {
            vdiag(dg, "schema", "MAY obligation requires allowed_irq=[false,true], got %s",
                  fmt_bool_set(allowed_irq, set_buf, sizeof(set_buf)));
            return -1;
        }
    } else {
        vdiag(dg, "schema", "unknown notify_obligation \"%s\"", ob->s);
        return -1;
    }

    if (exp_comps == NULL || exp_comps->kind != J_ARR ||
        exp_comps->len > VQ_CONF_MAX_COMPLETIONS_PER_STEP) {
        vdiag(dg, "schema", "%s", "expected_completions missing, not an array, or > 256 entries");
        return -1;
    }
    for (i = 0; i < exp_comps->len; ++i) {
        const jval *ec = exp_comps->arr[i];
        const jval *eid = jobj_get(ec, "id");
        const jval *emax = jobj_get(ec, "max_writable_len");
        const jval *ecan = jobj_get(ec, "canonical_used_len");
        if (jval_as_u64_range(eid, UINT32_MAX, NULL) != 0 ||
            jval_as_u64_range(emax, UINT32_MAX, NULL) != 0 ||
            jval_as_u64_range(ecan, UINT32_MAX, NULL) != 0) {
            vdiag(dg, "schema", "expected_completions[%zu] lacks uint32 id/max_writable_len/"
                  "canonical_used_len", i);
            return -1;
        }
    }

    if (!jarr_contains_bool(allowed_rst, kres->needs_reset ? 1 : 0)) {
        vdiag(dg, "needs_reset", "needs_reset mismatch: observed=%s allowed=%s",
              kres->needs_reset ? "true" : "false",
              fmt_bool_set(allowed_rst, set_buf, sizeof(set_buf)));
        return -1;
    }
    if ((size_t)kres->num_completions != exp_comps->len) {
        vdiag(dg, "completions", "completions count mismatch: expected=%zu got=%" PRIu32,
              exp_comps->len, kres->num_completions);
        return -1;
    }
    memset(used, 0, sizeof(used));
    for (i = 0; i < exp_comps->len; ++i) {
        size_t j = i;
        const jval *emax;
        if (in_order) {
            const jval *eid = jobj_get(exp_comps->arr[i], "id");
            if (eid->i < 0 || (uint64_t)eid->i != (uint64_t)kres->completions[i].id) {
                vdiag(dg, "completions",
                      "completion[%zu] id mismatch: expected=%" PRId64 " got=%" PRIu32
                      " (VIRTIO_F_IN_ORDER: FIFO order)",
                      i, eid->i, kres->completions[i].id);
                return -1;
            }
        } else {
            for (j = 0; j < exp_comps->len; ++j) {
                const jval *eid = jobj_get(exp_comps->arr[j], "id");
                if (!used[j] && eid->i >= 0 &&
                    (uint64_t)eid->i == (uint64_t)kres->completions[i].id) {
                    break;
                }
            }
            if (j == exp_comps->len) {
                vdiag(dg, "completions",
                      "completion[%zu] id mismatch: expected=%s got=%" PRIu32, i,
                      fmt_outstanding_ids(exp_comps, used, ids_buf, sizeof(ids_buf)),
                      kres->completions[i].id);
                return -1;
            }
        }
        used[j] = 1u;
        match->exp_idx[i] = j;
        emax = jobj_get(exp_comps->arr[j], "max_writable_len");
        if (emax->i < 0 || (uint64_t)kres->completions[i].len > (uint64_t)emax->i) {
            vdiag(dg, "used.len bound",
                  "completion[%zu] (id=%" PRIu32 ") used_len=%" PRIu32
                  " > writable_cap=%" PRId64,
                  i, kres->completions[i].id, kres->completions[i].len, emax->i);
            return -1;
        }
    }
    return 0;
}

/* Notification obligation of one step (step 5; run after `check_step_structure`). */
static int check_step_notification(const jval *step_obj,
                                   const vq_conf_kick_result *kres,
                                   uint32_t *may_dual_checks_inout,
                                   const vdiag_ctx *dg) {
    const jval *ob = jobj_get(step_obj, "notify_obligation");
    const jval *allowed_irq = jobj_get(step_obj, "allowed_irq");
    char set_buf[24];

    if (ob == NULL || ob->kind != J_STR) {
        vdiag(dg, "schema", "%s", "notify_obligation missing or not a string");
        return -1;
    }
    if (!jarr_contains_bool(allowed_irq, kres->irq_fired ? 1 : 0)) {
        vdiag(dg, "notification",
              "IRQ obligation %s violated (observed irq_fired=%s, allowed_irq=%s)",
              ob->s, kres->irq_fired ? "true" : "false",
              fmt_bool_set(allowed_irq, set_buf, sizeof(set_buf)));
        return -1;
    }
    if (strcmp(ob->s, "MAY") == 0 && may_dual_checks_inout != NULL) {
        (*may_dual_checks_inout)++;
    }
    return 0;
}

/* Full mode only: per-completion canonical `used.len` (step 6). */
static int check_step_canonical(const jval *step_obj,
                                const vq_conf_kick_result *kres,
                                const step_match *match,
                                int structural_only,
                                const vdiag_ctx *dg) {
    const jval *exp_comps = jobj_get(step_obj, "expected_completions");
    size_t i;

    /* Synthetic canonical consumer only (skipped by structural-only mode). */
    if (structural_only) return 0;
    for (i = 0; i < exp_comps->len && i < (size_t)kres->num_completions; ++i) {
        const jval *ecan = jobj_get(exp_comps->arr[match->exp_idx[i]], "canonical_used_len");
        if (ecan == NULL || ecan->kind != J_INT || ecan->i < 0 ||
            (uint64_t)kres->completions[i].len != (uint64_t)ecan->i) {
            vdiag(dg, "canonical used.len",
                  "completion[%zu] (id=%" PRIu32 ") canonical_used_len expected=%" PRId64
                  " got=%" PRIu32,
                  i, kres->completions[i].id,
                  (ecan != NULL && ecan->kind == J_INT) ? ecan->i : (int64_t)-1,
                  kres->completions[i].len);
            return -1;
        }
    }
    return 0;
}

/*
 * All per-step policy checks except write confinement and the used ring, in
 * precedence order (used by the built-in negative self-tests).
 */
static int verify_step_policy_outcome(const jval *step_obj,
                                      const vq_conf_kick_result *kres,
                                      int structural_only,
                                      uint32_t *may_dual_checks_inout,
                                      const vdiag_ctx *dg) {
    step_match match;
    if (check_step_structure(step_obj, kres, 1, &match, dg) != 0) return -1;
    if (check_step_notification(step_obj, kres, may_dual_checks_inout, dg) != 0) return -1;
    return check_step_canonical(step_obj, kres, &match, structural_only, dg);
}

/*
 * Finds the completion `j >= k` whose id equals the used entry's `id`. Without
 * IN_ORDER only `j == k` is accepted (the used ring must list completions in
 * the reported order). With IN_ORDER a device may publish one used entry for a
 * batch of buffers, carrying the id of the last buffer of the batch (OASIS
 * §2.7.9 / §2.8.8), so `j > k` is accepted too. Returns -1 when none.
 */
static long match_used_entry(const vq_conf_kick_result *kres, uint32_t k, uint32_t id,
                             int in_order) {
    uint32_t j;
    if (kres->completions[k].id == id) return (long)k;
    if (!in_order) return -1;
    for (j = k + 1u; j < kres->num_completions; ++j) {
        if (kres->completions[j].id == id) return (long)j;
    }
    return -1;
}

/*
 * Step 4: the guest-visible used ring, decoded from `ram` (the guest RAM read
 * back after the kick), must agree with the device's `kres`. A driver only
 * sees what is in guest memory, so a device that reports completions without
 * publishing them (or publishes different ones) fails here.
 *   Split:  `used->ring[]` entries from the last seen `used->idx` carry the
 *           reported (id, len) pairs in order, and `used->idx` equals the
 *           old index plus the number of completions and `final_used_idx`.
 *   Packed: from the driver's next used slot, each used descriptor has
 *           AVAIL == USED == the driver's Used Ring Wrap Counter and the
 *           reported Buffer ID and length; the device skips each buffer's
 *           descriptor count; the end position and wrap counter equal
 *           `final_used_idx` and `packed_wrap_counter`.
 * Advances the driver's view (`ring_used_idx` / `ring_used_wrap`).
 */
static int check_step_used_ring(lower_state *st,
                                const uint8_t *ram,
                                const vq_conf_kick_result *kres,
                                const vdiag_ctx *dg) {
    const vq_conf_queue_cfg *q = &st->qcfg;
    uint16_t qsz = q->queue_size;
    int in_order = (q->features & VQ_CONF_F_IN_ORDER) != 0u;
    uint32_t k = 0u;

    if (!q->is_packed) {
        uint16_t ram_idx = rd_le16(ram + (size_t)q->device_gpa + 2u);
        uint16_t start = st->ring_used_idx;
        uint16_t delta = (uint16_t)(ram_idx - start);
        uint16_t pos = start;
        if (delta > qsz) {
            vdiag(dg, "used ring",
                  "used->idx moved from %u to %u (more than queue_size=%u entries)",
                  (unsigned)start, (unsigned)ram_idx, (unsigned)qsz);
            return -1;
        }
        while (k < kres->num_completions) {
            const uint8_t *ue;
            uint32_t id, len;
            long j;
            if ((uint16_t)(pos - start) >= delta) {
                vdiag(dg, "used ring",
                      "completion[%" PRIu32 "] (id=%" PRIu32 ") was reported but not published:"
                      " used->idx=%u (was %u)",
                      k, kres->completions[k].id, (unsigned)ram_idx, (unsigned)start);
                return -1;
            }
            ue = ram + (size_t)q->device_gpa + 4u + (size_t)(pos % qsz) * 8u;
            id = rd_le32(ue);
            len = rd_le32(ue + 4u);
            j = match_used_entry(kres, k, id, in_order);
            if (j < 0) {
                vdiag(dg, "used ring",
                      "used->ring[%u] id=%" PRIu32 " but completion[%" PRIu32 "] reported id=%"
                      PRIu32, (unsigned)(pos % qsz), id, k, kres->completions[k].id);
                return -1;
            }
            if (len != kres->completions[j].len) {
                vdiag(dg, "used ring",
                      "used->ring[%u] (id=%" PRIu32 ") len=%" PRIu32 " but completion[%ld] "
                      "reported len=%" PRIu32,
                      (unsigned)(pos % qsz), id, len, j, kres->completions[j].len);
                return -1;
            }
            pos = (uint16_t)(pos + (uint16_t)((uint32_t)j - k + 1u));
            k = (uint32_t)j + 1u;
        }
        if (pos != ram_idx) {
            vdiag(dg, "used ring",
                  "used->idx=%u (was %u) but %" PRIu32 " completion(s) reported",
                  (unsigned)ram_idx, (unsigned)start, kres->num_completions);
            return -1;
        }
        if (!kres->needs_reset && kres->final_used_idx != ram_idx) {
            vdiag(dg, "used ring", "reported final_used_idx=%u but guest used->idx=%u",
                  (unsigned)kres->final_used_idx, (unsigned)ram_idx);
            return -1;
        }
        st->ring_used_idx = ram_idx;
        return 0;
    } else {
        uint16_t idx = st->ring_used_idx;
        uint8_t wrap = st->ring_used_wrap;
        while (k < kres->num_completions) {
            const uint8_t *d = ram + (size_t)q->desc_gpa + (size_t)idx * 16u;
            uint32_t len = rd_le32(d + 8u);
            uint16_t id = rd_le16(d + 12u);
            uint16_t flags = rd_le16(d + 14u);
            uint8_t a = (uint8_t)((flags >> 7) & 1u);
            uint8_t u = (uint8_t)((flags >> 15) & 1u);
            int has_write = (flags & VQ_DESC_F_WRITE) != 0u;
            uint32_t slots = 0u;
            uint32_t m;
            long j;
            if (a != wrap || u != wrap) {
                vdiag(dg, "used ring",
                      "completion[%" PRIu32 "] (id=%" PRIu32 ") was reported but descriptor "
                      "slot %u is not marked used (flags=0x%04x, expected AVAIL=USED=%u)",
                      k, kres->completions[k].id, (unsigned)idx, (unsigned)flags,
                      (unsigned)wrap);
                return -1;
            }
            j = match_used_entry(kres, k, (uint32_t)id, in_order);
            if (j < 0) {
                vdiag(dg, "used ring",
                      "used descriptor at slot %u has Buffer ID %u but completion[%" PRIu32
                      "] reported id=%" PRIu32,
                      (unsigned)idx, (unsigned)id, k, kres->completions[k].id);
                return -1;
            }
            /* OASIS §2.8.3–§2.8.4: VIRTQ_DESC_F_WRITE indicates valid `len`; when
             * cleared, `len` is reserved and ignored (0 bytes written). */
            if (kres->completions[j].len > 0u) {
                if (!has_write) {
                    vdiag(dg, "used ring",
                          "used descriptor at slot %u (id=%u) lacks VIRTQ_DESC_F_WRITE "
                          "(flags=0x%04x) despite completion[%ld] reporting len=%" PRIu32,
                          (unsigned)idx, (unsigned)id, (unsigned)flags, j,
                          kres->completions[j].len);
                    return -1;
                }
                if (len != kres->completions[j].len) {
                    vdiag(dg, "used ring",
                          "used descriptor at slot %u (id=%u) len=%" PRIu32 " but completion[%ld] "
                          "reported len=%" PRIu32,
                          (unsigned)idx, (unsigned)id, len, j, kres->completions[j].len);
                    return -1;
                }
            } else if (has_write && len != 0u) {
                vdiag(dg, "used ring",
                      "used descriptor at slot %u (id=%u) has VIRTQ_DESC_F_WRITE with len=%"
                      PRIu32 " but completion[%ld] reported len=0",
                      (unsigned)idx, (unsigned)id, len, j);
                return -1;
            }
            for (m = k; m <= (uint32_t)j; ++m) {
                uint32_t cid = kres->completions[m].id;
                if (cid > 0xFFFFu || st->packed_slots[cid] == 0u) {
                    vdiag(dg, "used ring", "completion[%" PRIu32 "] Buffer ID %" PRIu32
                          " is not in flight", m, cid);
                    return -1;
                }
                slots += st->packed_slots[cid];
                st->packed_slots[cid] = 0u;
            }
            advance_packed(idx, wrap, qsz, slots, &idx, &wrap);
            k = (uint32_t)j + 1u;
        }
        if (kres->num_completions < (uint32_t)qsz && !kres->needs_reset) {
            const uint8_t *nd = ram + (size_t)q->desc_gpa + (size_t)idx * 16u;
            uint16_t nflags = rd_le16(nd + 14u);
            uint8_t na = (uint8_t)((nflags >> 7) & 1u);
            uint8_t nu = (uint8_t)((nflags >> 15) & 1u);
            if (na == wrap && nu == wrap) {
                vdiag(dg, "used ring",
                      "spurious extra used descriptor at slot %u (flags=0x%04x, AVAIL=USED=%u) "
                      "past %" PRIu32 " reported completion(s)",
                      (unsigned)idx, (unsigned)nflags, (unsigned)wrap, kres->num_completions);
                return -1;
            }
        }
        if (!kres->needs_reset &&
            (kres->final_used_idx != idx || kres->packed_wrap_counter != wrap)) {
            vdiag(dg, "used ring",
                  "reported final_used_idx=%u packed_wrap_counter=%u but the published used "
                  "descriptors end at slot %u with wrap counter %u",
                  (unsigned)kres->final_used_idx, (unsigned)kres->packed_wrap_counter,
                  (unsigned)idx, (unsigned)wrap);
            return -1;
        }
        st->ring_used_idx = idx;
        st->ring_used_wrap = wrap;
        return 0;
    }
}

static int addr_in_device_ring(const vq_conf_queue_cfg *qcfg, uint64_t gpa) {
    if (qcfg->is_packed) {
        uint64_t d_end = qcfg->desc_gpa + (uint64_t)qcfg->queue_size * 16u;
        uint64_t dev_end = qcfg->device_gpa + 4u;
        return (gpa >= qcfg->desc_gpa && gpa < d_end) ||
               (gpa >= qcfg->device_gpa && gpa < dev_end);
    } else {
        /* Split used ring: avail_event footer (bytes +4..+5) is device-owned only
         * when VIRTIO_RING_F_EVENT_IDX is negotiated (OASIS §2.7.8). */
        uint64_t u_hdr_ftr = ((qcfg->features & VQ_CONF_F_EVENT_IDX) != 0u) ? 6u : 4u;
        uint64_t u_end = qcfg->device_gpa + u_hdr_ftr + (uint64_t)qcfg->queue_size * 8u;
        return (gpa >= qcfg->device_gpa && gpa < u_end);
    }
}

static int validate_write_confinement(const jval *wconf,
                                      uint32_t ram_size,
                                      const vdiag_ctx *dg) {
    size_t i;
    if (wconf == NULL || wconf->kind != J_ARR) {
        vdiag(dg, "schema", "%s", "write_confinement missing or not an array");
        return -1;
    }
    for (i = 0u; i < wconf->len; ++i) {
        const jval *pair = wconf->arr[i];
        uint64_t base = 0u, len = 0u;
        if (pair == NULL || pair->kind != J_ARR || pair->len != 2u ||
            jval_as_u64_range(pair->arr[0], (uint64_t)ram_size, &base) != 0 ||
            jval_as_u64_range(pair->arr[1], (uint64_t)ram_size, &len) != 0 ||
            !range_in_ram(base, len, (uint64_t)ram_size)) {
            vdiag(dg, "schema",
                  "write_confinement[%zu] must be a non-negative [gpa, len] pair inside guest RAM",
                  i);
            return -1;
        }
    }
    return 0;
}

static int addr_in_write_confinement(const jval *wconf, uint64_t gpa) {
    size_t i;
    if (wconf == NULL || wconf->kind != J_ARR) return 0;
    for (i = 0; i < wconf->len; ++i) {
        const jval *pair = wconf->arr[i];
        uint64_t base, len;
        if (pair == NULL || pair->kind != J_ARR || pair->len != 2u) continue;
        if (pair->arr[0] == NULL || pair->arr[0]->kind != J_INT || pair->arr[0]->i < 0 ||
            pair->arr[1] == NULL || pair->arr[1]->kind != J_INT || pair->arr[1]->i < 0) {
            continue;
        }
        base = (uint64_t)pair->arr[0]->i;
        len = (uint64_t)pair->arr[1]->i;
        if (gpa >= base && gpa - base < len) return 1;
    }
    return 0;
}

static const char *vtr1_tag_name(uint8_t tag) {
    switch (tag) {
        case VTR1_TAG_NEGOTIATE_FEATURES: return "NegotiateFeatures";
        case VTR1_TAG_SETUP_QUEUE: return "SetupQueue";
        case VTR1_TAG_ACTIVATE_DEVICE: return "ActivateDevice";
        case VTR1_TAG_PUBLISH_CHAIN: return "PublishChain";
        case VTR1_TAG_KICK_QUEUE: return "KickQueue";
        case VTR1_TAG_RESET_DEVICE: return "ResetDevice";
        case VTR1_TAG_PUBLISH_INDIRECT_CHAIN: return "PublishIndirectChain";
        case VTR1_TAG_PUBLISH_PACKED_CHAIN: return "PublishPackedChain";
        default: return "unknown";
    }
}

/*
 * Feature bits a vector requires from the device: the JSON `features_u64`, every
 * `NegotiateFeatures` value in the trace, `RING_PACKED` for a packed header, and
 * `INDIRECT_DESC` whenever the trace publishes an indirect chain. `VERSION_1` is
 * mandatory for every VIRTIO 1.x device and is never treated as optional.
 */
static uint64_t vector_required_features(const jval *vec, const uint8_t *vtr1, size_t vtr1_len) {
    const jval *jfeat = jobj_get(vec, "features_u64");
    uint64_t req = 0u;
    size_t pos = 16u;

    if (jfeat != NULL && jfeat->kind == J_STR) {
        req |= (uint64_t)strtoull(jfeat->s, NULL, 16);
    }
    if (vtr1_len >= 16u && (vtr1[7] & VTR1_HEADER_RING_PACKED) != 0u) {
        req |= VQ_CONF_F_RING_PACKED;
    }
    while (vtr1_len >= 16u && pos + 4u <= vtr1_len) {
        uint8_t tag = vtr1[pos + 1u];
        uint16_t plen = rd_le16(vtr1 + pos + 2u);
        const uint8_t *p = vtr1 + pos + 4u;
        if (pos + 4u + (size_t)plen > vtr1_len) break;
        if (tag == VTR1_TAG_NEGOTIATE_FEATURES && plen == 8u) {
            req |= rd_le64(p);
        } else if (tag == VTR1_TAG_PUBLISH_INDIRECT_CHAIN) {
            req |= VQ_CONF_F_INDIRECT_DESC;
        } else if (tag == VTR1_TAG_PUBLISH_PACKED_CHAIN && plen >= 5u && p[4] != 0u) {
            req |= VQ_CONF_F_INDIRECT_DESC;
        }
        pos += 4u + (size_t)plen;
    }
    return req & ~VQ_CONF_F_VERSION_1;
}

/*
 * Per-vector step counters. They are written only when the vector passes, and
 * the caller adds them to the summary only when the vector is finally
 * accepted, so `steps_checked` / `may_dual_irq_checks` always describe exactly
 * the vectors counted in `vectors_checked`.
 */
typedef struct vec_counts {
    uint32_t steps;
    uint32_t may_dual;
} vec_counts;

/*
 * Executes and validates a single decoded `VTR1` trace against its JSON vector
 * entry. `verbose` enables stderr diagnostics; `counts_out` and
 * `fail_check_out` (name of the first failing check) may be NULL.
 */
static int run_single_vector(const vq_conf_sut_ops *ops,
                             void *user_ctx,
                             int structural_only,
                             const jval *vec,
                             const uint8_t *vtr1,
                             size_t vtr1_len,
                             uint64_t *stream_digest_out,
                             int verbose,
                             vec_counts *counts_out,
                             const char **fail_check_out) {
    const jval *j_split_off = jobj_get(vec, "consumer_split_offset");
    const jval *j_allowed = jobj_get(vec, "allowed_outcomes");
    const jval *j_strict = jobj_get(j_allowed, "oasis_strict");
    const jval *j_perm = jobj_get(j_allowed, "amb01_permissive");
    const jval *j_s_steps = jobj_get(j_strict, "steps");
    const jval *j_p_steps = jobj_get(j_perm, "steps");
    const jval *j_proj = jobj_get(vec, "projections");
    const jval *j_qapi = jobj_get(j_proj, "queue_api");
    const jval *j_guest = jobj_get(j_proj, "guest");
    const jval *j_id = jobj_get(vec, "id");

    uint32_t ram_size;
    uint32_t split_offset;
    lower_state st;
    vdiag_ctx dg;
    void *sut = NULL;
    uint8_t *expected_ram = NULL;
    uint8_t *actual_ram = NULL;
    size_t pos;
    size_t rec_idx = 0u;
    size_t step_idx = 0u;
    size_t total_pops = 0u;
    uint64_t fnv = fnv1a64_init();
    vq_conf_kick_result last_kres;
    uint32_t vec_steps = 0u;
    uint32_t vec_may_dual = 0u;
    uint32_t i;
    int rc;

    memset(&dg, 0, sizeof(dg));
    dg.verbose = verbose;
    dg.fail_check_out = fail_check_out;
    dg.vid = (j_id != NULL && j_id->kind == J_STR) ? j_id->s : "?";

    if (vtr1_len < 16u || memcmp(vtr1, "VTR1", 4u) != 0 || vtr1[4] != VTR1_VERSION) {
        vdiag(&dg, "VTR1 header", "%s", "bad magic, version, or length < 16");
        return -1;
    }
    if (vtr1[5] > 1u || vtr1[6] != VQ_CONF_DEV_QUEUE_ONLY) {
        vdiag(&dg, "VTR1 header", "transport=%u device_kind=0x%02x (expected queue_only 0xfe)",
              (unsigned)vtr1[5], (unsigned)vtr1[6]);
        return -1;
    }
    {
        const jval *jdk = jobj_get(vec, "device_kind");
        if (jdk == NULL || jdk->kind != J_STR || strcmp(jdk->s, "queue_only") != 0) {
            vdiag(&dg, "schema", "%s", "device_kind must be \"queue_only\"");
            return -1;
        }
    }
    if (j_s_steps == NULL || j_p_steps == NULL || j_s_steps->kind != J_ARR ||
        j_p_steps->kind != J_ARR || j_s_steps->len != j_p_steps->len || j_s_steps->len == 0u) {
        vdiag(&dg, "schema", "%s",
              "allowed_outcomes oasis_strict/amb01_permissive steps missing, empty, or unequal");
        return -1;
    }
    if (j_proj == NULL || j_proj->kind != J_OBJ ||
        j_qapi == NULL || j_qapi->kind != J_OBJ ||
        j_guest == NULL || j_guest->kind != J_OBJ) {
        vdiag(&dg, "schema", "%s",
              "projections, projections.queue_api, and projections.guest must be objects");
        return -1;
    }

    ram_size = rd_le32(vtr1 + 8u);
    if (ram_size == 0u) ram_size = 1048576u;
    if (ram_size < 65536u || ram_size > 16777216u) {
        vdiag(&dg, "VTR1 header", "ram_size=%" PRIu32 " outside [65536, 16777216]", ram_size);
        return -1;
    }
    {
        uint64_t tmp_split = 0u;
        if (jval_as_u64_range(j_split_off, UINT32_MAX, &tmp_split) != 0) {
            vdiag(&dg, "schema", "%s", "consumer_split_offset missing or out of uint32 range");
            return -1;
        }
        split_offset = (uint32_t)tmp_split;
    }

    memset(&st, 0, sizeof(st));
    memset(&last_kres, 0, sizeof(last_kres));
    st.dg = &dg;
    st.ram_size = ram_size;
    st.device_kind = vtr1[6];
    st.policy_flags = vtr1[7];
    st.negotiated_features = VQ_CONF_F_VERSION_1 |
                             ((st.policy_flags & VTR1_HEADER_RING_PACKED) ? VQ_CONF_F_RING_PACKED : 0u);
    st.packed_avail_wrap = 1u;

    expected_ram = (uint8_t *)malloc(ram_size);
    actual_ram = (uint8_t *)malloc(ram_size);
    st.packed_slots = (uint8_t *)calloc(65536u, 1u);
    if (expected_ram == NULL || actual_ram == NULL || st.packed_slots == NULL) {
        vdiag(&dg, "runner", "out of memory allocating 2 x %" PRIu32 " bytes", ram_size);
        free(expected_ram);
        free(actual_ram);
        free(st.packed_slots);
        return -1;
    }
    for (i = 0u; i < ram_size; ++i) {
        expected_ram[i] = vq_conf_canary_byte((uint64_t)i);
    }

    rc = ops->create(user_ctx, ram_size, &sut);
    if (rc != 0) {
        vdiag(&dg, "create callback", "failed (rc=%d) for ram_size=%" PRIu32, rc, ram_size);
        free(expected_ram);
        free(actual_ram);
        free(st.packed_slots);
        return -1;
    }
    rc = ops->write_guest_ram(sut, 0u, expected_ram, ram_size);
    if (rc != 0) {
        vdiag(&dg, "write_guest_ram callback", "failed (rc=%d) writing the initial canary fill", rc);
        ops->destroy(sut);
        free(expected_ram);
        free(actual_ram);
        free(st.packed_slots);
        return -1;
    }

    pos = 16u;
    while (pos < vtr1_len) {
        uint8_t cat, tag;
        uint16_t plen;
        const uint8_t *p;

        dg.in_step = 0;
        dg.has_record = 1;
        dg.record = rec_idx++;
        dg.step = step_idx;
        if (pos + 4u > vtr1_len) {
            vdiag(&dg, "VTR1 framing", "truncated record header at byte %zu", pos);
            goto fail;
        }
        cat = vtr1[pos];
        tag = vtr1[pos + 1u];
        plen = rd_le16(vtr1 + pos + 2u);
        pos += 4u;
        if (pos + (size_t)plen > vtr1_len) {
            vdiag(&dg, "VTR1 framing", "record payload_len=%u overruns trace (%zu bytes left)",
                  (unsigned)plen, vtr1_len - pos);
            goto fail;
        }
        p = vtr1 + pos;
        pos += (size_t)plen;

        /* Strict public conformance rule: ONLY pure GuestOp (`category == 0`) records allowed! */
        if (cat != VTR1_CAT_GUEST) {
            vdiag(&dg, "VTR1 framing", "record category=%u (only GuestOp 0 is allowed)",
                  (unsigned)cat);
            goto fail;
        }

        switch (tag) {
            case VTR1_TAG_NEGOTIATE_FEATURES:
                if (plen != 8u || st.activated) {
                    vdiag(&dg, "NegotiateFeatures", "payload_len=%u activated=%u",
                          (unsigned)plen, (unsigned)st.activated);
                    goto fail;
                }
                st.negotiated_features = rd_le64(p);
                if (st.has_qcfg) st.qcfg.features = st.negotiated_features;
                break;

            case VTR1_TAG_SETUP_QUEUE: {
                uint16_t q_idx, q_sz;
                uint64_t dgpa, agpa, ugpa;
                uint8_t en;
                if (plen != 29u) {
                    vdiag(&dg, "SetupQueue", "payload_len=%u (expected 29)", (unsigned)plen);
                    goto fail;
                }
                q_idx = rd_le16(p);
                q_sz = rd_le16(p + 2u);
                dgpa = rd_le64(p + 4u);
                agpa = rd_le64(p + 12u);
                ugpa = rd_le64(p + 20u);
                en = p[28];
                if (lower_setup_queue(&st, ops, sut, expected_ram,
                                      q_idx, q_sz, dgpa, agpa, ugpa, en) != 0) {
                    goto fail;
                }
                break;
            }

            case VTR1_TAG_ACTIVATE_DEVICE:
                if (plen != 0u) {
                    vdiag(&dg, "ActivateDevice", "payload_len=%u (expected 0)", (unsigned)plen);
                    goto fail;
                }
                st.activated = 1u;
                break;

            case VTR1_TAG_RESET_DEVICE:
                if (plen != 3u || p[0] > 1u) {
                    vdiag(&dg, "ResetDevice", "payload_len=%u (expected 3) or bad has_queue",
                          (unsigned)plen);
                    goto fail;
                }
                st.activated = 0u;
                st.has_qcfg = 0u;
                rc = ops->reset_device(sut);
                if (rc != 0) {
                    vdiag(&dg, "reset_device callback", "failed (rc=%d)", rc);
                    goto fail;
                }
                break;

            case VTR1_TAG_PUBLISH_CHAIN:
            case VTR1_TAG_PUBLISH_INDIRECT_CHAIN: {
                uint16_t q_idx, head_idx, a_flags, ue_val, rlen;
                uint8_t has_ue, n_descs;
                vtr1_desc_spec descs[256];
                const uint8_t *rptr;
                if (parse_chain_payload(p, plen, &q_idx, &head_idx, &a_flags,
                                        &has_ue, &ue_val, descs, &n_descs,
                                        &rptr, &rlen) != 0) {
                    vdiag(&dg, vtr1_tag_name(tag), "malformed chain payload (payload_len=%u)",
                          (unsigned)plen);
                    goto fail;
                }
                if (lower_split_publish(&st, ops, sut, expected_ram, head_idx, a_flags,
                                        has_ue, ue_val,
                                        (tag == VTR1_TAG_PUBLISH_INDIRECT_CHAIN) ? 1u : 0u,
                                        descs, n_descs, rptr, rlen) != 0) {
                    goto fail;
                }
                break;
            }

            case VTR1_TAG_PUBLISH_PACKED_CHAIN: {
                uint16_t buf_id, ev_off, rlen;
                uint8_t ind, ev_fl, ev_wr, n_descs, di;
                vtr1_desc_spec descs[256];
                size_t cpos;
                if (plen < 12u) {
                    vdiag(&dg, "PublishPackedChain", "payload_len=%u < 12", (unsigned)plen);
                    goto fail;
                }
                buf_id = rd_le16(p + 2u);
                ind = p[4];
                ev_fl = p[5];
                ev_off = rd_le16(p + 6u);
                ev_wr = p[8];
                n_descs = p[9];
                cpos = 10u;
                if (ind > 1u || ev_fl > 3u || ev_wr > 1u || n_descs == 0u ||
                    cpos + (size_t)n_descs * 9u + 2u > plen) {
                    vdiag(&dg, "PublishPackedChain",
                          "malformed header (indirect=%u event_flags=%u event_wrap=%u "
                          "desc_count=%u payload_len=%u)",
                          (unsigned)ind, (unsigned)ev_fl, (unsigned)ev_wr, (unsigned)n_descs,
                          (unsigned)plen);
                    goto fail;
                }
                for (di = 0u; di < n_descs; ++di) {
                    descs[di].buf_offset = rd_le32(p + cpos);
                    descs[di].len = rd_le32(p + cpos + 4u);
                    descs[di].write = p[cpos + 8u];
                    if (descs[di].write > 1u) {
                        vdiag(&dg, "PublishPackedChain", "descriptor %u write flag=%u",
                              (unsigned)di, (unsigned)descs[di].write);
                        goto fail;
                    }
                    cpos += 9u;
                }
                rlen = rd_le16(p + cpos);
                cpos += 2u;
                if (cpos + (size_t)rlen != plen) {
                    vdiag(&dg, "PublishPackedChain", "req_len=%u does not match payload_len=%u",
                          (unsigned)rlen, (unsigned)plen);
                    goto fail;
                }
                if (!st.has_qcfg) {
                    if (lower_setup_queue(&st, ops, sut, expected_ram, 0u, 16u,
                                          DEFAULT_DESC_GPA, DEFAULT_DRIVER_GPA,
                                          DEFAULT_DEVICE_GPA, 1u) != 0) {
                        goto fail;
                    }
                    st.activated = 1u;
                }
                if (lower_packed_publish(&st, ops, sut, expected_ram, buf_id, ind,
                                         ev_fl, ev_off, ev_wr, descs, n_descs,
                                         p + cpos, rlen) != 0) {
                    goto fail;
                }
                break;
            }

            case VTR1_TAG_KICK_QUEUE: {
                vq_conf_kick_result kres;
                step_match s_match;
                step_match p_match;
                const jval *s_step;
                const jval *p_step;
                const jval *s_wconf;
                const jval *p_wconf;
                uint64_t dirty_non_ring = 0u;
                uint64_t total_reported_used = 0u;
                uint32_t ci;
                int in_order;

                if (plen != 2u || step_idx >= j_s_steps->len || !st.has_qcfg) {
                    vdiag(&dg, "KickQueue",
                          "payload_len=%u, step %zu of %zu listed steps, queue configured=%u",
                          (unsigned)plen, step_idx, j_s_steps->len, (unsigned)st.has_qcfg);
                    goto fail;
                }
                dg.in_step = 1;
                in_order = (st.qcfg.features & VQ_CONF_F_IN_ORDER) != 0u;
                /* Zeroed before the callback: a device sets only what applies. */
                memset(&kres, 0, sizeof(kres));
                rc = ops->kick_and_quiesce(sut, split_offset, &kres);
                if (rc != 0) {
                    vdiag(&dg, "kick_and_quiesce callback", "failed (rc=%d)", rc);
                    goto fail;
                }
                rc = ops->read_guest_ram(sut, 0u, actual_ram, ram_size);
                if (rc != 0) {
                    vdiag(&dg, "read_guest_ram callback", "failed (rc=%d)", rc);
                    goto fail;
                }
                if (kres.num_completions > VQ_CONF_MAX_COMPLETIONS_PER_STEP) {
                    vdiag(&dg, "completions", "num_completions=%" PRIu32 " exceeds %u",
                          kres.num_completions, VQ_CONF_MAX_COMPLETIONS_PER_STEP);
                    goto fail;
                }

                s_step = j_s_steps->arr[step_idx];
                p_step = j_p_steps->arr[step_idx];
                s_wconf = jobj_get(s_step, "write_confinement");
                p_wconf = jobj_get(p_step, "write_confinement");

                /* Precedence: schema, structure, write confinement, used ring,
                 * notification, then canonical payload (see `check_step_structure`). */
                dg.policy = "oasis_strict";
                if (validate_write_confinement(s_wconf, ram_size, &dg) != 0) goto fail;
                if (check_step_structure(s_step, &kres, in_order, &s_match, &dg) != 0) goto fail;
                dg.policy = "amb01_permissive";
                if (validate_write_confinement(p_wconf, ram_size, &dg) != 0) goto fail;
                if (check_step_structure(p_step, &kres, in_order, &p_match, &dg) != 0) goto fail;
                dg.policy = NULL;

                for (ci = 0u; ci < kres.num_completions; ++ci) {
                    total_reported_used += (uint64_t)kres.completions[ci].len;
                }

                /* Audit every guest RAM byte against non-zero canary & write confinement
                 * under BOTH `oasis_strict` and `amb01_permissive` policies! */
                for (i = 0u; i < ram_size; ++i) {
                    if (actual_ram[i] != expected_ram[i]) {
                        if (!addr_in_device_ring(&st.qcfg, (uint64_t)i)) {
                            if (!addr_in_write_confinement(s_wconf, (uint64_t)i)) {
                                vdiag(&dg, "write confinement",
                                      "canary corrupted outside writable buffers at gpa=0x%"
                                      PRIx32 " (expected=0x%02x got=0x%02x)",
                                      i, (unsigned)expected_ram[i], (unsigned)actual_ram[i]);
                                goto fail;
                            }
                            if (!addr_in_write_confinement(p_wconf, (uint64_t)i)) {
                                dg.policy = "amb01_permissive";
                                vdiag(&dg, "write confinement",
                                      "canary corrupted outside writable buffers at gpa=0x%"
                                      PRIx32 " (expected=0x%02x got=0x%02x)",
                                      i, (unsigned)expected_ram[i], (unsigned)actual_ram[i]);
                                dg.policy = NULL;
                                goto fail;
                            }
                            dirty_non_ring++;
                        }
                        expected_ram[i] = actual_ram[i];
                    }
                }

                /* The driver sees only guest memory: decode the used ring. */
                if (check_step_used_ring(&st, actual_ram, &kres, &dg) != 0) goto fail;

                dg.policy = "oasis_strict";
                if (check_step_notification(s_step, &kres, &vec_may_dual, &dg) != 0) goto fail;
                dg.policy = "amb01_permissive";
                if (check_step_notification(p_step, &kres, NULL, &dg) != 0) goto fail;
                dg.policy = "oasis_strict";
                if (check_step_canonical(s_step, &kres, &s_match, structural_only, &dg) != 0) {
                    goto fail;
                }
                dg.policy = "amb01_permissive";
                if (check_step_canonical(p_step, &kres, &p_match, structural_only, &dg) != 0) {
                    goto fail;
                }
                dg.policy = NULL;

                /* Canonical-consumer accounting: OASIS §2.7.8.2 lets a device write
                 * more than `len` bytes, so structural-only mode skips it. */
                if (!structural_only && dirty_non_ring > total_reported_used) {
                    vdiag(&dg, "dirty-bytes accounting",
                          "%" PRIu64 " dirty guest bytes > sum(used.len)=%" PRIu64,
                          dirty_non_ring, total_reported_used);
                    goto fail;
                }

                /*
                 * Accumulate the response stream digest (full mode): read this step's
                 * `write_confinement` spans in listed order up to `sum(used.len)`. The
                 * spans list each completed chain's writable buffers in descriptor
                 * order, chains in completion order, so for the canonical consumer the
                 * bytes read equal the concatenated per-completion responses. The
                 * digest therefore covers EVERY completion of EVERY step, including
                 * multi-pop and multi-step vectors.
                 */
                if (!structural_only && total_reported_used > 0u) {
                    size_t wi;
                    uint64_t rem = total_reported_used;
                    for (wi = 0u; wi < s_wconf->len && rem > 0u; ++wi) {
                        const jval *sp = s_wconf->arr[wi];
                        uint64_t sgpa = 0u, slen = 0u, take;
                        if (sp == NULL || sp->kind != J_ARR || sp->len != 2u ||
                            jval_as_u64_range(sp->arr[0], (uint64_t)ram_size, &sgpa) != 0 ||
                            jval_as_u64_range(sp->arr[1], (uint64_t)ram_size, &slen) != 0) {
                            vdiag(&dg, "schema", "write_confinement[%zu] is not a [gpa, len] pair",
                                  wi);
                            goto fail;
                        }
                        take = (slen < rem) ? slen : rem;
                        if (!range_in_ram(sgpa, take, (uint64_t)ram_size)) {
                            vdiag(&dg, "schema", "write_confinement[%zu] outside guest RAM", wi);
                            goto fail;
                        }
                        fnv = fnv1a64_update(fnv, actual_ram + (size_t)sgpa, (size_t)take);
                        rem -= take;
                    }
                }

                total_pops += (size_t)kres.num_completions;
                last_kres = kres;
                step_idx++;
                vec_steps++;
                break;
            }

            default:
                /* Reject SingleViolation (`0x05`), RawRamWrite (`0x06`), HostOp, StateInjection! */
                vdiag(&dg, "VTR1 framing", "unsupported GuestOp tag 0x%02x", (unsigned)tag);
                goto fail;
        }
    }

    dg.in_step = 0;
    dg.has_record = 0;
    dg.policy = NULL;
    if (step_idx != j_s_steps->len) {
        vdiag(&dg, "step count", "trace has %zu KickQueue steps but allowed_outcomes lists %zu",
              step_idx, j_s_steps->len);
        goto fail;
    }

    /* Verify `projections.queue_api` and `projections.guest` summary invariants. */
    {
        const jval *jk = jobj_get(j_qapi, "total_kicks");
        const jval *jp = jobj_get(j_qapi, "expected_pops");
        uint64_t exp_kicks = 0u, exp_pops = 0u;
        if (jval_as_u64_range(jk, UINT32_MAX, &exp_kicks) != 0) {
            vdiag(&dg, "schema", "%s", "projections.queue_api.total_kicks missing or invalid");
            goto fail;
        }
        if (exp_kicks != (uint64_t)step_idx) {
            vdiag(&dg, "projections.queue_api", "total_kicks expected=%" PRIu64 " got=%zu",
                  exp_kicks, step_idx);
            goto fail;
        }
        if (jval_as_u64_range(jp, UINT32_MAX, &exp_pops) != 0) {
            vdiag(&dg, "schema", "%s", "projections.queue_api.expected_pops missing or invalid");
            goto fail;
        }
        if (exp_pops != (uint64_t)total_pops) {
            vdiag(&dg, "projections.queue_api", "expected_pops expected=%" PRIu64 " got=%zu",
                  exp_pops, total_pops);
            goto fail;
        }
        /* Full mode: the digest is checked for EVERY vector (single- and multi-pop). */
        if (!structural_only) {
            const jval *jfnv = jobj_get(j_qapi, "response_stream_fnv1a64");
            char got_hex[32];
            if (jfnv == NULL || jfnv->kind != J_STR) {
                vdiag(&dg, "schema", "%s",
                      "projections.queue_api.response_stream_fnv1a64 missing");
                goto fail;
            }
            snprintf(got_hex, sizeof(got_hex), "0x%016" PRIx64, fnv);
            if (strcmp(got_hex, jfnv->s) != 0) {
                vdiag(&dg, "response payload",
                      "response FNV-1a mismatch expected=%s got=%s (%zu completions over %zu "
                      "steps)",
                      jfnv->s, got_hex, total_pops, step_idx);
                goto fail;
            }
        }
    }
    {
        const jval *jfidx = jobj_get(j_guest, "final_used_idx");
        const jval *jrst = jobj_get(j_guest, "needs_reset");
        const jval *jwrap = jobj_get(j_guest, "packed_wrap_counter");
        uint64_t exp_fidx = 0u;
        if (jval_as_u64_range(jfidx, UINT16_MAX, &exp_fidx) != 0) {
            vdiag(&dg, "schema", "%s", "projections.guest.final_used_idx missing or out of u16");
            goto fail;
        }
        if ((uint16_t)exp_fidx != last_kres.final_used_idx) {
            vdiag(&dg, "projections.guest", "final_used_idx expected=%" PRIu64 " got=%u",
                  exp_fidx, (unsigned)last_kres.final_used_idx);
            goto fail;
        }
        if (jrst == NULL || jrst->kind != J_BOOL) {
            vdiag(&dg, "schema", "%s", "projections.guest.needs_reset missing or not boolean");
            goto fail;
        }
        if (jrst->b != (last_kres.needs_reset ? 1 : 0)) {
            vdiag(&dg, "projections.guest", "needs_reset mismatch expected=%s got=%s",
                  jrst->b ? "true" : "false",
                  last_kres.needs_reset ? "true" : "false");
            goto fail;
        }
        if (st.qcfg.is_packed) {
            if (jwrap == NULL || jwrap->kind != J_BOOL) {
                vdiag(&dg, "schema", "%s",
                      "projections.guest.packed_wrap_counter missing or not boolean");
                goto fail;
            }
            if (jwrap->b != (last_kres.packed_wrap_counter ? 1 : 0)) {
                vdiag(&dg, "projections.guest", "packed_wrap_counter expected=%s got=%u",
                      jwrap->b ? "true" : "false",
                      (unsigned)last_kres.packed_wrap_counter);
                goto fail;
            }
        } else if (jwrap != NULL && jwrap->kind != J_NULL) {
            vdiag(&dg, "schema", "%s",
                  "projections.guest.packed_wrap_counter must be null for split queues");
            goto fail;
        }
    }

    if (stream_digest_out != NULL) {
        *stream_digest_out = fnv;
    }
    if (counts_out != NULL) {
        counts_out->steps = vec_steps;
        counts_out->may_dual = vec_may_dual;
    }
    ops->destroy(sut);
    free(expected_ram);
    free(actual_ram);
    free(st.packed_slots);
    return 0;

fail:
    ops->destroy(sut);
    free(expected_ram);
    free(actual_ram);
    free(st.packed_slots);
    return -1;
}

/* One `framing_twins` group seen so far in a suite (heap-allocated id). */
typedef struct twin_group_entry {
    char    *group_id;
    uint64_t digest;
} twin_group_entry;

typedef struct twin_table {
    twin_group_entry *items;
    size_t            len;
    size_t            cap;
} twin_table;

static void twin_table_free(twin_table *t) {
    size_t i;
    for (i = 0; i < t->len; ++i) free(t->items[i].group_id);
    free(t->items);
    memset(t, 0, sizeof(*t));
}

static twin_group_entry *twin_table_find(const twin_table *t, const char *gid) {
    size_t i;
    for (i = 0; i < t->len; ++i) {
        if (strcmp(t->items[i].group_id, gid) == 0) return &t->items[i];
    }
    return NULL;
}

static int twin_table_add(twin_table *t, const char *gid, uint64_t digest) {
    size_t n = strlen(gid) + 1u;
    char *copy;
    if (t->len == t->cap) {
        size_t ncap = (t->cap == 0u) ? 8u : t->cap * 2u;
        twin_group_entry *ni = (twin_group_entry *)realloc(t->items, ncap * sizeof(*ni));
        if (ni == NULL) return -1;
        t->items = ni;
        t->cap = ncap;
    }
    copy = (char *)malloc(n);
    if (copy == NULL) return -1;
    memcpy(copy, gid, n);
    t->items[t->len].group_id = copy;
    t->items[t->len].digest = digest;
    t->len++;
    return 0;
}

/* Run-scoped options resolved from `vq_conf_run_opts` (NULL = defaults). */
typedef struct run_cfg {
    uint32_t check_flags;
    int      structural_only;
    int      continue_on_error;
    uint64_t supported_features;   /* 0 = no feature filter */
    int      verbose;              /* print diagnostics (0 for built-in self-tests) */
} run_cfg;

/* Run-scoped failure bookkeeping (for the `--structural-only` hint & self-tests). */
typedef struct run_state {
    uint32_t    payload_failures;  /* failures of a synthetic canonical-payload check */
    const char *first_fail_check;  /* name of the first failing check, if any */
} run_state;

static const char *sut_ops_name(const vq_conf_sut_ops *ops) {
    return (ops != NULL && ops->name != NULL) ? ops->name : "(unnamed)";
}

static int validate_sut_ops(const vq_conf_sut_ops *ops, const char *caller) {
    if (ops == NULL) {
        fprintf(stderr, "[FAIL] %s: ops must not be NULL\n", caller);
        return -1;
    }
    if (ops->create == NULL || ops->init_queue == NULL || ops->reset_device == NULL ||
        ops->write_guest_ram == NULL || ops->read_guest_ram == NULL ||
        ops->kick_and_quiesce == NULL || ops->destroy == NULL) {
        fprintf(stderr,
                "[FAIL] %s: ops (%s) has NULL callback pointer(s) "
                "(create, init_queue, reset_device, write_guest_ram, read_guest_ram, "
                "kick_and_quiesce, and destroy are all required)\n",
                caller, sut_ops_name(ops));
        return -1;
    }
    return 0;
}

static run_cfg run_cfg_from_flags(uint32_t check_flags, uint64_t supported_features) {
    run_cfg cfg;
    memset(&cfg, 0, sizeof(cfg));
    cfg.check_flags = check_flags;
    cfg.structural_only = (check_flags & VQ_CONF_CHECK_STRUCTURAL_ONLY) != 0u;
    cfg.continue_on_error = (check_flags & VQ_CONF_RUN_CONTINUE_ON_ERROR) != 0u;
    cfg.supported_features = supported_features;
    cfg.verbose = 1;
    return cfg;
}

static int run_cfg_from_opts(const vq_conf_run_opts *opts, run_cfg *out) {
    if (opts == NULL) {
        *out = run_cfg_from_flags(VQ_CONF_CHECK_FULL, 0u);
        return 0;
    }
    if (opts->struct_size != (uint32_t)sizeof(vq_conf_run_opts)) {
        fprintf(stderr, "[FAIL] vq_conf_run_opts.struct_size=%" PRIu32 " (expected %zu; "
                "initialize with VQ_CONF_RUN_OPTS_INIT)\n",
                opts->struct_size, sizeof(vq_conf_run_opts));
        return -1;
    }
    if ((opts->check_flags & ~(VQ_CONF_CHECK_STRUCTURAL_ONLY | VQ_CONF_RUN_CONTINUE_ON_ERROR)) !=
        0u) {
        fprintf(stderr, "[FAIL] vq_conf_run_opts.check_flags=0x%" PRIx32 " has unknown bits\n",
                opts->check_flags);
        return -1;
    }
    *out = run_cfg_from_flags(opts->check_flags, opts->supported_features);
    return 0;
}

/* Checks that exist only for the synthetic canonical consumer (SCHEMA.md §2.3). */
static int is_payload_check(const char *check) {
    return check != NULL &&
           (strcmp(check, "response payload") == 0 || strcmp(check, "canonical used.len") == 0 ||
            strcmp(check, "dirty-bytes accounting") == 0 ||
            strcmp(check, "framing twin digest") == 0);
}

/* Validates required top-level vector metadata fields (SCHEMA.md §3.1). */
static int validate_vector_top_level(const jval *vec, const char *vid, int verbose) {
    const jval *jring = jobj_get(vec, "ring");
    const jval *jtrans = jobj_get(vec, "transport");
    const jval *jdk = jobj_get(vec, "device_kind");
    const jval *jqsz = jobj_get(vec, "queue_size");
    const jval *jram = jobj_get(vec, "ram_size");
    const jval *jrl = jobj_get(vec, "ring_layout");
    const jval *jfeats = jobj_get(vec, "features");
    const jval *jf64 = jobj_get(vec, "features_u64");
    const jval *jcids = jobj_get(vec, "clause_ids");
    const jval *jclauses = jobj_get(vec, "clauses");
    const jval *jnote = jobj_get(vec, "note");
    uint64_t qsz = 0u, ram = 0u;
    size_t k;

    if (!jstr_is_ascii_id(vid)) {
        if (verbose) fprintf(stderr, "[FAIL] vector %s: schema: invalid vector id\n", vid);
        return -1;
    }
    if (jring == NULL || jring->kind != J_STR ||
        (strcmp(jring->s, "split") != 0 && strcmp(jring->s, "packed") != 0)) {
        if (verbose) {
            fprintf(stderr, "[FAIL] vector %s: schema: ring must be \"split\" or \"packed\"\n",
                    vid);
        }
        return -1;
    }
    if (jtrans == NULL || jtrans->kind != J_STR ||
        (strcmp(jtrans->s, "mmio_v2") != 0 && strcmp(jtrans->s, "modern_pci") != 0)) {
        if (verbose) {
            fprintf(stderr,
                    "[FAIL] vector %s: schema: transport must be \"mmio_v2\" or \"modern_pci\"\n",
                    vid);
        }
        return -1;
    }
    if (jdk == NULL || jdk->kind != J_STR || strcmp(jdk->s, "queue_only") != 0) {
        if (verbose) {
            fprintf(stderr, "[FAIL] vector %s: schema: device_kind must be \"queue_only\"\n", vid);
        }
        return -1;
    }
    if (jval_as_u64_range(jqsz, 32768u, &qsz) != 0 || qsz == 0u ||
        jval_as_u64_range(jram, 16777216u, &ram) != 0 || ram < 65536u) {
        if (verbose) {
            fprintf(stderr, "[FAIL] vector %s: schema: queue_size or ram_size out of range\n", vid);
        }
        return -1;
    }
    if (jrl == NULL || jrl->kind != J_OBJ ||
        jval_as_u64_range(jobj_get(jrl, "desc_gpa"), (uint64_t)INT64_MAX, NULL) != 0 ||
        jval_as_u64_range(jobj_get(jrl, "driver_gpa"), (uint64_t)INT64_MAX, NULL) != 0 ||
        jval_as_u64_range(jobj_get(jrl, "device_gpa"), (uint64_t)INT64_MAX, NULL) != 0) {
        if (verbose) {
            fprintf(stderr, "[FAIL] vector %s: schema: ring_layout missing or invalid\n", vid);
        }
        return -1;
    }
    if (jfeats == NULL || jfeats->kind != J_ARR ||
        jf64 == NULL || jf64->kind != J_STR || !jstr_is_hex64(jf64->s)) {
        if (verbose) {
            fprintf(stderr, "[FAIL] vector %s: schema: features or features_u64 invalid\n", vid);
        }
        return -1;
    }
    for (k = 0u; k < jfeats->len; ++k) {
        if (jfeats->arr[k] == NULL || jfeats->arr[k]->kind != J_STR) {
            if (verbose) {
                fprintf(stderr, "[FAIL] vector %s: schema: features[%zu] is not a string\n",
                        vid, k);
            }
            return -1;
        }
    }
    if (jcids == NULL || jcids->kind != J_ARR || jcids->len == 0u ||
        jclauses == NULL || jclauses->kind != J_ARR || jclauses->len != jcids->len) {
        if (verbose) {
            fprintf(stderr, "[FAIL] vector %s: schema: clause_ids/clauses missing or mismatched\n",
                    vid);
        }
        return -1;
    }
    for (k = 0u; k < jcids->len; ++k) {
        if (jval_as_u64_range(jcids->arr[k], UINT16_MAX, NULL) != 0 ||
            jclauses->arr[k] == NULL || jclauses->arr[k]->kind != J_STR) {
            if (verbose) {
                fprintf(stderr, "[FAIL] vector %s: schema: clause_ids/clauses[%zu] invalid\n",
                        vid, k);
            }
            return -1;
        }
    }
    if (jnote == NULL || jnote->kind != J_STR) {
        if (verbose) fprintf(stderr, "[FAIL] vector %s: schema: note missing or not a string\n", vid);
        return -1;
    }
    return 0;
}

static int verify_suite_jval(const vq_conf_sut_ops *ops,
                             void *user_ctx,
                             const run_cfg *cfg,
                             const jval *root,
                             vq_conf_summary *summary_inout,
                             run_state *state) {
    const jval *fver = jobj_get(root, "format_version");
    const jval *vcnt = jobj_get(root, "vector_count");
    const jval *vecs = jobj_get(root, "vectors");
    const jval *jsuite = jobj_get(root, "suite");
    const char *suite_name = (jsuite != NULL && jsuite->kind == J_STR) ? jsuite->s : "?";
    int structural_only = cfg->structural_only;
    int verbose = cfg->verbose;
    twin_table twins;
    uint32_t failed = 0u;
    size_t i;

    if (root == NULL || root->kind != J_OBJ ||
        fver == NULL || fver->kind != J_INT || fver->i != (int64_t)VQ_CONF_FORMAT_VERSION) {
        if (verbose) fprintf(stderr, "[FAIL] suite %s: unsupported format_version\n", suite_name);
        if (state != NULL && state->first_fail_check == NULL) state->first_fail_check = "schema";
        return -1;
    }
    if (vecs == NULL || vecs->kind != J_ARR || vecs->len == 0u ||
        vcnt == NULL || vcnt->kind != J_INT || vcnt->i < 0 || (size_t)vcnt->i != vecs->len) {
        if (verbose) {
            fprintf(stderr, "[FAIL] suite %s: vectors missing or vector_count mismatch\n",
                    suite_name);
        }
        if (state != NULL && state->first_fail_check == NULL) state->first_fail_check = "schema";
        return -1;
    }

    memset(&twins, 0, sizeof(twins));
    for (i = 0u; i < vecs->len; ++i) {
        const jval *vec = vecs->arr[i];
        const jval *jid = jobj_get(vec, "id");
        const jval *jb64 = jobj_get(vec, "vtrace_b64");
        const jval *jsha = jobj_get(vec, "vtrace_sha256");
        const jval *jtwin = jobj_get(vec, "twin_group");
        const jval *jnote = jobj_get(vec, "note");
        const char *vid = (jid != NULL && jid->kind == J_STR) ? jid->s : "?";
        const char *fail_check = NULL;
        uint8_t *raw = NULL;
        size_t raw_len = 0u;
        char calc_sha[65];
        uint64_t digest = 0u;
        vec_counts counts;
        int vec_ok = 1;
        size_t prev_i;

        memset(&counts, 0, sizeof(counts));
        if (vec == NULL || vec->kind != J_OBJ || jid == NULL || jid->kind != J_STR) {
            if (verbose) {
                fprintf(stderr, "[FAIL] suite %s: vector[%zu] is not an object or lacks id\n",
                        suite_name, i);
            }
            fail_check = "schema";
            vec_ok = 0;
        }
        for (prev_i = 0u; vec_ok && prev_i < i; ++prev_i) {
            const jval *pid = jobj_get(vecs->arr[prev_i], "id");
            if (pid != NULL && pid->kind == J_STR && strcmp(pid->s, vid) == 0) {
                if (verbose) {
                    fprintf(stderr, "[FAIL] suite %s: schema: duplicate vector id %s\n",
                            suite_name, vid);
                }
                fail_check = "schema";
                vec_ok = 0;
                break;
            }
        }
        if (vec_ok && validate_vector_top_level(vec, vid, verbose) != 0) {
            fail_check = "schema";
            vec_ok = 0;
        }
        if (vec_ok && (jb64 == NULL || jb64->kind != J_STR ||
                       jsha == NULL || jsha->kind != J_STR)) {
            if (verbose) {
                fprintf(stderr, "[FAIL] vector %s: schema: vtrace_b64/vtrace_sha256 missing\n",
                        vid);
            }
            fail_check = "schema";
            vec_ok = 0;
        } else if (vec_ok && base64_decode(jb64->s, &raw, &raw_len) != 0) {
            if (verbose) fprintf(stderr, "[FAIL] vector %s: schema: invalid vtrace_b64\n", vid);
            fail_check = "schema";
            vec_ok = 0;
        } else if (vec_ok) {
            sha256_hex(raw, raw_len, calc_sha);
            if (strcmp(calc_sha, jsha->s) != 0) {
                if (verbose) {
                    fprintf(stderr, "[FAIL] vector %s: schema: vtrace_sha256 expected=%s got=%s\n",
                            vid, jsha->s, calc_sha);
                }
                fail_check = "schema";
                vec_ok = 0;
            }
        }

        if (vec_ok && cfg->supported_features != 0u) {
            uint64_t missing = vector_required_features(vec, raw, raw_len) &
                               ~cfg->supported_features;
            if (missing != 0u) {
                if (verbose) {
                    fprintf(stderr, "[SKIP] vector %s requires unsupported feature(s) 0x%" PRIx64
                            "\n", vid, missing);
                }
                if (summary_inout != NULL) summary_inout->vectors_skipped++;
                free(raw);
                continue;
            }
        }

        if (vec_ok && run_single_vector(ops, user_ctx, structural_only, vec, raw, raw_len,
                                        &digest, verbose, &counts, &fail_check) != 0) {
            vec_ok = 0;
        }
        free(raw);

        if (vec_ok && jtwin != NULL && jtwin->kind != J_OBJ) {
            if (verbose) {
                fprintf(stderr, "[FAIL] vector %s: schema: twin_group is not an object\n", vid);
            }
            fail_check = "schema";
            vec_ok = 0;
        } else if (vec_ok && !structural_only && jtwin != NULL && jtwin->kind == J_OBJ) {
            const jval *jgid = jobj_get(jtwin, "group_id");
            const jval *jexp = jobj_get(jtwin, "expected_stream_fnv1a64");
            char dig_hex[32];

            snprintf(dig_hex, sizeof(dig_hex), "0x%016" PRIx64, digest);
            if (jgid == NULL || jgid->kind != J_STR ||
                jexp == NULL || jexp->kind != J_STR) {
                if (verbose) {
                    fprintf(stderr, "[FAIL] vector %s: schema: twin_group lacks group_id/"
                            "expected_stream_fnv1a64\n", vid);
                }
                fail_check = "schema";
                vec_ok = 0;
            } else if (strcmp(dig_hex, jexp->s) != 0) {
                if (verbose) {
                    fprintf(stderr, "[FAIL] vector %s: framing twin digest: mismatch (group %s) "
                            "expected=%s got=%s\n", vid, jgid->s, jexp->s, dig_hex);
                }
                fail_check = "framing twin digest";
                vec_ok = 0;
            } else {
                twin_group_entry *g = twin_table_find(&twins, jgid->s);
                if (g != NULL) {
                    if (g->digest != digest) {
                        if (verbose) {
                            fprintf(stderr, "[FAIL] vector %s: framing twin digest: mismatch "
                                    "within group %s: expected=0x%016" PRIx64 " got=%s\n",
                                    vid, jgid->s, g->digest, dig_hex);
                        }
                        fail_check = "framing twin digest";
                        vec_ok = 0;
                    }
                } else if (twin_table_add(&twins, jgid->s, digest) != 0) {
                    if (verbose) fprintf(stderr, "[FAIL] vector %s: runner: out of memory\n", vid);
                    fail_check = "runner";
                    vec_ok = 0;
                } else if (summary_inout != NULL) {
                    summary_inout->twin_groups_checked++;
                }
            }
        }

        if (!vec_ok) {
            failed++;
            if (verbose && jnote != NULL && jnote->kind == J_STR) {
                fprintf(stderr, "    spec: %s\n", jnote->s);
            }
            if (state != NULL) {
                if (state->first_fail_check == NULL) {
                    state->first_fail_check = (fail_check != NULL) ? fail_check : "unknown";
                }
                if (is_payload_check(fail_check)) state->payload_failures++;
            }
            if (summary_inout != NULL) summary_inout->vectors_failed++;
            if (!cfg->continue_on_error) {
                twin_table_free(&twins);
                return -1;
            }
            continue;
        }
        if (summary_inout != NULL) {
            summary_inout->vectors_checked++;
            summary_inout->steps_checked += counts.steps;
            summary_inout->may_dual_irq_checks += counts.may_dual;
        }
    }

    twin_table_free(&twins);
    if (summary_inout != NULL) summary_inout->suites_checked++;
    return (failed == 0u) ? 0 : -1;
}

static char *slurp_file(const char *path, size_t *len_out) {
    FILE *fp = fopen(path, "rb");
    long sz;
    char *buf;
    size_t rd;
    if (fp == NULL) return NULL;
    if (fseek(fp, 0L, SEEK_END) != 0) {
        fclose(fp);
        return NULL;
    }
    sz = ftell(fp);
    if (sz <= 0 || fseek(fp, 0L, SEEK_SET) != 0) {
        fclose(fp);
        return NULL;
    }
    buf = (char *)malloc((size_t)sz + 1u);
    if (buf == NULL) {
        fclose(fp);
        return NULL;
    }
    rd = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    if (rd != (size_t)sz) {
        free(buf);
        return NULL;
    }
    buf[rd] = '\0';
    if (len_out != NULL) *len_out = rd;
    return buf;
}

static int run_suite_file_cfg(const vq_conf_sut_ops *ops,
                              void *user_ctx,
                              const char *json_path,
                              const run_cfg *cfg,
                              vq_conf_summary *summary_inout,
                              run_state *state) {
    size_t flen = 0u;
    char *txt = slurp_file(json_path, &flen);
    jcursor cur;
    jval *root;
    int rc;

    if (txt == NULL) {
        if (cfg->verbose) fprintf(stderr, "[FAIL] suite %s: cannot read file\n", json_path);
        if (state != NULL && state->first_fail_check == NULL) state->first_fail_check = "io";
        return -1;
    }
    cur = jcursor_make(txt, flen);
    root = jparse_value(&cur);
    jskip_ws(&cur);
    if (root == NULL || cur.pos != cur.len) {
        if (cfg->verbose) {
            if (cur.too_deep) {
                fprintf(stderr, "[FAIL] suite %s: invalid JSON: nesting deeper than %u levels\n",
                        json_path, JSON_MAX_DEPTH);
            } else {
                fprintf(stderr, "[FAIL] suite %s: invalid JSON near byte %zu\n", json_path,
                        cur.pos);
            }
        }
        if (state != NULL && state->first_fail_check == NULL) state->first_fail_check = "json";
        jval_free(root);
        free(txt);
        return -1;
    }
    rc = verify_suite_jval(ops, user_ctx, cfg, root, summary_inout, state);
    jval_free(root);
    free(txt);
    return rc;
}

int vq_conf_run_suite_file(const vq_conf_sut_ops *ops,
                           void *user_ctx,
                           const char *json_path,
                           const vq_conf_run_opts *opts,
                           vq_conf_summary *summary_inout) {
    run_cfg cfg;
    if (validate_sut_ops(ops, "vq_conf_run_suite_file") != 0) return -1;
    if (json_path == NULL) {
        fprintf(stderr, "[FAIL] vq_conf_run_suite_file: json_path must not be NULL\n");
        return -1;
    }
    if (run_cfg_from_opts(opts, &cfg) != 0) return -1;
    if (summary_inout != NULL) summary_inout->check_flags = cfg.check_flags;
    return run_suite_file_cfg(ops, user_ctx, json_path, &cfg, summary_inout, NULL);
}

/* =========================================================================
 * 6. Built-in Negative Self-Tests (Proving Detector Soundness)
 * ========================================================================= */

typedef struct fault_sut_ctx {
    int corrupt_ro_byte;
    int inflate_used_len;
} fault_sut_ctx;

typedef struct fault_sut_wrap {
    void         *inner;
    fault_sut_ctx cfg;
} fault_sut_wrap;

static int fault_create(void *user_ctx, uint32_t ram_size, void **out) {
    fault_sut_wrap *w = (fault_sut_wrap *)calloc(1u, sizeof(fault_sut_wrap));
    if (w == NULL) return -1;
    w->cfg = *(const fault_sut_ctx *)user_ctx;
    if (ref_create(NULL, ram_size, &w->inner) != 0) {
        free(w);
        return -1;
    }
    *out = w;
    return 0;
}

static int fault_init(void *h, const vq_conf_queue_cfg *c) {
    return ref_init_queue(((fault_sut_wrap *)h)->inner, c);
}

static int fault_reset(void *h) {
    return ref_reset_device(((fault_sut_wrap *)h)->inner);
}

static int fault_write(void *h, uint64_t gpa, const uint8_t *src, size_t len) {
    return ref_write_guest_ram(((fault_sut_wrap *)h)->inner, gpa, src, len);
}

static int fault_read(void *h, uint64_t gpa, uint8_t *dst, size_t len) {
    return ref_read_guest_ram(((fault_sut_wrap *)h)->inner, gpa, dst, len);
}

static int fault_kick(void *h, uint32_t split_off, vq_conf_kick_result *out) {
    fault_sut_wrap *w = (fault_sut_wrap *)h;
    ref_sut *inner = (ref_sut *)w->inner;
    int rc = ref_kick_and_quiesce(w->inner, split_off, out);
    if (rc != 0) return rc;
    if (w->cfg.corrupt_ro_byte) {
        /* Corrupt untouched guest RAM outside writable descriptor spans! */
        inner->ram[0x8F00] ^= 0xFFu;
    }
    if (w->cfg.inflate_used_len && out->num_completions > 0u) {
        out->completions[0].len += 64u;
    }
    return 0;
}

static void fault_destroy(void *h) {
    fault_sut_wrap *w = (fault_sut_wrap *)h;
    if (w != NULL) {
        ref_destroy(w->inner);
        free(w);
    }
}

static const vq_conf_sut_ops G_FAULT_SUT_OPS = {
    "fault-injecting-sut",
    fault_create,
    fault_init,
    fault_reset,
    fault_write,
    fault_read,
    fault_kick,
    fault_destroy
};

int vq_conf_run_negative_selftests(uint32_t *passed_count_out) {
    uint32_t passed = 0u;

    /* 1 & 2: Verify `verify_step_policy_outcome` rejects missed MUST and spurious MUST_NOT,
     *        while accepting both `0` and `1` on MAY! */
    {
        static const char *must_json =
            "{\"allowed_verdicts\":[\"OK\"],\"expected_completions\":[{\"id\":0,\"max_writable_len\":32,\"canonical_used_len\":32}],"
            "\"notify_obligation\":\"MUST\",\"allowed_irq\":[true],\"allowed_needs_reset\":[false]}";
        static const char *must_not_json =
            "{\"allowed_verdicts\":[\"OK\"],\"expected_completions\":[],"
            "\"notify_obligation\":\"MUST_NOT\",\"allowed_irq\":[false],\"allowed_needs_reset\":[false]}";
        static const char *may_json =
            "{\"allowed_verdicts\":[\"OK\"],\"expected_completions\":[{\"id\":0,\"max_writable_len\":32,\"canonical_used_len\":32}],"
            "\"notify_obligation\":\"MAY\",\"allowed_irq\":[false,true],\"allowed_needs_reset\":[false]}";
        jcursor c1 = jcursor_make(must_json, strlen(must_json));
        jcursor c2 = jcursor_make(must_not_json, strlen(must_not_json));
        jcursor c3 = jcursor_make(may_json, strlen(may_json));
        jval *j_must = jparse_value(&c1);
        jval *j_mnot = jparse_value(&c2);
        jval *j_may = jparse_value(&c3);
        vq_conf_kick_result kr;
        const char *fail_check = NULL;
        vdiag_ctx dg;

        if (j_must == NULL || j_mnot == NULL || j_may == NULL) {
            jval_free(j_must); jval_free(j_mnot); jval_free(j_may);
            return -1;
        }
        memset(&dg, 0, sizeof(dg));
        dg.fail_check_out = &fail_check;

        memset(&kr, 0, sizeof(kr));
        kr.num_completions = 1u;
        kr.completions[0].id = 0u;
        kr.completions[0].len = 32u;

        /* Missed MUST (`irq_fired = 0`) MUST fail at notification! */
        kr.irq_fired = 0u;
        fail_check = NULL;
        if (verify_step_policy_outcome(j_must, &kr, 0, NULL, &dg) == 0 ||
            fail_check == NULL || strcmp(fail_check, "notification") != 0) {
            jval_free(j_must); jval_free(j_mnot); jval_free(j_may);
            return -1;
        }
        passed++;

        /* MAY (`allowed_irq = [false, true]`) MUST accept BOTH `0` and `1`! */
        kr.irq_fired = 0u;
        if (verify_step_policy_outcome(j_may, &kr, 0, NULL, NULL) != 0) {
            jval_free(j_must); jval_free(j_mnot); jval_free(j_may);
            return -1;
        }
        kr.irq_fired = 1u;
        if (verify_step_policy_outcome(j_may, &kr, 0, NULL, NULL) != 0) {
            jval_free(j_must); jval_free(j_mnot); jval_free(j_may);
            return -1;
        }
        passed++;

        /* Spurious MUST_NOT (`irq_fired = 1`) MUST fail at notification! */
        memset(&kr, 0, sizeof(kr));
        kr.irq_fired = 1u;
        fail_check = NULL;
        if (verify_step_policy_outcome(j_mnot, &kr, 0, NULL, &dg) == 0 ||
            fail_check == NULL || strcmp(fail_check, "notification") != 0) {
            jval_free(j_must); jval_free(j_mnot); jval_free(j_may);
            return -1;
        }
        passed++;

        jval_free(j_must);
        jval_free(j_mnot);
        jval_free(j_may);
    }

    /* 3 & 4: Verify `VTR1` category spoofing (`category = 2`) and non-`queue_only`
     *        device_kind (`0 = blk`) are both rejected at the exact VTR1 checks! */
    {
        static const char *minimal_vec =
            "{\"device_kind\":\"queue_only\",\"consumer_split_offset\":0,\"allowed_outcomes\":{"
            "\"oasis_strict\":{\"steps\":[{\"allowed_verdicts\":[\"OK\"],\"expected_completions\":[],"
            "\"write_confinement\":[],\"notify_obligation\":\"MUST_NOT\",\"allowed_irq\":[false],\"allowed_needs_reset\":[false]}]},"
            "\"amb01_permissive\":{\"steps\":[{\"allowed_verdicts\":[\"OK\"],\"expected_completions\":[],"
            "\"write_confinement\":[],\"notify_obligation\":\"MUST_NOT\",\"allowed_irq\":[false],\"allowed_needs_reset\":[false]}]}},"
            "\"projections\":{\"queue_api\":{\"total_kicks\":1,\"expected_pops\":0,"
            "\"response_stream_fnv1a64\":\"0xcbf29ce484222325\"},"
            "\"guest\":{\"final_used_idx\":0,\"packed_wrap_counter\":null,\"needs_reset\":false}}}";
        uint8_t spoof_vtr1[24] = {
            'V', 'T', 'R', '1', 1, 1, 0xFE, 0x0A,
            0x00, 0x00, 0x01, 0x00, 0, 0, 0, 0,
            2, 0x20, 4, 0, 0, 0, 0xFF, 0xFF
        };
        uint8_t non_queue_dev_vtr1[22] = {
            'V', 'T', 'R', '1', 1, 1, 0x00, 0x0A,
            0x00, 0x00, 0x01, 0x00, 0, 0, 0, 0,
            0, 0x08, 2, 0, 0, 0
        };
        jcursor cv = jcursor_make(minimal_vec, strlen(minimal_vec));
        jval *jv = jparse_value(&cv);
        const char *fail_check = NULL;
        if (jv == NULL) return -1;
        if (run_single_vector(vq_conf_reference_sut_ops(), NULL, 0, jv,
                              spoof_vtr1, sizeof(spoof_vtr1), NULL, 0, NULL, &fail_check) == 0 ||
            fail_check == NULL || strcmp(fail_check, "VTR1 framing") != 0) {
            jval_free(jv);
            return -1;
        }
        passed++;
        fail_check = NULL;
        if (run_single_vector(vq_conf_reference_sut_ops(), NULL, 0, jv,
                              non_queue_dev_vtr1, sizeof(non_queue_dev_vtr1), NULL, 0, NULL,
                              &fail_check) == 0 ||
            fail_check == NULL || strcmp(fail_check, "VTR1 header") != 0) {
            jval_free(jv);
            return -1;
        }
        jval_free(jv);
        passed++;
    }

    if (passed_count_out != NULL) *passed_count_out = passed;
    return 0;
}

static int run_directory_fault_selftests(const char *sample_suite_path,
                                         int structural_only,
                                         uint32_t *passed_inout) {
    fault_sut_ctx f1 = {1, 0};
    fault_sut_ctx f2 = {0, 1};
    run_state st1, st2, st3;
    /* The self-test devices wrap the full-featured built-in reference: keep only
     * the checking mode (no feature filter, fail-fast, quiet). */
    run_cfg cfg = run_cfg_from_flags(
        structural_only ? VQ_CONF_CHECK_STRUCTURAL_ONLY : VQ_CONF_CHECK_FULL, 0u);
    cfg.verbose = 0;
    /* Confinement and `used.len <= writable capacity` are active in BOTH modes;
     * assert the exact expected detector name so broken JSON cannot false-pass! */
    memset(&st1, 0, sizeof(st1));
    if (run_suite_file_cfg(&G_FAULT_SUT_OPS, &f1, sample_suite_path, &cfg, NULL, &st1) == 0 ||
        st1.first_fail_check == NULL || strcmp(st1.first_fail_check, "write confinement") != 0) {
        return -1;
    }
    (*passed_inout)++;
    memset(&st2, 0, sizeof(st2));
    if (run_suite_file_cfg(&G_FAULT_SUT_OPS, &f2, sample_suite_path, &cfg, NULL, &st2) == 0 ||
        st2.first_fail_check == NULL || strcmp(st2.first_fail_check, "used.len bound") != 0) {
        return -1;
    }
    (*passed_inout)++;
    /* Full mode only: payload-only corruption of the synthetic reference must be rejected. */
    if (!structural_only) {
        memset(&st3, 0, sizeof(st3));
        if (run_suite_file_cfg(vq_conf_reference_payload_mutant_sut_ops(), NULL,
                               sample_suite_path, &cfg, NULL, &st3) == 0 ||
            st3.first_fail_check == NULL ||
            (strcmp(st3.first_fail_check, "response payload") != 0 &&
             strcmp(st3.first_fail_check, "canonical used.len") != 0)) {
            return -1;
        }
        (*passed_inout)++;
    }
    return 0;
}

static int cmp_cstr(const void *a, const void *b) {
    const char * const *sa = (const char * const *)a;
    const char * const *sb = (const char * const *)b;
    return strcmp(*sa, *sb);
}

/* Growable list of suite file paths. */
typedef struct path_list {
    char  **items;
    size_t  len;
    size_t  cap;
} path_list;

static void path_list_free(path_list *pl) {
    size_t i;
    for (i = 0; i < pl->len; ++i) free(pl->items[i]);
    free(pl->items);
    memset(pl, 0, sizeof(*pl));
}

static int path_list_add(path_list *pl, const char *dir, const char *name) {
    size_t plen = (dir != NULL) ? strlen(dir) + 1u + strlen(name) + 1u : strlen(name) + 1u;
    char *p;
    if (pl->len == pl->cap) {
        size_t ncap = (pl->cap == 0u) ? 8u : pl->cap * 2u;
        char **ni = (char **)realloc(pl->items, ncap * sizeof(*ni));
        if (ni == NULL) return -1;
        pl->items = ni;
        pl->cap = ncap;
    }
    p = (char *)malloc(plen);
    if (p == NULL) return -1;
    if (dir != NULL) {
        snprintf(p, plen, "%s/%s", dir, name);
    } else {
        memcpy(p, name, plen);
    }
    pl->items[pl->len++] = p;
    return 0;
}

/* Collects `dir_path` itself (a file) or every `*.json` in it, sorted. */
static int collect_suites(const char *dir_path, path_list *pl) {
    struct stat st;
    if (stat(dir_path, &st) != 0) {
        fprintf(stderr, "[FAIL] vectors path '%s' cannot be opened: %s\n", dir_path,
                strerror(errno));
        return -1;
    }
    if (S_ISREG(st.st_mode)) {
        if (path_list_add(pl, NULL, dir_path) != 0) {
            fprintf(stderr, "[FAIL] out of memory\n");
            return -1;
        }
    } else {
        DIR *dp = opendir(dir_path);
        struct dirent *de;
        if (dp == NULL) {
            fprintf(stderr, "[FAIL] vectors directory '%s' cannot be opened: %s\n", dir_path,
                    strerror(errno));
            return -1;
        }
        while ((de = readdir(dp)) != NULL) {
            size_t nlen = strlen(de->d_name);
            if (nlen > 5u && strcmp(de->d_name + nlen - 5u, ".json") == 0) {
                if (path_list_add(pl, dir_path, de->d_name) != 0) {
                    closedir(dp);
                    fprintf(stderr, "[FAIL] out of memory\n");
                    return -1;
                }
            }
        }
        closedir(dp);
        if (pl->len > 1u) qsort(pl->items, pl->len, sizeof(char *), cmp_cstr);
    }
    if (pl->len == 0u) {
        fprintf(stderr, "[FAIL] vectors directory '%s' holds no *.json suite files\n", dir_path);
        return -1;
    }
    return 0;
}

int vq_conf_run_directory(const vq_conf_sut_ops *ops,
                          void *user_ctx,
                          const char *dir_path,
                          const vq_conf_run_opts *opts,
                          vq_conf_summary *summary_out) {
    struct timespec t0, t1;
    vq_conf_summary sum;
    path_list paths;
    run_state state;
    run_cfg cfg;
    size_t i;
    int failed = 0;

    memset(&sum, 0, sizeof(sum));
    memset(&paths, 0, sizeof(paths));
    memset(&state, 0, sizeof(state));
    if (validate_sut_ops(ops, "vq_conf_run_directory") != 0) {
        if (summary_out != NULL) *summary_out = sum;
        return -1;
    }
    if (dir_path == NULL) {
        fprintf(stderr, "[FAIL] vq_conf_run_directory: dir_path must not be NULL\n");
        if (summary_out != NULL) *summary_out = sum;
        return -1;
    }
    if (run_cfg_from_opts(opts, &cfg) != 0) {
        if (summary_out != NULL) *summary_out = sum;
        return -1;
    }
    sum.check_flags = cfg.check_flags;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    if (collect_suites(dir_path, &paths) != 0) {
        path_list_free(&paths);
        if (summary_out != NULL) *summary_out = sum;
        return -1;
    }

    if (vq_conf_run_negative_selftests(&sum.negative_selftests_passed) != 0) {
        fprintf(stderr, "[FAIL] Built-in negative self-tests failed\n");
        path_list_free(&paths);
        if (summary_out != NULL) *summary_out = sum;
        return -1;
    }

    for (i = 0u; i < paths.len; ++i) {
        if (run_suite_file_cfg(ops, user_ctx, paths.items[i], &cfg, &sum, &state) != 0) {
            fprintf(stderr, "[FAIL] suite %s failed (%s mode)\n", paths.items[i],
                    cfg.structural_only ? "structural-only" : "full");
            failed = 1;
            if (!cfg.continue_on_error) break;
        }
    }

    /*
     * The fault-injection self-tests exercise the runner's own detectors with
     * built-in devices, independent of `ops`. They run on failing runs too, so
     * `negative_selftests_passed` has the same value whether or not the device
     * under test passed.
     */
    if (run_directory_fault_selftests(paths.items[0], cfg.structural_only,
                                      &sum.negative_selftests_passed) != 0) {
        fprintf(stderr, "[FAIL] Fault-injection self-tests failed on %s\n", paths.items[0]);
        failed = 1;
    }
    path_list_free(&paths);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    sum.elapsed_seconds = (double)(t1.tv_sec - t0.tv_sec) +
                          (double)(t1.tv_nsec - t0.tv_nsec) * 1e-9;
    /* Written on failure too, so callers can read `vectors_failed` / `vectors_skipped`. */
    if (summary_out != NULL) *summary_out = sum;
    if (!failed && sum.vectors_checked == 0u) {
        fprintf(stderr, "[FAIL] No vectors were checked (%" PRIu32 " skipped by the feature "
                "filter)\n", sum.vectors_skipped);
        return -1;
    }
    if (failed || sum.vectors_failed > 0u) {
        if (!cfg.structural_only && sum.vectors_failed > 0u &&
            state.payload_failures == sum.vectors_failed) {
            fprintf(stderr,
                    "[HINT] every failure is a synthetic canonical-payload check (canonical "
                    "used.len, response digest, or dirty-byte accounting). A device whose "
                    "response bytes and used.len are device-defined should run in "
                    "structural-only mode (--structural-only / VQ_CONF_CHECK_STRUCTURAL_ONLY).\n");
        }
        return -1;
    }
    return 0;
}

int vq_conf_abi_version(void) {
    return (int)VQ_CONF_ABI_VERSION;
}

#ifndef VQ_CONF_LIBRARY_ONLY
static void print_usage(const char *prog) {
    fprintf(stderr,
            "usage: %s [--structural-only] [--continue-on-error] [--supported-features=HEX]\n"
            "          [--no-indirect] [--reference-mutation=none|payload] [VECTORS_PATH]\n"
            "\n"
            "  VECTORS_PATH                 directory of *.json suites or one suite file\n"
            "                               (default: conformance/queue/vectors next to this source)\n"
            "  --structural-only            skip the synthetic canonical payload checks\n"
            "                               (canonical_used_len, response/twin FNV-1a digests,\n"
            "                               dirty-bytes <= used.len accounting)\n"
            "  --continue-on-error          run every vector and report every failure\n"
            "                               (exit status is still 1 if any vector failed)\n"
            "  --supported-features=HEX     feature bits the device implements, e.g. 0xd20000000;\n"
            "                               vectors needing other bits are skipped ([SKIP]),\n"
            "                               not failed (0 = no filter; VERSION_1 is implied)\n"
            "  --no-indirect                skip vectors that need VIRTIO_F_INDIRECT_DESC\n"
            "                               (removes bit 28 from --supported-features, or from\n"
            "                               all known features when no mask is given)\n"
            "  --reference-mutation=payload negative demo: run the built-in synthetic reference\n"
            "                               with every response byte flipped\n",
            prog);
}

/*
 * Default vectors directory, derived from `__FILE__` (`<queue>/c/conformance_runner.c`):
 * strip the trailing `c/conformance_runner.c` and append `vectors`. Falls back to
 * the repository-root-relative `conformance/queue/vectors`.
 */
static void default_vectors_dir(char *out, size_t out_len) {
    const char *src = __FILE__;
    const char *last = strrchr(src, '/');
    const char *prev = NULL;
    const char *p;

    if (last == NULL) {
        snprintf(out, out_len, "conformance/queue/vectors");
        return;
    }
    for (p = src; p < last; ++p) {
        if (*p == '/') prev = p;
    }
    if (prev == NULL) {
        snprintf(out, out_len, "vectors");
    } else {
        snprintf(out, out_len, "%.*s/vectors", (int)(prev - src), src);
    }
}

int main(int argc, char **argv) {
    char default_dir[4096];
    const char *target = NULL;
    const vq_conf_sut_ops *ops = vq_conf_reference_sut_ops();
    vq_conf_run_opts opts = VQ_CONF_RUN_OPTS_INIT;
    vq_conf_summary sum;
    const char *mode;
    int no_indirect = 0;
    int ai;

    memset(&sum, 0, sizeof(sum));
    for (ai = 1; ai < argc; ++ai) {
        const char *arg = argv[ai];
        if (strcmp(arg, "--structural-only") == 0) {
            opts.check_flags |= VQ_CONF_CHECK_STRUCTURAL_ONLY;
        } else if (strcmp(arg, "--continue-on-error") == 0) {
            opts.check_flags |= VQ_CONF_RUN_CONTINUE_ON_ERROR;
        } else if (strcmp(arg, "--no-indirect") == 0) {
            no_indirect = 1;
        } else if (strncmp(arg, "--supported-features=", 21u) == 0) {
            const char *hex = arg + 21;
            char *endp = NULL;
            unsigned long long v;
            errno = 0;
            v = strtoull(hex, &endp, 16);
            if (*hex == '\0' || *hex == '-' || endp == NULL || *endp != '\0' || errno != 0) {
                fprintf(stderr, "[FAIL] invalid --supported-features value '%s' (hex expected)\n",
                        hex);
                print_usage(argv[0]);
                return 2;
            }
            opts.supported_features = (uint64_t)v;
        } else if (strcmp(arg, "--reference-mutation=none") == 0) {
            ops = vq_conf_reference_sut_ops();
        } else if (strcmp(arg, "--reference-mutation=payload") == 0) {
            ops = vq_conf_reference_payload_mutant_sut_ops();
        } else if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            print_usage(argv[0]);
            return 0;
        } else if (arg[0] == '-' || target != NULL) {
            print_usage(argv[0]);
            return 2;
        } else {
            target = arg;
        }
    }
    if (target == NULL) {
        default_vectors_dir(default_dir, sizeof(default_dir));
        target = default_dir;
    }
    if (no_indirect) {
        uint64_t base = (opts.supported_features != 0u) ? opts.supported_features
                                                        : VQ_CONF_F_ALL_KNOWN;
        opts.supported_features = base & ~VQ_CONF_F_INDIRECT_DESC;
    }
    mode = (opts.check_flags & VQ_CONF_CHECK_STRUCTURAL_ONLY) ? "structural-only" : "full";

    {
        struct stat tst;
        if (stat(target, &tst) != 0) {
            fprintf(stderr, "[FAIL] Vectors path not found: '%s' (pass VECTORS_PATH explicitly)\n",
                    target);
            return 1;
        }
    }

    /* Summary wording is shared with tests/run_conformance.py. */
    if (vq_conf_run_directory(ops, NULL, target, &opts, &sum) != 0) {
        fprintf(stderr, "[FAIL] %s (%s mode) on '%s': %" PRIu32 " vector(s) failed, %" PRIu32
                " passed, %" PRIu32 " skipped; %" PRIu32 " steps of passing vectors checked, %"
                PRIu32 " negative self-tests passed.\n",
                sut_ops_name(ops), mode, target, sum.vectors_failed, sum.vectors_checked,
                sum.vectors_skipped, sum.steps_checked, sum.negative_selftests_passed);
        return 1;
    }

    {
        char twin_msg[64];
        if ((sum.check_flags & VQ_CONF_CHECK_STRUCTURAL_ONLY) != 0u) {
            snprintf(twin_msg, sizeof(twin_msg), "twin-group digests skipped");
        } else {
            snprintf(twin_msg, sizeof(twin_msg), "%" PRIu32 " twin groups",
                     sum.twin_groups_checked);
        }
        printf("[PASS] %s (%s mode): checked %" PRIu32 " suites, %" PRIu32 " vectors, %" PRIu32
               " steps (%" PRIu32 " MAY dual-IRQ steps, %s, %" PRIu32
               " negative self-tests) in %.4fs.\n",
               sut_ops_name(ops), mode, sum.suites_checked, sum.vectors_checked, sum.steps_checked,
               sum.may_dual_irq_checks, twin_msg, sum.negative_selftests_passed,
               sum.elapsed_seconds);
        if (sum.vectors_skipped > 0u) {
            printf("[SKIP] %" PRIu32 " vectors skipped: they need features outside "
                   "--supported-features=0x%" PRIx64 ".\n",
                   sum.vectors_skipped, opts.supported_features);
        }
    }
    return 0;
}
#endif
