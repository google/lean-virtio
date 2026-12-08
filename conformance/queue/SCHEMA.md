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

# LeanVirtio Conformance Suite: Wire & JSON Schema (`format_version: 2`)

This document specifies the binary `VTR1` trace envelope, deterministic
guest-RAM lowering rules, canonical response and canary formulas, and JSON
`format_version: 2` schema consumed by `c/conformance_runner.c` and
`tests/run_conformance.py`.

---

## 1. Binary `VTR1` Trace Format

Every vector embeds a Base64-encoded binary trace (`vtrace_b64`) together with
its lowercase hexadecimal SHA-256 digest (`vtrace_sha256`). All multi-byte
integers in `VTR1` are **little-endian**.

### 1.1 16-Byte File Header

| Byte Offset | Type | Field | Semantics |
| :--- | :--- | :--- | :--- |
| `0..4` | `u8[4]` | `magic` | Exact ASCII `"VTR1"` (`0x56 0x54 0x52 0x31`) |
| `4` | `u8` | `version` | `1` |
| `5` | `u8` | `transport` | `0 = mmio_v2` (OASIS §4.2.2), `1 = modern_pci` (OASIS §4.1.4) |
| `6` | `u8` | `device_kind` | `0xFE = queue_only` (device-agnostic opaque queue/cursor payload; sole value permitted in public conformance vectors) |
| `7` | `u8` | `policy_flags` | Bit `0`: `strict_oasis`, Bit `1`: `enforce_rw_order`, Bit `2`: `allow_zero_len_desc`, Bit `3`: `require_pow2`, Bit `4`: `ring_packed` |
| `8..12` | `u32` | `ram_size` | Guest physical RAM size in bytes (clamped to `[65536, 16777216]`; `0` defaults to `1048576`) |
| `12..16` | `u32` | `seed_hint` | Deterministic corpus seed identifier |

### 1.2 Record Framing & Public Conformance Invariant

Immediately following byte `16` is a sequence of variable-length records:

| Byte Offset | Type | Field | Semantics |
| :--- | :--- | :--- | :--- |
| `0` | `u8` | `category` | `0 = GuestOp` (**mandatory in public conformance vectors**; `1 = HostOp` and `2 = StateInjection` are rejected) |
| `1` | `u8` | `tag` | Public operation tag (`0x01`..`0x04`, `0x08`..`0x0B`); category and tag must agree (`0x05`..`0x07` are disallowed in public conformance vectors) |
| `2..4` | `u16` | `payload_len` | Exact byte length of payload immediately following |
| `4..4+payload_len` | `u8[]` | `payload` | Tag-specific little-endian payload |

### 1.3 Guest Operation Payloads (`category == 0`)

- **`0x01` `NegotiateFeatures` (`8` bytes)**:
  - `features: u64` — Negotiated VIRTIO feature bitmask (`1<<28 = INDIRECT_DESC`, `1<<29 = EVENT_IDX`, `1<<32 = VERSION_1`, `1<<34 = RING_PACKED`, `1<<35 = IN_ORDER`).
- **`0x02` `SetupQueue` (`29` bytes)**:
  - `queue_idx: u16`, `size: u16`, `desc_gpa: u64`, `driver_gpa: u64`, `device_gpa: u64`, `enable: u8` (`0` or `1`).
- **`0x03` `ActivateDevice` (`0` bytes)**:
  - Transitions device status to `ACKNOWLEDGE | DRIVER | FEATURES_OK | DRIVER_OK`.
- **`0x04` `PublishChain` & `0x0A` `PublishIndirectChain`**:
  - Header (`10` bytes): `queue_idx: u16`, `head_idx: u16`, `avail_flags: u16`, `has_used_event: u8` (`0` or `1`), `used_event: u16`, `desc_count: u8`.
  - Descriptor specs (`desc_count * 9` bytes): `buf_offset: u32`, `len: u32`, `write: u8` (`0 = readable`, `1 = writable`).
  - Request payload (`2 + req_len` bytes): `req_len: u16`, `req_bytes: u8[req_len]`.
- **`0x0B` `PublishPackedChain`**:
  - Header (`10` bytes): `queue_idx: u16`, `buffer_id: u16`, `indirect: u8` (`0` or `1`), `driver_event_flags: u8` (`0 = ENABLE`, `1 = DISABLE`, `2 = DESC`), `driver_event_off: u16`, `driver_event_wrap: u8` (`0` or `1`), `desc_count: u8`.
  - Descriptor specs (`desc_count * 9` bytes): `buf_offset: u32`, `len: u32`, `write: u8`.
  - Request payload (`2 + req_len` bytes): `req_len: u16`, `req_bytes: u8[req_len]`.
- **`0x08` `KickQueue` (`2` bytes)**:
  - `queue_idx: u16` — Notifies the device and runs queue processing to quiescence (producing one conformance step).
- **`0x09` `ResetDevice` (`3` bytes)**:
  - `has_queue: u8` (`0 = full device reset`, `1 = single-queue reset`), `queue_idx: u16`.

---

## 2. Deterministic Lowering, Canary Fill, & Canonical Consumer Transform

### 2.1 Non-Zero Guest-RAM Canary (`canary_byte`)

Prior to trace execution, guest physical RAM `[0, ram_size)` is initialized at
every byte address `gpa` with:

```c
uint8_t mix = (uint8_t)(gpa ^ (gpa >> 8) ^ (gpa >> 17) ^ (gpa >> 29));
uint8_t raw = (uint8_t)(0xA5u ^ mix);
uint8_t canary = (raw == 0u) ? 0xA5u : raw;
```

Because `canary != 0` everywhere, unauthorized zero-fills as well as arbitrary
overwrites outside authorized writable descriptor ranges are detected.

### 2.2 Arena Placement

- Indirect descriptor tables are allocated sequentially in `[0x8000, 0x9000)` (`16` bytes per entry, wrapping after `256` entries).
- Data buffers are placed inside `[0x9000, ram_size - 256)` at:
  `usable = max(0, (ram_size - 0x9100) - min(len, 4096))`,
  `buf_gpa = (usable == 0) ? 0x9000 : (0x9000 + (buf_offset % usable))`.

### 2.3 Canonical Queue Consumer Transform

All expected outputs in `allowed_outcomes` and `projections` (`canonical_used_len`,
`write_confinement`, `used_elements`, and `response_stream_fnv1a64`) are defined
with respect to the following deterministic, device-agnostic queue-layer test
consumer (not any VIRTIO §5 device-type parser). Given concatenated readable
request bytes `req[0..R)` and total writable chain capacity `W`:
- Effective written length: `written_len = W` (the consumer always fills the
  whole writable capacity). The vector field `consumer_split_offset == S` only
  records where a test consumer may split its write into `[0..S)` + `[S..W)`;
  the concatenated output, and therefore every expected value, is the same for
  every `S`.
- Response byte `i` (`0 <= i < written_len`) written across writable segments in descriptor order:
  `src = (R == 0) ? 0xA5 : req[i % R]`,
  `resp[i] = src ^ 0x5C ^ ((uint8_t)(i * 17))`.

### 2.4 Structural-Only Checking Mode

`--structural-only` (`VQ_CONF_CHECK_STRUCTURAL_ONLY` in the C API) ignores the
fields that are defined only by the canonical consumer of §2.3:
`expected_completions[].canonical_used_len`,
`projections.queue_api.response_stream_fnv1a64`, the `used.len` values in
`projections.queue_api.canonical_used_elems` and `projections.guest.used_elements`,
and `twin_group.expected_stream_fnv1a64`. It also drops the canonical-consumer
accounting "dirty guest bytes per step `<=` sum of `used.len`". Every other
field below stays binding; in particular `write_confinement`,
`expected_completions[].id`, `expected_completions[].max_writable_len`,
`allowed_irq`, and `allowed_needs_reset`. See [`README.md`](README.md) for the
full check matrix.

Both modes expect the device to complete every published chain inside the
`kick_and_quiesce` call of the step that published it (each step lists its
`expected_completions`). A queue that holds buffers for later, such as a
receive queue waiting for input, does not fit these vectors.

### 2.4.1 Completion Order

`expected_completions` lists a step's buffers in the order the driver made
them available. When the vector negotiates `VIRTIO_F_IN_ORDER` (bit 35), a
device must complete them in exactly that order (OASIS §2.7.9 / §2.8.8).
Without it, OASIS lets a device use buffers in any order, so runners match the
completed ids against `expected_completions` as a multiset (the per-id
`max_writable_len` / `canonical_used_len` follow the matched entry), and
compare the ids in `projections` per step as a multiset too.

### 2.5 Response Stream Digest (`response_stream_fnv1a64`)

`projections.queue_api.response_stream_fnv1a64` is the 64-bit FNV-1a digest
(`0x%016x`, offset basis `0xcbf29ce484222325`, prime `0x100000001b3`) of ONE
byte stream covering every completion of every `KickQueue` step of the vector,
in `expected_completions` order: for each completion, its `used.len` response
bytes taken across the chain's writable buffers in descriptor order. Runners check it in
full mode for every vector, including vectors with several completions per
step or several steps. The C runner reads the bytes back from guest RAM after
each step, walking that step's `write_confinement` spans in listed order up to
the step's `sum(used.len)`; each step's spans list the writable buffers of its
completed chains in completion order and descriptor order. A vector whose
chains write no bytes has the empty-stream digest `0xcbf29ce484222325`.

### 2.6 Feature Requirements and Skipping

The feature bits a vector requires from the device are the union of
`features_u64`, every `NegotiateFeatures` (`0x01`) value in its trace,
`RING_PACKED` when the `VTR1` header sets `ring_packed`, and `INDIRECT_DESC`
when the trace contains a `PublishIndirectChain` (`0x0A`) record or a
`PublishPackedChain` (`0x0B`) record with `indirect == 1`. `VERSION_1` is
mandatory and never filtered. With a non-zero supported-feature mask
(`--supported-features`, `--no-indirect`, `vq_conf_run_opts.supported_features`),
a vector requiring a bit outside the mask is skipped, never failed; a run that
skips every vector fails.

### 2.7 Notification Obligation Coverage

The 68 screened vectors (85 steps) exercise active notification flows: 83 steps
are `MUST` and 2 Split `EVENT_IDX` steps are `MAY`. No step is `MUST_NOT`, and
no step suppresses notifications through a Packed `DISABLE` or non-crossing
`DESC` driver event, so these vectors do not detect spurious interrupts.
`MUST_NOT` and suppression scenarios are covered by the Offline Trace Auditor in
`conformance/audit/` over traces recorded with `conformance/recorder/`. The
schema below still defines `MUST_NOT`, and both runners enforce it (see their
negative self-tests).

---

## 3. JSON Suite Schema (`format_version: 2`)

Each file in `vectors/*.json` is a UTF-8 JSON object:

```json
{
  "format_version": 2,
  "suite": "split_conformance",
  "spec_section": "OASIS VIRTIO 1.4 §2.7 (Split Virtqueues)",
  "lean_decl": "LeanVirtio.stepSplitQueue",
  "vector_count": 20,
  "vectors": [ ... ]
}
```

### 3.1 Vector Entry Fields

- `id` (`string`): Stable ASCII identifier (`^[a-z0-9_]+$`).
- `ring` (`"split"` | `"packed"`): Virtqueue layout mode.
- `transport` (`"mmio_v2"` | `"modern_pci"`): Lowering transport profile.
- `device_kind` (`"queue_only"`): Device-agnostic queue-layer profile (`VTR1` header `device_kind == 0xFE`) with opaque request bytes consumed by the canonical test consumer in §2.3.
- `queue_size` (`u16`), `ram_size` (`u32`), `ring_layout` (`{desc_gpa, driver_gpa, device_gpa}`).
- `features` (`string[]`), `features_u64` (`"0x..."` hex bitmask; see §2.6 for feature-based skipping).
- `consumer_split_offset` (`usize`): informational. `0`, or `0 < S < W` for vectors that exercise a consumer splitting its write at byte `S` of the writable capacity `W`. It never changes the expected values: the canonical consumer always writes `used.len = W` bytes (§2.3), and real devices ignore it (the C runner passes it to `kick_and_quiesce` unchanged).
- `vtrace_b64` (`string`), `vtrace_sha256` (`string`): Canonical `VTR1` payload and SHA-256 digest.
- `clause_ids` (`u16[]`), `clauses` (`string[]`): Exercised OASIS VIRTIO 1.4 clause identifiers from the Lean specification catalog.
- `allowed_outcomes`: Per-policy expectation wrappers under `"oasis_strict"` and `"amb01_permissive"`. Each policy maps to an object `{policy_flags, steps}` where `policy_flags` is a hex string (`"0x0b"` Split / `"0x03"` Packed for `"oasis_strict"`, `"0x06"` for `"amb01_permissive"` — the permissive reading of an OASIS ambiguity about descriptor ordering and zero-length descriptors: no strict-OASIS bit, readable-before-writable order enforced, zero-length descriptors allowed), and `steps` is an array of per-step expectation objects (a conformant device must satisfy both policies):
  - `step_index`: `0`-indexed `KickQueue` quiescence point.
  - `allowed_verdicts`: Allowed step verdicts (`["OK"]`).
  - `expected_completions`: List of `{id, max_writable_len, canonical_used_len}` in the order the buffers were made available (binding as an order only with `VIRTIO_F_IN_ORDER`; see §2.4.1).
  - `write_confinement`: Authorized guest-RAM writable intervals `[gpa, byte_len]`.
  - `notify_obligation`: `"MUST"` (`allowed_irq: [true]`), `"MUST_NOT"` (`allowed_irq: [false]`), or `"MAY"` (`allowed_irq: [false, true]` — RFC 2119 `SHOULD NOT` suppression window where both suppressing and delivering an interrupt are spec-legal).
  - `allowed_needs_reset`: Allowed `DEVICE_NEEDS_RESET` states (`[false]`).
  - `clauses` (`string[]`): OASIS VIRTIO 1.4 clause identifiers exercised by this step.
- `projections`:
  - `queue_api`: `{total_kicks, expected_pops, readable_bytes_len, writable_capacity, canonical_used_elems, response_stream_fnv1a64}` (digest defined in §2.5).
  - `guest`: `{final_used_idx, packed_wrap_counter, used_elements, needs_reset, final_notify_obligation, allowed_final_irq}`.
- `twin_group` (present in `framing_twins.json`): `{group_id, variant, logical_readable_len, logical_writable_cap, expected_stream_fnv1a64}`. All vectors sharing `group_id` must produce identical `response_stream_fnv1a64` digests.
- `note` (`string`): Human-readable OASIS section citation and scenario summary printed alongside failure diagnostics.
