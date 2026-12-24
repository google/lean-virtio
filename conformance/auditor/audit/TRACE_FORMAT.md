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

# `lv-trace-v1`: Offline VIRTIO Device Trace Format

`lv-trace-v1` is a newline-delimited JSON (JSONL) format in which a VIRTIO
device implementation records **what it already does**: register accesses it
serves, and what it observed and wrote while servicing a virtqueue.
`lv_audit.py` replays such a trace offline against the executable OASIS
VIRTIO 1.4 oracle (`lean_virtio_oracle`) and reports violations with clause
citations. Nothing in the device has to change behavior; it only logs.

The machine-readable schema is [`lv-trace-v1.schema.json`](lv-trace-v1.schema.json)
(JSON Schema draft 2020-12). `lv_audit.py validate` implements the same rules
with the Python standard library only.

## 1. General Rules

- UTF-8, one JSON object per line. Blank lines and lines whose first
  non-blank character is `#` are ignored (they still count for line numbers).
- The **first record** must be the header (`"type": "header"`).
- Every record has a `"type"` string. Unknown `type` values are a validation
  error, except `"note"` (free-form `"text"`). A note whose text starts with
  `lv-rec:` is a recorder degradation report (for example `lv-rec: snapshot capacity
  exceeded`) and becomes a `recorder.incomplete_trace` **warning** (actor `recorder`,
  so the exit code is `1` and CI sees that the recording degraded). Every other note is
  listed under `trace_notes` in the JSON report and never changes the verdict.
- Every record may carry optional `"ts"` (number or string) and `"seq"`
  (integer) fields for the producer's own correlation, plus any producer-defined
  extension keys prefixed with `x_` (for example `"x_tid": 7`); the auditor
  ignores them. `ts`, `seq`, and `x_*` extension keys are permitted on top-level
  records only (not inside nested sub-objects).
- Standard RFC 8259 JSON only (`NaN`, `Infinity`, and `-Infinity` are rejected).
- **Integers** may be written either as JSON numbers or as strings in decimal
  or `0x`-prefixed hexadecimal (`16`, `"16"`, `"0x10"`), with no surrounding
  whitespace. Use strings for 64-bit values (feature masks, GPAs) if your JSON
  library loses precision.
- **Ranges** are `[base, len]` two-element arrays or `{"addr": base, "len": len}`
  objects. Both `base` and `len` must be `< 2^64`, and `base + len` must not
  exceed `2^64`.
- Findings are reported against the **1-based line number** of the record
  that produced them.

## 2. Header Record

```json
{"type": "header", "format": "lv-trace-v1", "transport": "pci",
 "device_features": "0x130000000",
 "ram": [["0x0", "0x100000"]],
 "queues": [{"index": 0, "max_size": 8}],
 "pci": {"msix": true, "msix_vectors": 3},
 "producer": "toy-device 0.1"}
```

| Field | Req. | Meaning |
|---|---|---|
| `format` | yes | Must be `"lv-trace-v1"`. |
| `transport` | yes | `"pci"` (§4.1 common configuration) or `"mmio"` (§4.2). |
| `device_features` | yes | Feature bits **offered** by the device (up to 128 bits). |
| `ram` | yes | Guest RAM ranges. Descriptor buffers and rings must lie inside them. |
| `queues` | yes | One entry per virtqueue, ordered by `index` from 0 (see below). |
| `driver_features` | no | Negotiated feature bits. Required only for queue-only traces (no `reg` events); otherwise derived from the replayed transport state. |
| `pci` | no | `{"msix": bool, "msix_vectors": n}` (default `false`, `0`). |
| `mmio` | no | `{"device_id": n, "shm_regions": [[base, len], ...]}` (defaults `1`, no regions). `shm_regions[i]` is the shared memory region with id `i` (`SHMSel`, §4.2.2); every other id is a non-existent region. |
| `policy` | no | Oracle session policy, see §5. |
| `producer` | no | Free-form string identifying the recorder. |

Queue entry fields:

| Field | Req. | Meaning |
|---|---|---|
| `index` | yes | Virtqueue index. |
| `max_size` | yes | Maximum queue size the device reports (`queue_size` reset value on PCI, `QueueNumMax` on MMIO). `0` means "not available". |
| `size`, `desc`, `driver`, `device` | no | Configured size and descriptor / driver-area / device-area GPAs. Required only for queue-only traces; otherwise taken from the replayed transport state when the queue's first service record is seen. |
| `layout` | no | `"split"` or `"packed"`. Default: packed iff `VIRTIO_F_RING_PACKED` (bit 34) is negotiated. |

## 3. Transport Events

### 3.1 `reg`: one register access served by the device

```json
{"type": "reg", "dir": "w", "space": "common", "off": "0x14", "width": 1, "value": 15}
{"type": "reg", "dir": "r", "space": "common", "off": "0x04", "width": 4, "value": "0x1"}
```

| Field | Req. | Meaning |
|---|---|---|
| `dir` | yes | `"r"` (driver read) or `"w"` (driver write). |
| `space` | PCI: yes; MMIO: no | PCI: `"common"`, `"device"` (device-specific config), `"isr"`, `"notify"`. MMIO: `"mmio"` (default). |
| `off` | yes (except `isr`) | Byte offset inside the structure (PCI) or the MMIO register block (MMIO; device config starts at `0x100`). For `notify` it is the offset in the notification region and is informational. |
| `width` | yes (except `isr`) | Access width in bytes (1, 2, 4 or 8). |
| `value` | writes: yes; reads: no | For writes: the value the driver wrote. For reads: the value the device returned. Omit it on reads to skip the value check. |

Mapping to the oracle (`TRANSPORT_PCI_TRACE` / `TRANSPORT_MMIO_TRACE` steps):

| Record | PCI step | MMIO step |
|---|---|---|
| `common` read / write | `RC:off:w` / `WC:off:w:v` | — |
| `device` read / write | `RDC:off:w` / `WDC:off:w:v` | — |
| `isr` read | `ISR` | — |
| `notify` write | `N:w:v` | — |
| `mmio` read / write | — | `R:off:w` / `W:off:w:v` |

### 3.2 `dev`: device-originated transport events

```json
{"type": "dev", "event": "config_change", "off": 0, "data": "0100"}
{"type": "dev", "event": "needs_reset"}
{"type": "dev", "event": "queue_reset_done", "queue": 0}
{"type": "dev", "event": "suspend_done", "ok": true}
```

| `event` | Extra fields | Oracle step |
|---|---|---|
| `config_change` | `off`, `data` (hex bytes) | `UC:off:hex` (device configuration update, see §6.1) |
| `needs_reset` | — | `NR` (device sets `DEVICE_NEEDS_RESET`) |
| `used_irq` | `queue` | `SU:q` (used-buffer notification outside a `split`/`packed` record) |
| `queue_reset_done` | `queue` | `CQR:q`: the device finished the queue reset the driver requested with PCI `queue_reset` (common `0x3a`) or MMIO `QueueReset` (`0x0c0`) (`VIRTIO_F_RING_RESET`, §2.6.1). Until then the register reads `1`; afterwards both it and `queue_enable` / `QueueReady` read `0`. |
| `suspend_done` | `ok` (bool, default `true`) | `CS:1` / `CS:0`: the device completed (or failed) the suspend the driver requested by setting `SUSPEND` (`VIRTIO_F_SUSPEND`, §3.4). |
| `resume_done` | `ok` (bool, default `true`) | `CR:1` / `CR:0`: the device completed (or failed) the resume after the driver requested resume from `STATUS_SUSPENDED` (`0x1b`) by setting `DRIVER_OK` (writing `0x1f`); on success the device clears `SUSPEND` to present `0x0f` (drivers MUST NOT clear status bits, §2.1.1, §3.4). |

A device that completes a queue reset synchronously inside the register write logs
`queue_reset_done` right after that `reg` record.

A `split` / `packed` record with `"irq": true` implies `SU:<queue>`, and with
`"needs_reset": true` implies `NR` (once); do not log them twice.

## 4. Queue Service Events

One record per **service step**: the device was notified (or polled), looked
at the queue, consumed zero or more available buffers, wrote zero or more used
elements, and possibly sent a used-buffer notification. Each record maps to
exactly one `SESSION_STEP` / `SESSION_STEP_PACKED` oracle line on the session
for that queue. The oracle keeps shadow copies of descriptors and ring slots,
so every record only needs to carry **what the device read or wrote during
that step**.

### 4.1 `split` (§2.7)

```json
{"type": "split", "queue": 0,
 "avail_flags": 0, "avail_idx": 1, "used_event": 0,
 "descs": [{"idx": 0, "addr": "0x4000", "len": 16, "flags": 2, "next": 0}],
 "avail_ring": [{"slot": 0, "head": 0}],
 "used": [{"id": 0, "len": 16}],
 "dirty": [["0x4000", 16]],
 "irq": true, "needs_reset": false}
```

| Field | Req. | Meaning | Oracle token |
|---|---|---|---|
| `queue` | yes | Virtqueue index. | session id |
| `avail_flags` | no (0) | `avail->flags` value the device read. | `<avail_flags_u16>` |
| `avail_idx` | yes | `avail->idx` value the device read. | `<avail_idx_u16>` |
| `used_event` | no (0) | `used_event` value the device read (meaningful with `VIRTIO_F_EVENT_IDX`). | `<used_event_u16>` |
| `descs` | no | Descriptor-table entries the device read: `idx, addr, len, flags, next`. Needed for queue auditing (§7). | `<descs_spec>` `idx:addr:len:flags:next` |
| `indirect` | no | Indirect-table entries the device read: `idx` is the entry index inside the table; same fields as `descs`, plus optional `slot`, the descriptor-table index of the `VIRTQ_DESC_F_INDIRECT` descriptor that references the table. | `slot@idx:addr:len:flags:next`; without `slot`, `<descs_spec>` with `idx + 32768` |
| `avail_ring` | no | Avail-ring entries read: `slot` (ring position, `idx % size`) and `head`. Needed for queue auditing (§7). | `<avail_ring_spec>` `slot:head` |
| `used` | no | Used elements written, in ring order: `id`, `len`. | `<used_obs_spec>` `id:len` |
| `dirty` | no | Guest ranges the device wrote **into buffers** (not ring metadata). Absent means "not observed" (write confinement is then not checked, §7); `[]` means "observed, nothing written". | `<dirty_ranges_spec>` `addr:len` |
| `irq` | no (false) | Device sent a used-buffer notification at the end of the step. | `<irq_fired>` |
| `needs_reset` | no (false) | Device has `DEVICE_NEEDS_RESET` set after the step. | `<needs_reset>` |
| `driver_violated` | no (false) | Producer's own knowledge that the driver broke the protocol (e.g. fault injection). Latched by the oracle. | `<driver_violated>` |

### 4.2 `packed` (§2.8)

```json
{"type": "packed", "queue": 0,
 "event_off_wrap": 0, "event_flags": 0,
 "descs": [{"slot": 0, "addr": "0x4000", "len": 16, "id": 0, "flags": "0x82"}],
 "used": [{"id": 0, "len": 16}],
 "dirty": [["0x4000", 16]],
 "irq": true}
```

| Field | Req. | Meaning | Oracle token |
|---|---|---|---|
| `queue` | yes | Virtqueue index. | session id |
| `event_off_wrap`, `event_flags` | no (0) | Driver event suppression structure (`desc_event_off`/wrap and `desc_event_flags`) the device read. | `<event_off_wrap_u16> <event_flags_u16>` |
| `kick` | no | Notification data of the triggering notification, `{"off": n, "wrap": 0|1}` (with `VIRTIO_F_NOTIFICATION_DATA`). | `<kick_off_wrap_spec>` |
| `descs` | no | Ring descriptors the device read: `slot, addr, len, id, flags`. | `slot:addr:len:id:flags` |
| `indirect` | no | Indirect-table entries: `slot` (ring slot of the indirect descriptor), `idx` (entry index), `addr, len, id, flags`. | `slot@idx:addr:len:id:flags` |
| `used` | no | Used descriptors written: `id`, `len`, optional `slots` (ring slots the chain occupied). | `id:len[:slots]` |
| `dirty`, `irq`, `needs_reset`, `driver_violated` | no | As for `split`. | as for split |

### 4.3 Session lifecycle

- A queue's oracle session is created (`SESSION_INIT[_PACKED]`) on that queue's
  first service record, using the configuration from the header or, if absent,
  from the replayed transport state (`queue_size`, `queue_desc`,
  `queue_driver`, `queue_device`, negotiated features).
- A driver write of `0` to the device status register (with exact transport width:
  `1` byte on PCI, `4` bytes on MMIO) triggers device reset and frees all
  sessions; the next service record re-creates them from the new configuration.
- A `queue_reset_done` event frees that queue's session only when the transport
  actually had a queue reset in progress for that queue; the next service record
  after the driver re-enables the queue opens a fresh one. Pausing a queue via
  `SUSPEND` or MMIO `QueueReady = 0` preserves its session and ring cursors.
- **Queue-service gate.** When the trace records the transport from a device status
  write on, every service record is checked against the replayed transport state first
  (matching `canStepBridgedQueue` in `LeanVirtio/Spec/Transport/Runtime.lean`). A record that consumes or
  completes buffers, writes guest memory or notifies while:
  - `DEVICE_NEEDS_RESET` or `FAILED` is latched in device status is a device `error`
    (`queue_service_after_needs_reset` / `queue_service_after_failed`,
    `lifecycle.status.device_operational_and_needs_reset`);
  - `DRIVER_OK` is not set is a device `error` `queue_service_before_driver_ok`
    (`lifecycle.status.device_operational_and_needs_reset`, §3.1.1: "The device MUST NOT
    consume buffers or send any used buffer notifications to the driver before
    DRIVER_OK");
  - the queue is not enabled (`queue_enable` / `QueueReady` is `0`: never enabled since
    the last reset, or reset since) or a queue reset is still in progress is a device
    `error` `queue_service_while_disabled` (`pci.common.queue_size_and_enable` /
    `mmio.queue.size_ready_and_post_enable_immutability`, §4.2.2.2: "The device MUST NOT
    access virtqueue contents when QueueReady is zero");
  - the device is suspending (`0x0f -> 0x1f`, before `suspend_done`) allows draining
    already in-flight completions (`used`/`dirty`/`irq`) on an enabled queue when no new
    buffers are consumed, while new buffer consumption (`descs`/`avail_ring`/`kick`) is
    a device `error` `queue_service_while_suspending`
    (`lifecycle.suspend.device_drain_before_suspended`, §3.4.2);
  - the device is fully suspended (`STATUS_SUSPENDED`, `0x1b`) or resuming
    (`0x1b -> 0x1f`, before `resume_done`) is a device `error`
    (`queue_service_while_suspended` / `queue_service_while_resuming`,
    `lifecycle.suspend.device_quiescence_and_deferred_config_irq`, §3.4.2).

  Rejected records are not sent to the queue oracle and do not destroy live sessions.
  Queue-only traces (no `reg` events) are not gated.

## 5. Policy (`header.policy`)

| Field | Default | Oracle bit |
|---|---|---|
| `strict_oasis` | `true` | bit 0 |
| `enforce_rw_order` | `true` | bit 1 |
| `allow_zero_len_desc` | `true` | bit 2 |
| `require_pow2` | `false` | bit 3 |

`allow_zero_len_desc` is a policy, not an OASIS rule: OASIS VIRTIO 1.4 states no rule
against zero-length descriptors, so the default `true` accepts them. Set it to `false`
for an opt-in strict policy under which a chain with a zero-length buffer descriptor is
a driver fault for the oracle (§6.4).

## 6. What Is Checked

| Layer | Check | Oracle source |
|---|---|---|
| Transport | Every `reg` read value equals the value the Lean transport model returns at that point, for model-determined registers (§6.1). | `TRANSPORT_*_TRACE` `R:<v>` tags |
| Transport | The header's `device_features` is a valid OASIS VIRTIO 1.4 offer for the transport (§6.2). | `TRANSPORT_FEATURE_NEGOTIATE` |
| Transport | Driver accesses the model rejects (`E:<TAG>`) are reported as driver-side findings. | `TRANSPORT_*_TRACE` `E:` tags |
| Queue | Service only after `DRIVER_OK`, on an enabled queue, outside a queue reset or suspend (§4.3). | `TRANSPORT_*_TRACE` status and queue state |
| Queue | Write confinement (`dirty` inside device-writable buffers), `used.len` ≤ writable capacity, used ids are in flight, in-order rules, needs-reset latching, must/must-not notification obligations, chain well-formedness. | `SESSION_STEP[_PACKED]` `VERDICT` lines |

### 6.1 Value-checked registers

PCI common configuration: `device_feature_select`, `device_feature`,
`driver_feature_select`, `driver_feature`, `config_msix_vector`, `num_queues`,
`device_status`, `queue_select`, `queue_size`,
`queue_msix_vector`, `queue_enable`, `queue_desc`, `queue_driver`,
`queue_device`, the ISR status, and `queue_reset` (`0x3a`). MMIO: `MagicValue`,
`Version`, `DeviceID`, `DeviceFeatures`, `QueueNumMax`, `QueueReady`,
`InterruptStatus`, `Status`, `QueueReset` (`0x0c0`), and the shared
memory discovery
registers `SHMLenLow`, `SHMLenHigh`, `SHMBaseLow`, `SHMBaseHigh` (`0x0b0`..`0x0bc`):
for a region id written to `SHMSel` (`0x0ac`) that is not in header
`mmio.shm_regions`, §4.2.2 gives a length of -1 and a base of `0xffffffffffffffff`, so
each of the four reads must return `0xffffffff`. Other reads (device-specific
configuration, `queue_notify_off`, notification data, vendor id) are replayed for access
legality but their values are device-specific and not compared.

For PCI `config_generation` (§4.1.4.3.1) and MMIO `ConfigGeneration` (§4.2.2.1),
the auditor checks for a change without assuming a reset value or increment size.
If the driver reads data changed by a `config_change`, the next recorded generation
must differ from the one recorded before the update (`config_generation_not_changed`).
The earlier byte must be known from a read, write or update. A data read without
a value uses the last known byte. A reset clears the history.

PCI considers updates since the last data read. MMIO also tracks unread bytes
across a multi-read snapshot. Updates before the driver's first device config
read need not advance the generation. Suspended updates take effect on successful
resume. A generation read without a value ends the current snapshot but raises no
obligation. The auditor does not check for unrecorded updates or require MMIO
generation values to stay constant between updates.

A read-value mismatch cites a requirement only when a ledger sentence states the
value the device must present for that register, for example `device_feature`
(`pci.common.feature_selectors`) or the MSI-X vectors
(`pci.msix.vector_mapping_and_delivery`). A `queue_enable` read that should be `0`
cites `pci.common.device_reset_and_sync`. Other registers get no requirement and rule id
`pci.common.read_value.<register>` or `mmio.regs.read_value.<register>`. These include
the feature and queue selectors, the ring address registers `queue_desc_*`,
`queue_driver_*` and `queue_device_*`, and MMIO `DeviceID`, `DeviceFeatures`,
`QueueNumMax`, `QueueReady` and the four SHM registers (the ledger states the SHM
sentinel only inside the driver-actor `mmio.regs.width_align_direction_and_selectors`).
Such a finding never cites an unrelated requirement.

A `config_msix_vector` / `queue_msix_vector` read that returns `NO_VECTOR` (`0xffff`)
where the model maps a vector is **not** a violation: mapping an event to a vector "could
fail", and §4.1.5.1.2 requires the device to report that failure by returning
`NO_VECTOR`. It is reported as a `note` with reason `msix_vector_mapping_failed`
(`pci.msix.vector_mapping_and_delivery`). The admin queue registers `admin_queue_index`
(`0x3c`) and `admin_queue_num` (`0x3e`) are replayed for access legality only.

### 6.2 Device feature offer and recovery

When a trace has `reg` events, the auditor asks the oracle whether the header's
`device_features` is a valid offer (`TRANSPORT_FEATURE_NEGOTIATE`, `devOk`). The rules
are those of `deviceOfferedFeaturesValid`: the offer includes `VIRTIO_F_VERSION_1`, and
it sets only bits OASIS VIRTIO 1.4 defines for the transport. Those bits are device-type
bits 0..23 and 50..127 and the §6 reserved bits 28, 29, 32..36, 38, 40 and 43, plus 37,
39 and 41 on PCI.

- **Valid offer.** `lifecycle.features.device_offered_and_features_ok` and
  `lifecycle.features.version_1_required` count as exercised.
- **Bits 41 / 42 (ambiguity AMB-21).** §2.2 allocates feature bits 41 and 42 to the
  device type (historically `VIRTIO_NET_F_GUEST_RSC4` / `_RSC6`), while §6 defines bit 41
  as the PCI-only `VIRTIO_F_ADMIN_VQ` and the feature model excludes bit 42 (and bit 41
  on MMIO). Offering such a bit is a `note` with reason
  `device_offered_ambiguous_features` and `ambiguity_ids: ["AMB-21"]`, not a violation;
  `lv_audit.py audit --strict-amb21` reports it as an error instead. The bit is masked
  for the transport replay as below, and a driver that accepts only such offered bits
  gets a `note` (`features_ok_rejected_ambiguous`) instead of a warning.
- **Bits not defined for the transport**, for example bit 31, or `VIRTIO_F_ADMIN_VQ`
  (bit 41) on MMIO when not covered by AMB-21. Removing these bits must leave a valid
  offer. The auditor then reports one
  device error at the header line. It has reason `device_offered_invalid_features`,
  requirement `lifecycle.features.device_offered_and_features_ok`, `invalid_bits` and
  `model_device_features`. The rest of the trace is replayed against the offer without
  those bits:
  - A driver that accepts only valid bits still reaches `FEATURES_OK` in the model. No
    `features_ok_rejected` warning blames the driver.
  - Queue configuration writes are audited normally, with no cascade of
    `QCFG_DISALLOWED` rejections. The queue sessions open with the configured ring
    addresses, so later `split` / `packed` records are still audited instead of
    failing `SESSION_INIT` with `overlapping_ring_areas`.
  - A `device_feature` / `DeviceFeatures` read that presents exactly the declared offer,
    invalid bits included, is not reported again.
  - A driver that accepts an invalid bit is still reported: `features_ok_rejected`,
    actor `driver`. Its message distinguishes bits the device never offered from bits
    the device offered although they are invalid for the transport
    (`invalid_offered_bits`).
- **Other invalid offers**, for example an offer without `VIRTIO_F_VERSION_1`, reason
  `device_offer_missing_version_1`. These are reported as a device error with no
  recovery. A rejected `FEATURES_OK` is then a `note` with reason
  `features_ok_rejected_invalid_offer`, actor `device`, not a driver warning. Later
  queue configuration is replayed without `FEATURES_OK`.

#### Driver accepts a bit that was not offered, and the device keeps `FEATURES_OK`

The model rejects `FEATURES_OK` (`FOK_REJ`) when the accepted driver features contain a
bit outside the (model) offer. A device that silently masks the bit and keeps
`FEATURES_OK` set would otherwise turn every later step into a cascade: `QCFG_DISALLOWED`
warnings for the queue configuration, Status and `QueueReady` read mismatches, and queue
sessions that never open. The auditor recovers like this:

- It reports the two primary findings:
  - at the `FEATURES_OK` write, a driver warning `features_ok_rejected` with
    `unoffered_bits` (requirement `lifecycle.features.driver_subset_and_deps`: the driver
    MUST NOT accept a feature which the device did not offer);
  - at the next Status read, a device error `read_value_mismatch` (requirement
    `lifecycle.features.device_offered_and_features_ok`, §2.2.2: otherwise the device
    MUST fail to set `FEATURES_OK`), naming the bits the device never offered.
- Recovery applies only when all of these hold: the rejection is caused by unoffered
  bits, the next Status read after the `FEATURES_OK` write (before any reset) shows
  `FEATURES_OK` (bit 3) set, and the model accepts `FEATURES_OK` once the driver feature
  writes since the last reset are masked to the offer. A device that does fail
  `FEATURES_OK` is replayed unchanged and gets no finding.
- The transport steps are then replayed with those driver feature writes masked to the
  offer (`driver_features & offered`, `model_driver_features` on the warning). All other
  steps take their tags from that replay, so queue configuration is audited normally and
  the queue sessions open with the masked features (also when the header gives
  `driver_features`). Later queue bugs are still reported.
- If the unoffered bits are bits the device itself offered but that are invalid for the
  transport (the recovery above), the device keeping `FEATURES_OK` is consistent with its
  own offer: only the driver warning and the device-offer error are reported.

### 6.3 Used-buffer notification findings

`missed_must_irq` queue findings cite the ring's used-buffer notification
requirement:

- `packed.notify.event_suppression_protocol` (clause 35, §2.8.10) on a packed ring;
- `split.notify.dev_used_event_idx` (clause 20, §2.7.7.2) on a split ring with
  `VIRTIO_F_EVENT_IDX`;
- `split.notify.dev_used_no_event_idx` (clause 19, §2.7.7.2) on a split ring without it.

The finding's `rule_id`, `requirement`, `primary_clause` and `section` carry that
requirement. The oracle verdict's own `clauses` still list the consumer-contract
clause 63, whose catalog section is §2.7.8.2. Every queue finding carries `event_idx`
(bit 29 of the features its session was opened with), so `lv_explain` and `scorecard.py`
apply the same rule without guessing; see `conformance/auditor/explain/SCORECARD_FORMAT.md` §3.

`spurious_must_not_irq` is only emitted when zero descriptors were completed since the
previous check (`completedSinceCheck == 0`, not active suppression). The auditor reports it
as the oracle no-progress contract `queue.contract.spurious_irq_without_completion`
(no `requirement`, `primary_clause` or `section`), leaving the raw verdict `clauses`
(including clause 63) unchanged. `lv_explain` emits a `contract` citation (`unmapped`)
with no OASIS sentence quote, and `scorecard.py` marks clause 63 violated without marking
any notification requirement (`*.should_not`, `MUST`, or `packed.notify.*`) or OASIS
sentence violated.

### 6.4 Zero-length descriptor policy findings

With `policy.allow_zero_len_desc` false (an opt-in strict policy; the default is `true`),
the oracle rejects a chain that
contains a zero-length buffer descriptor as fault `20` (`policyZeroLenDescriptor`, reason
token `invalid_buffer_range`). Its verdict puts the ring's writable-after-readable clause
in slot 0 (`split.framing.writable_after_readable` §2.7.4.2, or
`packed.sg.writable_after_readable` §2.8.17) as a stand-in. That rule has nothing to do
with zero-length descriptors, so the auditor drops the stand-in from the finding's
`clauses`, and the finding has `rule_id` `queue.policy.zero_len_descriptor`, no
`requirement`, no `primary_clause` or `section`, and `policy: "allow_zero_len_desc"`.
The severity follows the oracle outcome as for any driver fault (a warning when the
device did not answer with `DEVICE_NEEDS_RESET`, a note when it did). `lv_explain` cites
the policy (citation kind `policy`, mapping `unmapped`), and `scorecard.py` lists the
finding under `unattributed_findings`, never as a violated requirement.

### 6.5 Notifications under suppression (`--note-should-not`)

While the driver suppresses used-buffer notifications, the oracle obligation is `may`:
Split OASIS §2.7.7.2 says the device `SHOULD NOT` notify, while Packed §2.8.10 describes
suppression without an explicit `SHOULD NOT`. In both cases the driver `MUST` handle
spurious notifications. Such a step conforms, so by default nothing is reported.
With `lv_audit.py audit --note-should-not`, every conformant step that completed buffers and
notified (`irq: true`) under an active suppression state adds a finding with
severity `note` (never an error; the verdict and exit code do not change), reason
`notification_under_suppression`, the corresponding requirement
(`split.notify.dev_used_no_event_idx.should_not`, `split.notify.dev_used_event_idx.should_not`,
or `packed.notify.event_suppression_protocol`), `primary_clause` from §6.3, and a
`suppression` string naming the state:

- split, no `VIRTIO_F_EVENT_IDX`: `avail_flags` has `VIRTQ_AVAIL_F_NO_INTERRUPT` set;
- split, `VIRTIO_F_EVENT_IDX`: the step did not cross `used_event`;
- packed: `event_flags` is `RING_EVENT_FLAGS_DISABLE`, or `RING_EVENT_FLAGS_DESC` with
  the descriptor event not crossed.

## 7. Evidence Requirements (Capability Table)

A trace only supports the checks whose evidence it carries. Missing evidence is reported
as **insufficient evidence** (rule id `recorder.incomplete_trace`, actor `recorder`),
never as a device violation, and the JSON report carries `incomplete_evidence: true` and
human-readable `incomplete_notes`.

| To audit | The trace must contain | If it is missing |
|---|---|---|
| Transport (register values, status machine, queue-service gate) | **every** register access from the device reset (status write `0`) on, plus every used-buffer notification (`dev used_irq` or `irq: true`) | Dropped writes desynchronise the model and are reported as violations of whichever side the model then disagrees with; a read of `InterruptStatus` / ISR with the used-buffer bit set in a trace with no notification events at all is a `missing_irq_evidence` warning. Without any status write the queue-service gate is skipped. |
| Queue service (used ids, `used.len`, notifications, ordering) | `descs` (and `indirect`) + `avail_ring` (split) for every buffer before or in the record that completes it, plus `used` | A record that completes buffers when its queue session has seen no `descs` (or, on a split ring, no `avail_ring`) is a `missing_descriptor_evidence` warning, and that queue is not audited until it is reset. |
| Write confinement (`*.desc.no_write_readable`, `consumer.contract.dirty_outside_writable`) | `dirty` on every record that completes buffers (`[]` if nothing was written) | The step is audited without confinement: `confinement_unobserved: true` on the verdict and the report, and the confinement clauses are never counted as exercised. |
| Recorder health | the recorder's `note` records | Every `lv-rec:` note is a `recorder_note` warning. |

## 8. Limitations

- **Device-level semantics** (§5.x device types) are not audited. The
  `DEVICE_*_TRACE` oracle commands drive the device reference model with
  explicit stimulus (e.g. which payload to deliver), so an offline trace from an
  arbitrary device cannot be mapped onto them without the auditor choosing
  device behavior.
- **Device-specific configuration space size** is fixed at 64 bytes
  (`configSpaceSize = 64`) in `TRANSPORT_PCI_TRACE` (`space: "device"`, offsets
  `0x00..0x3f`) and `TRANSPORT_MMIO_TRACE` (offsets `0x100..0x13f`). Accesses or
  `config_change` events reaching past byte 64 are rejected by the transport
  model with `E:CFG_OOB`.
- Split `indirect` entries without `slot` go to **one** shared shadow indirect
  table per queue, so entries of several simultaneously in-flight indirect
  tables with the same entry index overwrite each other. Producers should emit
  `slot` (the bundled recorder does): the oracle then keeps one table per
  indirect descriptor and looks up each chain's table through the indirect
  descriptor its chain ends in. A chain uses its keyed table when it has one,
  else the shared table. A `descs` entry that rewrites a descriptor drops its
  keyed table, unless the descriptor is still indirect with the same table
  `addr` and `len`; then the table is kept and new keyed entries replace those
  with the same `idx`. A recorder that reuses a table address should therefore
  emit the table's entries again, keyed, when it reads them. Mixing keyed and
  unkeyed entries on one queue works, but a keyed table kept this way hides
  unkeyed entries for its chain.
- Ring metadata writes (used ring, used index, event fields) are not part of
  `dirty`; the oracle reconstructs them from `used`.
- `dirty` must list every buffer write; a recorder that diffs memory cannot see
  same-value writes or writes outside the snapshotted regions.
- Queue reset (`VIRTIO_F_RING_RESET`) and suspend/resume are audited at the transport
  level (register values, `queue_reset_done` / `suspend_done` / `resume_done` legality,
  and the queue-service gate). The device's drain behaviour during suspend is not
  checked beyond that gate.
- `TRANSPORT_*_TRACE` evaluates a whole step list per request, so the auditor
  replays the transport prefix once per session creation (to derive the queue
  configuration) and once at the end of the trace (to check every step).
- Interrupt delivery is checked as observed by the trace order: a register
  read logged before the `irq` it races with is compared against the
  pre-interrupt model state.
- Only the oracle commands listed above are used; observations that no oracle
  command accepts (e.g. device-specific configuration values, shared memory
  contents, notification coalescing timing) are outside v1.
- An invalid device feature offer is only checked for traces with `reg` events,
  and only offers whose sole defect is bits not defined for the transport are
  recovered (§6.2). A driver that accepts such a bit (or any bit the device did not
  offer) fails `FEATURES_OK` in the model; its later queue configuration is replayed
  without `FEATURES_OK` unless the trace shows that the device kept `FEATURES_OK` (§6.2).
