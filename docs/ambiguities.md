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

# OASIS VIRTIO 1.4 Specification Ambiguity Catalog

All 26 formalized specification ambiguities and errata tracked in `requirements/*.toml`
and indexed in `LeanVirtio/Ambiguities.lean`.

## Virtqueue (`LeanVirtio/Ambiguities/Virtqueue.lean`)

| ID | OASIS Sections | Summary |
| :--- | :--- | :--- |
| `AMB-01` | §2.7.4.2, §2.7.5.1, §2.7.5.2 | Zero-Length Read-Only Descriptors After Device-Writable Descriptors |
| `AMB-02` | §2.7, §2.8.1 | Single-Wrap Branch vs. Unrestricted Modular Arithmetic on Non-Power-of-Two Rings |
| `AMB-03` | §2.8.6, §2.8.17 | Mid-Chain Unavailable Descriptor Handling in Packed Scatter-Gather Lists |
| `AMB-07` | §2.7.1, §2.7.5.1, §2.7.8, §2.8.11, §2.8.15 | Ring-Part Non-Overlap, Buffer-vs-Buffer, and Buffer-vs-Ring Aliasing in Virtqueues |
| `AMB-13` | §2.7.5.1, §2.7.7.2, §2.7.8.2, §2.7.10.2, §2.7.13.3.1, §2.7.13.4.1, §2.8.14, §2.8.15, §2.8.21.1.1, §2.8.21.3.1 | Underspecified Device-Side Memory Barriers in Split and Packed Virtqueues |
| `AMB-14` | §2.7.8.3, §2.7.14, §2.8.22 | Missing Read/Acquire Barrier in Non-Normative Split Used-Ring Consumer Pseudocode |

## Transport & Lifecycle (`LeanVirtio/Ambiguities/Transport.lean`)

| ID | OASIS Sections | Summary |
| :--- | :--- | :--- |
| `AMB-15` | §4.1.4.3, §4.1.4.3.1, §4.1.4.3.2, §4.1.5.1.3, §4.2.2.2 | PCI Post-Enable Virtqueue Immutability and queue_size Upper Bound |
| `AMB-16` | §2.2.1, §2.2.2, §4.1.4.3, §4.1.5.2, §4.2.2, §4.2.3.3, §4.2.5, §6, §6.1, §6.2 | VIRTIO_F_NOTIF_CONFIG_DATA Unsupported on Virtio Over MMIO |
| `AMB-17` | §2.6.1, §2.6.1.1.1, §3.3.1, §4.1.4.3.2, §4.2.2, §4.2.2.1, §4.2.2.2 | MMIO QueueReady = 0 Stop/Re-Enable Semantics vs. VIRTIO_F_RING_RESET |
| `AMB-18` | §2.1, §2.6, §4.1.3.1, §4.1.4.3.1, §4.1.4.3.2, §4.2.2, §4.2.2.1, §4.2.2.2 | Invalid Virtqueue Configuration Timing, MMIO QueueSize Parity, and 32-Bit Control Register Bounds |
| `AMB-19` | §4.1.4.3, §4.1.4.3.1, §4.1.4.3.2 | PCI admin_queue_index and admin_queue_num Omitted from Read-Only Normative Prohibition |
| `AMB-20` | §2.6.1.2.1, §4.2.2, §4.2.2.1 | Transport and Virtqueue Reset Errata: Maximum Queue Size Wording and MMIO Register Typos |
| `AMB-21` | §2.2, §6 | Feature Bits 41 and 42 Allocation Conflict Between §2.2 and §6 (VIRTIO_F_ADMIN_VQ vs. Device-Specific) |
| `AMB-22` | §3.4.1, §3.4.2, §6, §7 | Device Suspend (§3.4) Configuration-Space Contradiction, Unnegotiated SUSPEND Behavior, Conformance Omission, and Errata |

## Console Device (§5.3) (`LeanVirtio/Ambiguities/Console.lean`)

| ID | OASIS Sections | Summary |
| :--- | :--- | :--- |
| `AMB-CON-01` | §5.3.6, §5.3.6.2, §5.3.6.2.1 | VIRTIO_CONSOLE_PORT_ADD Prose Typo vs. Canonical VIRTIO_CONSOLE_DEVICE_ADD (1) |
| `AMB-CON-02` | §2.5, §3.1.1, §5.3.4, §5.3.5, §5.3.5.1 | Pre-Init emerg_wr Write Exception vs. General §3.1.1 / §2.5 Lifecycle Gates |
| `AMB-CON-03` | §5.3.6.1, §5.3.6.2 | Device Reaction to Directional Violations and Zero-Length Descriptors on Console Queues |
| `AMB-CON-04` | §5.3.6, §5.3.6.1 | Zero-Writable-Capacity Chains on Console receiveq and control receiveq |
| `AMB-CON-05` | §5.3.6.2, §5.3.6.2.1 | Short Control-Queue Buffers on control receiveq and control transmitq |
| `AMB-CON-06` | §5.3.5, §5.3.6.2 | Multiport Control-Protocol Initialization Ordering (§5.3.5 Item 3 & §5.3.6.2) |

## Entropy Device (§5.4) (`LeanVirtio/Ambiguities/Entropy.lean`)

| ID | OASIS Sections | Summary |
| :--- | :--- | :--- |
| `AMB-ENT-01` | §2.7.5.1, §5.4.6.1, §5.4.6.2 | Device Reaction to Forbidden Device-Readable Buffers and Zero-Length Readable Descriptors |
| `AMB-ENT-02` | §2.7.8.2, §5.4.6.1, §5.4.6.2 | Mutual Unsatisfiability of Zero-Writable-Capacity Chains (1 <= used.len <= 0) |
| `AMB-ENT-03` | §2.7.8.3, §5.4.6, §5.4.6.1, §5.4.6.2 | §5.4.6 Complete-Fill Prose Contradiction vs. §5.4.6.2 Normative Partial-Fill Permission |
| `AMB-ENT-04` | §2.7.8, §2.8.3, §2.8.4, §5.4.6.2 | 32-Bit used.len Upper Bound (< 2^32) and Packed VIRTQ_DESC_F_WRITE Flag |
| `AMB-ENT-05` | §2.7.9, §2.8.8, §5.4.6.2 | Prohibiting VIRTIO_F_IN_ORDER Batch-Skipping on Partial Entropy Fills |
| `AMB-ENT-06` | §2.1.2, §2.2, §4.1.4.3.1, §4.1.4.6, §5.4.2, §5.4.3, §5.4.4 | Zero-Byte Configuration Space vs. DEVICE_NEEDS_RESET Notifications and ADMIN_VQ Indexing |
