/-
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
-/

/-
# Transport & Lifecycle Specification Ambiguities (`AMB-15`..`AMB-22`)

Curated entrypoint importing the OASIS VIRTIO 1.4 transport and lifecycle
ambiguity theorems and constructive witnesses:
- `AMB-15` (§4.1.4.3, §4.2.2.2): PCI post-enable virtqueue immutability and `queue_size` upper bound
- `AMB-16` (§2.9, §4.2.2, §6): `VIRTIO_F_NOTIF_CONFIG_DATA` unsupported on MMIO
- `AMB-17` (§2.6, §4.2.2.2): MMIO `QueueReady = 0` cursor-preserving pause vs. `VIRTIO_F_RING_RESET`
- `AMB-18` (§4.1.4.3, §4.2.2.2): Invalid virtqueue config timing, MMIO `QueueSize` parity, and 32-bit register bounds
- `AMB-19` (§4.1.4.3.1): PCI `admin_queue_index` / `admin_queue_num` read-only enforcement
- `AMB-20` (§2.4, §2.6, §4.2.2): Transport & virtqueue reset errata (max queue size wording and MMIO typos)
- `AMB-21` (§2.2, §6): Feature bits 41 and 42 allocation conflict (`VIRTIO_F_ADMIN_VQ` vs. device-specific)
- `AMB-22` (§3.4): Device Suspend config-space contradiction, unnegotiated `SUSPEND` behavior, and deferred config IRQ
-/

module

public import LeanVirtio.Proofs.Lifecycle
public import LeanVirtio.Proofs.Transport.Pci
public import LeanVirtio.Proofs.Transport.Mmio
public import LeanVirtio.Proofs.Transport.Runtime
public import LeanVirtio.Proofs.Witnesses.Transport
