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
# §5.4 Entropy Device Specification Ambiguities (`AMB-ENT-01`..`AMB-ENT-06`)

Curated entrypoint importing the OASIS VIRTIO 1.4 §5.4 Entropy ambiguity
theorems and constructive witnesses:
- `AMB-ENT-01` (§5.4.6.1, §2.7.5.1): Device reaction to forbidden device-readable and zero-length readable buffers
- `AMB-ENT-02` (§5.4.6.1, §5.4.6.2): Mutual unsatisfiability of zero-writable-capacity chains (`1 ≤ used.len ≤ 0`)
- `AMB-ENT-03` (§5.4.6, §5.4.6.2): Complete-fill prose contradiction vs. normative partial-fill permission
- `AMB-ENT-04` (§2.7.8, §2.8.4, §5.4.6.2): 32-bit `used.len` upper bound (`< 2^32`) and Packed `VIRTQ_DESC_F_WRITE`
- `AMB-ENT-05` (§2.7.9, §2.8.8, §5.4.6.2): Prohibiting `VIRTIO_F_IN_ORDER` batch-skipping on partial entropy fills
- `AMB-ENT-06` (§5.4.4, §2.1.2, §4.1.4.3): Zero-byte config space vs. `DEVICE_NEEDS_RESET` notifications and `ADMIN_VQ`
-/

module

public import LeanVirtio.Proofs.Device.Entropy.Protocol
public import LeanVirtio.Proofs.Device.Entropy.Runtime
public import LeanVirtio.Proofs.Witnesses.Device.Entropy
