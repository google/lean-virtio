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
# §5.3 Console Device Specification Ambiguities (`AMB-CON-01`..`AMB-CON-06`)

Curated entrypoint importing the OASIS VIRTIO 1.4 §5.3 Console ambiguity
theorems and constructive witnesses:
- `AMB-CON-01` (§5.3.6, §5.3.6.2): `VIRTIO_CONSOLE_PORT_ADD` prose typo vs. canonical `VIRTIO_CONSOLE_DEVICE_ADD` (1)
- `AMB-CON-02` (§5.3.4, §5.3.5.1): Pre-init `emerg_wr` write exception vs. §3.1.1 / §2.5 lifecycle gates
- `AMB-CON-03` (§5.3.6.1): Device reaction to directional violations and zero-length descriptors
- `AMB-CON-04` (§5.3.6.1): Zero-writable-capacity chains on `receiveq` and `control_rx`
- `AMB-CON-05` (§5.3.6.2): Short control-queue buffers on `control_rx` and `control_tx`
- `AMB-CON-06` (§5.3.5, §5.3.6.2): Multiport control-protocol initialization ordering
-/

module

public import LeanVirtio.Proofs.Device.Console.Protocol
public import LeanVirtio.Proofs.Device.Console.Runtime
public import LeanVirtio.Proofs.Witnesses.Device.Console
