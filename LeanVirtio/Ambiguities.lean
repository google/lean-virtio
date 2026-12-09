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
# OASIS VIRTIO 1.4 Specification Ambiguity Index

Master index of all 26 formalized OASIS VIRTIO 1.4 CS01 specification ambiguities:
- `LeanVirtio.Ambiguities.Virtqueue`: `AMB-01`, `AMB-02`, `AMB-03`, `AMB-07`, `AMB-13`, `AMB-14`
- `LeanVirtio.Ambiguities.Transport`: `AMB-15`..`AMB-22`
- `LeanVirtio.Ambiguities.Console`: `AMB-CON-01`..`AMB-CON-06`
- `LeanVirtio.Ambiguities.Entropy`: `AMB-ENT-01`..`AMB-ENT-06`

See `traceability/ledgers/*.toml` and the Side-by-Side Specification Viewer for the
human-readable ambiguity catalog.
-/

module

public import LeanVirtio.Ambiguities.Virtqueue
public import LeanVirtio.Ambiguities.Transport
public import LeanVirtio.Ambiguities.Console
public import LeanVirtio.Ambiguities.Entropy
