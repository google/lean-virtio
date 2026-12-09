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
# LeanVirtio: Standalone OASIS VIRTIO 1.4 Specification & Proofs

Full top-level umbrella importing the complete OASIS VIRTIO 1.4 specification
(`LeanVirtio.Spec`), machine-checked proofs and non-vacuity witnesses
(`LeanVirtio.Proofs`), specification ambiguity index (`LeanVirtio.Ambiguities`),
and generic RC11 weak-memory library (`LeanVirtio.RC11`).

Consumers that only need the executable/declarative specifications (such as
the differential oracle) should import `LeanVirtio.Spec` or the layer-specific
umbrellas `LeanVirtio.Spec.Virtqueue`, `LeanVirtio.Spec.Transport`, and
`LeanVirtio.Spec.Device` directly.
-/

module

public import LeanVirtio.Spec
import all LeanVirtio.Spec
public import LeanVirtio.Proofs
import all LeanVirtio.Proofs
public import LeanVirtio.Ambiguities
import all LeanVirtio.Ambiguities
public import LeanVirtio.RC11.Basic
import all LeanVirtio.RC11.Basic
public import LeanVirtio.RC11.Relations
import all LeanVirtio.RC11.Relations
public import LeanVirtio.RC11.Consistency
import all LeanVirtio.RC11.Consistency
public import LeanVirtio.RC11.Litmus
import all LeanVirtio.RC11.Litmus
public import LeanVirtio.RC11.Robustness
import all LeanVirtio.RC11.Robustness
