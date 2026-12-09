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
# LeanVirtio Specification Umbrella (Trusted Spec Surface)

Spec-only umbrella importing every OASIS VIRTIO 1.4 specification layer
(Virtqueue, Lifecycle & Transport, Chapter 5 Devices) without proof modules.
Intended for the executable oracle and external verifiers.
-/

module

public import LeanVirtio.Spec.Virtqueue
public import LeanVirtio.Spec.Transport
public import LeanVirtio.Spec.Device
