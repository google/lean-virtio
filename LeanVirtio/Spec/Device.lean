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
# LeanVirtio Device Specification Umbrella (Spec-Only)

Lightweight umbrella importing the OASIS VIRTIO 1.4 Chapter 5 device-layer
framework (`Device.Common`), §5.3 Console Device (`Device.Console`), §5.4 Entropy
Device (`Device.Entropy`), generic transport-bridged device execution
(`Device.Bridged`), and PCI/MMIO bridged device instantiations
(`Device.EntropyBridged`, `Device.ConsoleBridged`) without proof modules.
-/

module

public import LeanVirtio.Spec.Device.Framework
public import LeanVirtio.Spec.Device.Contract
public import LeanVirtio.Spec.Device.Entropy.Protocol
public import LeanVirtio.Spec.Device.Console.Protocol
public import LeanVirtio.Spec.Device.Runtime
public import LeanVirtio.Spec.Device.Entropy.Runtime
public import LeanVirtio.Spec.Device.Console.Runtime
