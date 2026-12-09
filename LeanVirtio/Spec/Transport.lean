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
# LeanVirtio Transport State Machine Umbrella (Spec-Only)

Lightweight umbrella importing the OASIS VIRTIO 1.4 transport-layer specifications
(§2.1–§2.6, §2.9, §3.1–§3.4 Device Suspend/Resume, §4.1 PCI, §4.2 MMIO, §6 Reserved
Feature Bits) and their bridge into Virtqueue validation without proof modules.
-/

module

public import LeanVirtio.Spec.Features
public import LeanVirtio.Spec.Lifecycle.Status
public import LeanVirtio.Spec.Lifecycle.StateMachine
public import LeanVirtio.Spec.Lifecycle.ConfigSpace
public import LeanVirtio.Spec.Transport.QueueSlot
public import LeanVirtio.Spec.Transport.Pci
public import LeanVirtio.Spec.Transport.Mmio
public import LeanVirtio.Spec.Transport.Runtime
