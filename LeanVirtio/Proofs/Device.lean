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
# Device Specification Proofs & Witnesses Umbrella (Phase 3)

Re-exports all pure Lean 4 proofs and constructive witnesses for the Phase 3
Device Framework and OASIS VIRTIO 1.4 §5.4 Entropy Device.
-/

module

public import LeanVirtio.Proofs.Device.Framework
public import LeanVirtio.Proofs.Device.Contract
public import LeanVirtio.Proofs.Device.Entropy.Protocol
public import LeanVirtio.Proofs.Device.Console.Protocol
public import LeanVirtio.Proofs.Device.Runtime
public import LeanVirtio.Proofs.Device.Entropy.Runtime
public import LeanVirtio.Proofs.Device.Console.Runtime
public import LeanVirtio.Proofs.Witnesses.Device.Entropy
public import LeanVirtio.Proofs.Witnesses.Device.Console
