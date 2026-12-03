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

public import LeanVirtio.Device.Proofs.Common
public import LeanVirtio.Device.Proofs.Entropy
public import LeanVirtio.Device.Proofs.Console
public import LeanVirtio.Device.Proofs.Bridged
public import LeanVirtio.Device.Proofs.EntropyBridged
public import LeanVirtio.Device.Proofs.ConsoleBridged
public import LeanVirtio.Device.Proofs.Witnesses
public import LeanVirtio.Device.Proofs.ConsoleWitnesses
