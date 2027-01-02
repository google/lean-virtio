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
Shared Constructive Witness Fixtures for Chapter 5 Device Witnesses
(`witnessRam`, `witnessPol`, `sentinelMem`), allowing per-device witness modules
(`Entropy`, `Console`, ...) to compile in parallel without importing one another.
-/

module

public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream

public section

namespace LeanVirtio.Device.Witnesses

open LeanVirtio

@[expose] def witnessRam : RamLayout :=
  { ranges := [{ addr := 0x100000000, len := 0x100000 }] }

@[expose] def witnessPol : QueuePolicy := QueuePolicy.oasisStrict

@[expose] def sentinelMem : ByteMem := fun _ => 0xEE

end LeanVirtio.Device.Witnesses
