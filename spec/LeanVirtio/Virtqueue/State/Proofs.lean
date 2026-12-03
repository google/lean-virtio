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
# Stateful & Coupled Driver-Device Virtqueue Proofs Umbrella (§2.7, §2.8)
-/
module

public import LeanVirtio.Virtqueue.State.Proofs.QueueState
import all LeanVirtio.Virtqueue.State.Proofs.QueueState
public import LeanVirtio.Virtqueue.State.Proofs.DriverDevice
import all LeanVirtio.Virtqueue.State.Proofs.DriverDevice
public import LeanVirtio.Virtqueue.State.Proofs.SplitDriverDevice
import all LeanVirtio.Virtqueue.State.Proofs.SplitDriverDevice
public import LeanVirtio.Virtqueue.State.Proofs.PackedDriverDevice
import all LeanVirtio.Virtqueue.State.Proofs.PackedDriverDevice
public import LeanVirtio.Virtqueue.State.Proofs.ProtocolCompleteness
import all LeanVirtio.Virtqueue.State.Proofs.ProtocolCompleteness
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
import all LeanVirtio.Core.Basic
import all LeanVirtio.Core.Features
import all LeanVirtio.Virtqueue.Common
import all LeanVirtio.Virtqueue.Split.Spec
import all LeanVirtio.Virtqueue.Packed.Spec
import all LeanVirtio.Virtqueue.State.QueueState
import all LeanVirtio.Virtqueue.State.Driver
import all LeanVirtio.Virtqueue.State.Device
import all LeanVirtio.Virtqueue.State.Coupled
import all LeanVirtio.Virtqueue.Consumer.Contracts
import all LeanVirtio.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Virtqueue.Ordering.Contract
import all LeanVirtio.Virtqueue.Ordering.Split
import all LeanVirtio.Virtqueue.Ordering.Packed
