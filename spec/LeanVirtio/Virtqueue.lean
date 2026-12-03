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
# LeanVirtio Virtqueue Specification Umbrella (Spec-Only)

Lightweight umbrella importing the full OASIS VIRTIO 1.4 Split (§2.7) and
Packed (§2.8) Virtqueue executable and declarative specifications without
heavyweight proof modules. Intended for the differential oracle and external
verifiers that only need the specification definitions.
-/
module

public import LeanVirtio.Core.Attr
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
public import LeanVirtio.Core.Basic
import all LeanVirtio.Core.Basic
public import LeanVirtio.Core.Features
import all LeanVirtio.Core.Features
public import LeanVirtio.Virtqueue.Common
import all LeanVirtio.Virtqueue.Common
public import LeanVirtio.Virtqueue.Split.Spec
import all LeanVirtio.Virtqueue.Split.Spec
public import LeanVirtio.Virtqueue.Packed.Spec
import all LeanVirtio.Virtqueue.Packed.Spec
public import LeanVirtio.Virtqueue.Consumer.ByteStream
import all LeanVirtio.Virtqueue.Consumer.ByteStream
public import LeanVirtio.Virtqueue.State.QueueState
import all LeanVirtio.Virtqueue.State.QueueState
public import LeanVirtio.Virtqueue.State.Driver
import all LeanVirtio.Virtqueue.State.Driver
public import LeanVirtio.Virtqueue.State.Device
import all LeanVirtio.Virtqueue.State.Device
public import LeanVirtio.Virtqueue.State.Coupled
import all LeanVirtio.Virtqueue.State.Coupled
public import LeanVirtio.Virtqueue.Consumer.Contracts
import all LeanVirtio.Virtqueue.Consumer.Contracts
public import LeanVirtio.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Virtqueue.Consumer.WorkerTrace
public import LeanVirtio.Virtqueue.Ordering.Contract
import all LeanVirtio.Virtqueue.Ordering.Contract
public import LeanVirtio.Virtqueue.Ordering.Split
import all LeanVirtio.Virtqueue.Ordering.Split
public import LeanVirtio.Virtqueue.Ordering.Packed
import all LeanVirtio.Virtqueue.Ordering.Packed
