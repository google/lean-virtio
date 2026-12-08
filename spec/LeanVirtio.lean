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

Full top-level umbrella importing all OASIS VIRTIO 1.4 specifications,
strong characterization proofs, and ambiguity/non-vacuity witnesses.

Consumers that only need the executable/declarative specifications (such as
the differential oracle) should import the spec-only umbrellas
`LeanVirtio.Virtqueue`, `LeanVirtio.Transport`, and `LeanVirtio.Device` directly.
-/
module

public import LeanVirtio.Virtqueue
import all LeanVirtio.Virtqueue
public import LeanVirtio.Virtqueue.Proofs
import all LeanVirtio.Virtqueue.Proofs
public import LeanVirtio.Transport
import all LeanVirtio.Transport
public import LeanVirtio.Transport.Proofs
import all LeanVirtio.Transport.Proofs
public import LeanVirtio.Device
import all LeanVirtio.Device
public import LeanVirtio.Device.Proofs
import all LeanVirtio.Device.Proofs
public import LeanVirtio.Memory.RC11.Basic
import all LeanVirtio.Memory.RC11.Basic
public import LeanVirtio.Memory.RC11.Relations
import all LeanVirtio.Memory.RC11.Relations
public import LeanVirtio.Memory.RC11.Consistency
import all LeanVirtio.Memory.RC11.Consistency
public import LeanVirtio.Memory.RC11.Litmus
import all LeanVirtio.Memory.RC11.Litmus
public import LeanVirtio.Memory.RC11.Robustness
import all LeanVirtio.Memory.RC11.Robustness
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
import all LeanVirtio.Virtqueue.State.Proofs.DriverDevice
import all LeanVirtio.Transport.Lifecycle
import all LeanVirtio.Transport.ConfigSpace
import all LeanVirtio.Transport.Bridge
import all LeanVirtio.Transport.Pci
import all LeanVirtio.Transport.Mmio
import all LeanVirtio.Transport.BridgedRuntime
import all LeanVirtio.Device.Common
import all LeanVirtio.Device.Entropy
import all LeanVirtio.Device.Console
import all LeanVirtio.Device.Bridged
import all LeanVirtio.Device.EntropyBridged
import all LeanVirtio.Device.ConsoleBridged
