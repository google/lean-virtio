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

public import LeanVirtio.Trace.Attr
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
public import LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Basic
public import LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Features
public import LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Common
public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
import all LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
public import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
public import LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
public import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
public import LeanVirtio.Spec.Virtqueue.StateMachine.SplitNotify
import all LeanVirtio.Spec.Virtqueue.StateMachine.SplitNotify
public import LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
public import LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
public import LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
public import LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
public import LeanVirtio.Spec.Virtqueue.Ordering.Packed
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed
