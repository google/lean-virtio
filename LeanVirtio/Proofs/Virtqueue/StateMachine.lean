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

public import LeanVirtio.Proofs.Virtqueue.StateMachine.Queue
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Queue
public import LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
import all LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Split
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Split
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnership
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnership
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipCoupling
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipCoupling
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedReplay
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedReplay
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipPublish
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipPublish
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipComplete
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipComplete
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipSim
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipSim
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Completeness
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Completeness
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed
