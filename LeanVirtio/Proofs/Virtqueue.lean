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
# Virtqueue Proofs & Ambiguity Witnesses Umbrella (§2.7, §2.8)
-/
module

public import LeanVirtio.Proofs.Basic
public import LeanVirtio.Ambiguities.Virtqueue
public import LeanVirtio.Proofs.Witnesses.Virtqueue
public import LeanVirtio.Proofs.Witnesses.VirtqueueStateMachine
public import LeanVirtio.Proofs.Witnesses.VirtqueueNegative
public import LeanVirtio.Proofs.Virtqueue.Split
public import LeanVirtio.Proofs.Virtqueue.Packed
public import LeanVirtio.Proofs.Virtqueue.Consumer
public import LeanVirtio.Proofs.Virtqueue.StateMachine
public import LeanVirtio.Proofs.Virtqueue.Consumer.Contracts
public import LeanVirtio.Proofs.Virtqueue.Consumer.ContractsAdequacy
public import LeanVirtio.Proofs.Virtqueue.Ordering
public meta import LeanVirtio.Trace.Attr
import LeanVirtio.Spec.Basic
import LeanVirtio.Spec.Features
import LeanVirtio.Spec.Virtqueue.Common
import LeanVirtio.Spec.Virtqueue.Split
import LeanVirtio.Spec.Virtqueue.Packed
import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import LeanVirtio.Spec.Virtqueue.StateMachine.Device
import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import LeanVirtio.Spec.Virtqueue.Ordering.Contract
import LeanVirtio.Spec.Virtqueue.Ordering.Split
import LeanVirtio.Spec.Virtqueue.Ordering.Packed
import LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
