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
import all LeanVirtio.Proofs.Basic
public import LeanVirtio.Ambiguities.Virtqueue
public import LeanVirtio.Proofs.Witnesses.Virtqueue
public import LeanVirtio.Proofs.Witnesses.VirtqueueStateMachine
public import LeanVirtio.Proofs.Witnesses.VirtqueueNegative
import all LeanVirtio.Ambiguities.Virtqueue
import all LeanVirtio.Proofs.Witnesses.Virtqueue
import all LeanVirtio.Proofs.Witnesses.VirtqueueStateMachine
import all LeanVirtio.Proofs.Witnesses.VirtqueueNegative
public import LeanVirtio.Proofs.Virtqueue.Split
import all LeanVirtio.Proofs.Virtqueue.Split
public import LeanVirtio.Proofs.Virtqueue.Packed
import all LeanVirtio.Proofs.Virtqueue.Packed
public import LeanVirtio.Proofs.Virtqueue.Consumer
import all LeanVirtio.Proofs.Virtqueue.Consumer
public import LeanVirtio.Proofs.Virtqueue.StateMachine
import all LeanVirtio.Proofs.Virtqueue.StateMachine
public import LeanVirtio.Proofs.Virtqueue.Consumer.Contracts
import all LeanVirtio.Proofs.Virtqueue.Consumer.Contracts
public import LeanVirtio.Proofs.Virtqueue.Consumer.ContractsAdequacy
import all LeanVirtio.Proofs.Virtqueue.Consumer.ContractsAdequacy
public import LeanVirtio.Proofs.Virtqueue.Ordering
import all LeanVirtio.Proofs.Virtqueue.Ordering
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
import all LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
