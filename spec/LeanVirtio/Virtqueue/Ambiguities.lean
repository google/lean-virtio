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
# Formal Ambiguity Characterization & Positive/Negative Witnesses

Umbrella importing all OASIS VIRTIO 1.4 specification ambiguity witnesses
(`AMB-01`–`AMB-03`) and positive/negative non-vacuity witnesses.
-/
module

public import LeanVirtio.Virtqueue.Ambiguities.AMB_01
import all LeanVirtio.Virtqueue.Ambiguities.AMB_01
public import LeanVirtio.Virtqueue.Ambiguities.AMB_02
import all LeanVirtio.Virtqueue.Ambiguities.AMB_02
public import LeanVirtio.Virtqueue.Ambiguities.AMB_03
import all LeanVirtio.Virtqueue.Ambiguities.AMB_03
public import LeanVirtio.Virtqueue.Ambiguities.Witnesses
import all LeanVirtio.Virtqueue.Ambiguities.Witnesses
public import LeanVirtio.Virtqueue.Ambiguities.QueueWitnesses
import all LeanVirtio.Virtqueue.Ambiguities.QueueWitnesses
public import LeanVirtio.Virtqueue.Ambiguities.NegativeWitnesses
import all LeanVirtio.Virtqueue.Ambiguities.NegativeWitnesses
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
import all LeanVirtio.Core.Basic
import all LeanVirtio.Core.Features
import all LeanVirtio.Virtqueue.Common
import all LeanVirtio.Virtqueue.Split.Spec
import all LeanVirtio.Virtqueue.Packed.Spec
import all LeanVirtio.Virtqueue.State.QueueState
