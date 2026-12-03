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
# Virtqueue Feature Flags

Negotiated feature flags affecting Virtqueue configuration (§2.7.5.3, §2.7.7, §2.8).
-/
module

public import LeanVirtio.Core.Attr
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr

@[expose] public section

namespace LeanVirtio

/-- Negotiated feature flags affecting Virtqueue configuration (§2.7.5.3, §2.7.7, §2.8). -/
structure VqFeatures where
  indirectDesc : Bool := false
  eventIdx     : Bool := false
  ringPacked   : Bool := false
  inOrder      : Bool := false
  deriving DecidableEq, Repr, Inhabited

attribute [oasis_condition "VIRTIO_F_INDIRECT_DESC"] VqFeatures.indirectDesc
attribute [oasis_condition "VIRTIO_F_EVENT_IDX"] VqFeatures.eventIdx
attribute [oasis_condition "VIRTIO_F_RING_PACKED"] VqFeatures.ringPacked
attribute [oasis_condition "VIRTIO_F_IN_ORDER"] VqFeatures.inOrder

end LeanVirtio
