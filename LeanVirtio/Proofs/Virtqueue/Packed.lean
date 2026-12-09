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
# Packed Virtqueue Proofs Umbrella (§2.8)
-/
module

public import LeanVirtio.Proofs.Virtqueue.Packed.Index
import all LeanVirtio.Proofs.Virtqueue.Packed.Index
public import LeanVirtio.Proofs.Virtqueue.Packed.Chain
import all LeanVirtio.Proofs.Virtqueue.Packed.Chain
public import LeanVirtio.Proofs.Virtqueue.Packed.Layout
import all LeanVirtio.Proofs.Virtqueue.Packed.Layout
public import LeanVirtio.Proofs.Virtqueue.Packed.Indirect
import all LeanVirtio.Proofs.Virtqueue.Packed.Indirect
public import LeanVirtio.Proofs.Virtqueue.Packed.Notification
import all LeanVirtio.Proofs.Virtqueue.Packed.Notification
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Packed
