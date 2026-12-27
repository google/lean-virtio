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
# Split Virtqueue Proofs Umbrella (§2.7)
-/
module

public import LeanVirtio.Proofs.Virtqueue.Split.Chain
import all LeanVirtio.Proofs.Virtqueue.Split.Chain
public import LeanVirtio.Proofs.Virtqueue.Split.Layout
import all LeanVirtio.Proofs.Virtqueue.Split.Layout
public import LeanVirtio.Proofs.Virtqueue.Split.Indirect
import all LeanVirtio.Proofs.Virtqueue.Split.Indirect
public import LeanVirtio.Proofs.Virtqueue.Split.Notification
import all LeanVirtio.Proofs.Virtqueue.Split.Notification
public import LeanVirtio.Proofs.Virtqueue.Split.NotificationConformance
import all LeanVirtio.Proofs.Virtqueue.Split.NotificationConformance
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
