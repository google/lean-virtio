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

public import LeanVirtio.Virtqueue.Packed.Proofs.Index
import all LeanVirtio.Virtqueue.Packed.Proofs.Index
public import LeanVirtio.Virtqueue.Packed.Proofs.Chain
import all LeanVirtio.Virtqueue.Packed.Proofs.Chain
public import LeanVirtio.Virtqueue.Packed.Proofs.Layout
import all LeanVirtio.Virtqueue.Packed.Proofs.Layout
public import LeanVirtio.Virtqueue.Packed.Proofs.Indirect
import all LeanVirtio.Virtqueue.Packed.Proofs.Indirect
public import LeanVirtio.Virtqueue.Packed.Proofs.Notification
import all LeanVirtio.Virtqueue.Packed.Proofs.Notification
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
import all LeanVirtio.Core.Basic
import all LeanVirtio.Core.Features
import all LeanVirtio.Virtqueue.Common
import all LeanVirtio.Virtqueue.Packed.Spec
