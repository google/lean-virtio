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
# Virtqueue Weak-Memory Ordering Proofs Umbrella (§2.7, §2.8)
-/
module

public import LeanVirtio.Virtqueue.Ordering.Proofs.Split
import all LeanVirtio.Virtqueue.Ordering.Proofs.Split
public import LeanVirtio.Virtqueue.Ordering.Proofs.Packed
import all LeanVirtio.Virtqueue.Ordering.Proofs.Packed
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
import all LeanVirtio.Virtqueue.Ordering.Contract
import all LeanVirtio.Virtqueue.Ordering.Split
import all LeanVirtio.Virtqueue.Ordering.Packed
