<!--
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
-->

# Out-of-Tree Lean Specification Mutation Suites

`tools/mutation/` contains standalone CLI engines that mutate `LeanVirtio/Spec/` in isolated temporary copies (never modifying tracked files) and verify that `LeanVirtio/Proofs/` and `lean_virtio_oracle` kill every non-equivalent specification relaxation.

## Engines

| Script | Target Layer | Mutation Families |
| :--- | :--- | :--- |
| `relaxation.py` | Virtqueue (`LeanVirtio/Spec/Virtqueue/`) | Ported reference mutants (`M*`), single-conjunct drops (`S*`), paired `Bool`+`Prop` relaxations (`P*`) |
| `transport.py` | Lifecycle & Transport (`LeanVirtio/Spec/Lifecycle/`, `LeanVirtio/Spec/Transport/`) | Conjunct drops (`S*`), paired `Bool`+`Prop` relaxations (`P*`), oracle scenarios (`M*`), static/kernel hygiene audit |
| `device.py` | Chapter 5 Devices (`LeanVirtio/Spec/Device/`) | Conjunct drops (`S*`), paired `Bool`+`Prop` relaxations (`P*`), oracle scenarios (`M*`), static/kernel hygiene audit |

## Usage

```bash
# Fast validation (static hygiene + mutant anchor verification, no full rebuild)
python3 -B tools/mutation/transport.py --validate-only
python3 -B tools/mutation/device.py --validate-only

# Run selected mutants out-of-tree in /tmp
python3 -B tools/mutation/relaxation.py --mutants M00_NOTIFY_ON_ZERO_USED --workers 4
python3 -B tools/mutation/transport.py --hygiene-only
python3 -B tools/mutation/device.py --hygiene-only

# Unit tests for the mutation engines
python3 -B -m unittest discover -s tools/mutation/tests -v
```
