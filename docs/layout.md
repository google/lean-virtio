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

# Repository Layout & Module Architecture

`lean-virtio` separates the **trusted specification surface** (`LeanVirtio/Spec/`)
from its **machine-checked proofs and witnesses** (`LeanVirtio/Proofs/`), its
**OASIS specification ambiguity catalog** (`LeanVirtio/Ambiguities/`), its
**generic RC11 memory model** (`LeanVirtio/RC11/`), and its **executable oracle
and reflection tooling** (`LeanVirtio/Oracle/`, `LeanVirtio/Tools/`).

## Layering & Mirroring Rules

1. **Strict Acyclic Specification DAG**:
   `Trace.Attr` / `RC11` → `Spec.{Basic,Features}` → `Spec.Lifecycle.*` & `Spec.Virtqueue.*` → `Spec.Transport.*` → `Spec.Device.*`.
   `LeanVirtio.lean` imports `Spec`, `Proofs`, `Ambiguities`, and `RC11`, and never imports `Oracle` or `Tools`.
2. **Trusted Spec Surface (`Spec/` vs. `Proofs/`)**:
   `LeanVirtio/Spec/` holds executable (`Bool`/`Except`) and declarative (`Prop`/`inductive`)
   specifications. Some checks have local equivalence proofs next to their definitions.
   `LeanVirtio/Proofs/` groups proofs by specification area. Each authored public
   theorem states one normative obligation or is marked `@[oasis_helper]`;
   supporting invariants are private or `@[oasis_helper]`, and concrete
   witnesses may be private or public (`@[oasis_helper]`).
3. **Per-Device Symmetry & Mandatory Certification ([Rule S4](../tools/lint/README.md#rules-s1s5), [Device Guide](device-spec-guide.md))**:
   Every concrete device `<Dev>` under `LeanVirtio/Spec/Device/<Dev>/` provides:
   - `LeanVirtio/Spec/Device/<Dev>/Protocol.lean` (including a public `DeviceSpec` + `DeviceContract`) and `Runtime.lean`
   - `LeanVirtio/Proofs/Device/<Dev>/Protocol.lean` and `Runtime.lean` (including a closed, axiom-clean `theorem ... : DeviceCertified <dev>Spec <dev>Contract` enforced by Rule S4e)
   - `LeanVirtio/Proofs/Witnesses/Device/<Dev>.lean` (`pos_<dev>_*` and `neg_<dev>_*`)
   - `LeanVirtio/Ambiguities/<Dev>.lean`
4. **Generated Artifacts**:
   Uncommitted generated outputs live strictly in `.lake/`, `build/` (`export.json`, `sentences.json`,
   `trace.json`), and `dist/` (`index.html`).
