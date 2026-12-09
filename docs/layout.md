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

## Directory Tree

```text
lean-virtio/
├── README.md                     # Overview, quick start, links into docs/
├── CONTRIBUTING.md  LICENSE
├── lakefile.toml  lean-toolchain  lake-manifest.json
│
├── LeanVirtio.lean               # Full umbrella: Spec + Proofs + Ambiguities + RC11
├── LeanVirtio/
│   ├── Spec.lean                 # Spec-only umbrella (trusted spec surface)
│   ├── Spec/                     # ONLY definitions (+ minimal definitional instances / termination)
│   │   ├── Basic.lean            # Architectural constants, GPA ranges, RamLayout
│   │   ├── Features.lean         # §2.2 & §6 feature bits, TransportKind, VqFeatures
│   │   ├── Lifecycle/            # §2.1 status, §2.4 reset, §2.5 config, §2.9 notify, §3 init/suspend
│   │   │   ├── Status.lean
│   │   │   ├── StateMachine.lean
│   │   │   └── ConfigSpace.lean
│   │   ├── Virtqueue.lean        # Spec-only Virtqueue umbrella
│   │   ├── Virtqueue/            # §2.7 Split, §2.8 Packed, state machines, consumer, ordering
│   │   │   ├── Common.lean  Split.lean  Packed.lean
│   │   │   ├── StateMachine/{Queue,Driver,Device,ClosedLoop}.lean
│   │   │   ├── Consumer/{ByteStream,Contracts,WorkerTrace}.lean
│   │   │   └── Ordering/{Contract,Split,Packed}.lean
│   │   ├── Transport.lean        # Spec-only Lifecycle + Transport umbrella
│   │   ├── Transport/            # §4.1 PCI, §4.2 MMIO, queue slots & transport runtime
│   │   │   ├── QueueSlot.lean  Pci.lean  Mmio.lean  Runtime.lean
│   │   ├── Device.lean           # Spec-only Chapter 5 Device umbrella
│   │   └── Device/               # §5 devices, one directory per concrete device
│   │       ├── Framework.lean    # DeviceProtocol / DeviceProfile
│   │       ├── Runtime.lean      # Generic transport-bridged device runtime
│   │       ├── Console/{Protocol,Runtime}.lean
│   │       └── Entropy/{Protocol,Runtime}.lean
│   │
│   ├── Proofs.lean               # Proofs & witnesses umbrella
│   ├── Proofs/                   # Mirrors Spec/ 1:1
│   │   ├── Basic.lean
│   │   ├── Lifecycle.lean
│   │   ├── Virtqueue.lean
│   │   ├── Virtqueue/{Split,Packed,StateMachine,Consumer,Ordering}/
│   │   ├── Transport.lean
│   │   ├── Transport/{Pci,Mmio,Runtime}.lean
│   │   ├── Device.lean
│   │   ├── Device/{Framework,Runtime,Console/{Protocol,Runtime},Entropy/{Protocol,Runtime}}.lean
│   │   └── Witnesses/            # Constructive positive & negative non-vacuity witnesses
│   │       ├── Virtqueue.lean  VirtqueueStateMachine.lean  VirtqueueNegative.lean
│   │       ├── Transport.lean
│   │       └── Device/{Console,Entropy}.lean
│   │
│   ├── Ambiguities.lean          # Master index of all 26 OASIS ambiguities
│   ├── Ambiguities/              # Layer-scoped ambiguity modules (matching requirements/*.toml)
│   │   ├── Virtqueue.lean        # AMB-01, 02, 03, 07, 13, 14
│   │   ├── Transport.lean        # AMB-15 .. AMB-22
│   │   ├── Console.lean          # AMB-CON-01 .. AMB-CON-06
│   │   └── Entropy.lean          # AMB-ENT-01 .. AMB-ENT-06
│   │
│   ├── RC11/                     # Generic RC11 weak-memory model (Lahav et al.)
│   │   └── Basic.lean  Relations.lean  Consistency.lean  Litmus.lean  Robustness.lean
│   ├── Trace/Attr.lean           # Precompiled @[oasis] / @[oasis_condition] attribute (meta)
│   │
│   ├── Oracle/                   # Executable test oracle (mirrors Spec/ layers; not in LeanVirtio.lean)
│   │   ├── Main.lean
│   │   └── Virtqueue/  Transport/  Device/
│   └── Tools/                    # Lean reflection & litmus executables (not in LeanVirtio.lean)
│       ├── TraceExport/
│       └── Litmus/
│
├── requirements/                 # Sentence-exhaustive OASIS ledgers & structural allowlist
│   ├── virtqueue.toml  transport.toml  device_console.toml  device_entropy.toml
│   └── spec_audit_allowlist.toml
├── vectors/                      # Language-neutral JSON test vectors for lean_virtio_oracle
│
├── conformance/                  # Offline Trace Auditor & Clause Explainer (Lean-free recorder/explainer)
│   ├── README.md  PROTOCOL.md  run_tests.py
│   ├── recorder/                 # C99 recorder (lv_trace_recorder.h) + convert_log.py
│   ├── audit/                    # lv_audit.py, lv-trace-v1 schema, TRACE_FORMAT.md, examples
│   └── explain/                  # lv_explain.py, scorecard.py, SCORECARD_FORMAT.md
│
├── tools/                        # Python dev tooling, grouped by purpose
│   ├── trace/                    # check_trace.py, oasis_tex.py
│   ├── mutation/                 # spec_relaxation / transport / device AST mutators
│   ├── audit/                    # spec_structural_audit.py, check_rc11_litmus.py
│   └── viewer/                   # build_site.py, template.html, README.md
├── tests/                        # Core Python test suites + unified runner
│   ├── run_tests.py
│   ├── oracle/  reference_sim/  mutation/  trace/  viewer/
│
├── docs/
│   ├── layout.md                 # This document
│   ├── oasis-coverage.md         # OASIS section -> Lean module map
│   ├── ambiguities.md            # Human-readable ambiguity catalog
│   └── viewer-design.md          # Side-by-Side Spec Viewer design record
│
├── build/                        # Generated (gitignored): export.json, sentences.json, trace.json
├── dist/                         # Generated (gitignored): Spec Viewer index.html
└── third_party/virtio-spec/      # Pinned OASIS VIRTIO 1.4 CS01 LaTeX/C submodule
```

## Layering & Mirroring Rules

1. **Strict Acyclic Specification DAG**:
   `Trace.Attr` / `RC11` → `Spec.{Basic,Features}` → `Spec.Lifecycle.*` & `Spec.Virtqueue.*` → `Spec.Transport.*` → `Spec.Device.*`.
   `LeanVirtio.lean` imports `Spec`, `Proofs`, `Ambiguities`, and `RC11`, and never imports `Oracle` or `Tools`.
2. **Trusted Spec Surface (`Spec/` vs. `Proofs/`)**:
   `LeanVirtio/Spec/` holds only executable (`Bool`/`Except`) and declarative (`Prop`/`inductive`)
   specification definitions (plus minimal `Decidable` / termination obligations required to elaborate
   those definitions). All equivalence (`*_iff`), safety, confinement, and liveness theorems live in
   `LeanVirtio/Proofs/`, mirroring `Spec/` 1:1.
3. **Per-Device Symmetry (Rule S4)**:
   Every concrete device `<Dev>` under `LeanVirtio/Spec/Device/<Dev>/` provides:
   - `LeanVirtio/Spec/Device/<Dev>/Protocol.lean` and `Runtime.lean`
   - `LeanVirtio/Proofs/Device/<Dev>/Protocol.lean` and `Runtime.lean`
   - `LeanVirtio/Proofs/Witnesses/Device/<Dev>.lean` (`pos_<dev>_*` and `neg_<dev>_*`)
   - `LeanVirtio/Ambiguities/<Dev>.lean`
4. **Generated Artifacts**:
   Uncommitted generated outputs live strictly in `.lake/`, `build/` (`export.json`, `sentences.json`,
   `trace.json`), and `dist/` (`index.html`).
