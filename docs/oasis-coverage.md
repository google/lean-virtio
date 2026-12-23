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

# OASIS VIRTIO 1.4 CS01 Coverage Map

This table maps each formalized [OASIS VIRTIO 1.4 CS01](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html)
section to its trusted specification module(s) in `LeanVirtio/Spec/`, its paired proof
and witness modules in `LeanVirtio/Proofs/`, and its requirement ledger in `traceability/ledgers/`.

## Specification & Proof Modules by OASIS Section

| OASIS Section | Topic | Trusted Spec (`LeanVirtio/Spec/`) | Proofs & Witnesses (`LeanVirtio/Proofs/`) | Requirement Ledger |
| :--- | :--- | :--- | :--- | :--- |
| §2.1 | Device Status Field | `Lifecycle/Status.lean` | `Lifecycle.lean`, `Witnesses/Transport.lean` | `traceability/ledgers/transport.toml` |
| §2.2, §6 | Feature Bits & Reserved Feature Negotiation | `Features.lean` | `Lifecycle.lean`, `Witnesses/Transport.lean` | `traceability/ledgers/transport.toml` |
| §2.4, §3.1, §3.3, §3.4 | Device Init, Reset, Cleanup & Suspend/Resume (`VIRTIO_F_SUSPEND`) | `Lifecycle/Status.lean`, `Lifecycle/StateMachine.lean` | `Lifecycle.lean`, `Witnesses/Transport.lean` | `traceability/ledgers/transport.toml` |
| §2.5 | Device Configuration Space & Generation Counter | `Lifecycle/ConfigSpace.lean` | `Lifecycle.lean`, `Witnesses/Transport.lean` | `traceability/ledgers/transport.toml` |
| §2.6 | Virtqueue Reset (`VIRTIO_F_RING_RESET`) | `Transport/QueueSlot.lean`, `Transport/Pci.lean`, `Transport/Mmio.lean`, `Transport/Runtime.lean` | `Transport/Pci.lean`, `Transport/Mmio.lean`, `Transport/Runtime.lean`, `Witnesses/Transport.lean` | `traceability/ledgers/transport.toml` |
| §2.7 | Split Virtqueues (layout, descriptor chains, indirect, `EVENT_IDX`) | `Virtqueue/Common.lean`, `Virtqueue/Split.lean` | `Virtqueue/Split/{Layout,Chain,Indirect,Notification}.lean`, `Witnesses/Virtqueue*.lean` | `traceability/ledgers/virtqueue.toml` |
| §2.7.4, §2.8.4 | Device Consumer Framing & Buffer Confinement | `Virtqueue/Consumer/{ByteStream,Contracts,WorkerTrace}.lean` | `Virtqueue/Consumer/{Contracts,ContractsAdequacy}.lean`, `Witnesses/Virtqueue*.lean` | `traceability/ledgers/virtqueue.toml` |
| §2.7.13–§2.7.14, §2.8.21–§2.8.22 | Driver/Device Virtqueue State Machines & Closed-Loop Protocols | `Virtqueue/StateMachine/{Queue,Driver,Device,ClosedLoop}.lean` | `Virtqueue/StateMachine/{Queue,DriverDevice,Split,Packed,Completeness}.lean`, `Witnesses/VirtqueueStateMachine.lean` | `traceability/ledgers/virtqueue.toml` |
| §2.7.13, §2.8.21 | Weak-Memory Ordering Contracts over RC11 | `Virtqueue/Ordering/{Contract,Split,Packed}.lean` (+ `LeanVirtio/RC11/`) | `Virtqueue/Ordering/{Split,Packed}.lean` | `traceability/ledgers/virtqueue.toml` |
| §2.8 | Packed Virtqueues (layout, wrap counters, chains, indirect, event suppression) | `Virtqueue/Common.lean`, `Virtqueue/Packed.lean` | `Virtqueue/Packed/{Layout,Index,Chain,Indirect,Notification}.lean`, `Witnesses/Virtqueue*.lean` | `traceability/ledgers/virtqueue.toml` |
| §2.9 | Driver Notification Payload (`VIRTIO_F_NOTIFICATION_DATA`) | `Lifecycle/StateMachine.lean` | `Lifecycle.lean`, `Witnesses/Transport.lean` | `traceability/ledgers/transport.toml` |
| §4.1 | Virtio Over PCI Bus (`virtio_pci_common_cfg`, capabilities, MSI-X) | `Transport/QueueSlot.lean`, `Transport/Pci.lean`, `Transport/Runtime.lean` | `Transport/Pci.lean`, `Transport/Runtime.lean`, `Witnesses/Transport.lean` | `traceability/ledgers/transport.toml` |
| §4.2 | Virtio Over MMIO (v2 register map, `QueueReady`, `QueueReset`) | `Transport/QueueSlot.lean`, `Transport/Mmio.lean`, `Transport/Runtime.lean` | `Transport/Mmio.lean`, `Transport/Runtime.lean`, `Witnesses/Transport.lean` | `traceability/ledgers/transport.toml` |
| §5 (Common) | Reusable Device Profile, Protocol & Transport-Bridged Device Runtime | `Device/Framework.lean`, `Device/Runtime.lean` | `Device/Framework.lean`, `Device/Runtime.lean` | `traceability/ledgers/device_console.toml`, `traceability/ledgers/device_entropy.toml` |
| §5.3 | Console Device (single-port, multiport control protocol, `emerg_wr`) | `Device/Console/Protocol.lean`, `Device/Console/Runtime.lean` | `Device/Console/{Protocol,Runtime}.lean`, `Witnesses/Device/Console.lean` | `traceability/ledgers/device_console.toml` |
| §5.4 | Entropy Device (`requestq` fill & `VIRTIO_F_IN_ORDER` rules) | `Device/Entropy/Protocol.lean`, `Device/Entropy/Runtime.lean` | `Device/Entropy/{Protocol,Runtime}.lean`, `Witnesses/Device/Entropy.lean` | `traceability/ledgers/device_entropy.toml` |

## Deferred Requirements

Requirements that cannot be checked against the modeled execution are marked as
`disposition = "gap"`. We defer their formalization until the model exposes the necessary
observations.

When a required sentence is shared across multiple requirements,
`required_sentences_by_disposition` counts it once using conservative
precedence: `gap` > `interpretation` > `implied` > `formalized` > `out-of-scope`.

## Modality & Disposition Separation

Requirement **modality** (`must`, `must_not`, `should`, `should_not`, `may`, `descriptive`) tracks
OASIS normative strength independently from **disposition** (`formalized`, `implied`,
`interpretation`, `gap`, `out-of-scope`), which tracks verification status. A row's modality never
claims that a property is proved.

- **Per-span classification**: `traceability/oasis_tex.py` classifies explicit RFC 2119 keywords
  and list lead-in keywords inherited from the trailing sentence of `context` (excluding `Note:`
  blocks), without changing `build/sentences.json` sentence IDs, hashes, or wording.
- **Sibling requirements on mixed clauses**: `traceability/check_trace.py` (`R2 (Modal)`) requires
  each in-scope `SHOULD` / `SHOULD NOT` / `RECOMMENDED` direction in a sentence (explicit or
  inherited) to have exactly one matching `should` / `should_not` owner with the normative section's
  actor (`driver` or `device`), while retaining a mandatory `must` / `must_not` owner on mixed
  clauses.
- **Exceptions and prose recommendations**: Qualifying `MAY` / `OPTIONAL` clauses inside mandatory
  or recommended sentences (such as diagnostic reads in §2.7.5.1) are tracked separately from
  standalone duties. Lowercase `should` statements in descriptive sections (e.g. §2.8.6, §2.8.10) are
  reported separately from explicit uppercase RFC 2119 `SHOULD` requirements.
- **Paired witnesses**: In-scope `must` / `must_not` requirements and `formalized` / `implied`
  `should` / `should_not` requirements require both `positive_witnesses` and `negative_witnesses`.
  Remaining unassessed recommendation spans use `disposition = "gap"` with an explicit `rationale`.

## Umbrella Entry Points

- **`LeanVirtio.Spec`** — Imports all trusted specifications (`Spec.Virtqueue`, `Spec.Transport`, `Spec.Device`) without proofs.
- **`LeanVirtio.Spec.Virtqueue`** / **`LeanVirtio.Spec.Transport`** / **`LeanVirtio.Spec.Device`** — Layer-scoped spec-only imports for lightweight downstream builds.
- **`LeanVirtio.Proofs`** — Imports all characterization proofs and non-vacuity witnesses (`Proofs.Basic`, `Proofs.Virtqueue`, `Proofs.Transport`, `Proofs.Device`).
- **`LeanVirtio.Ambiguities`** — Imports all 4 layer-scoped OASIS ambiguity modules (`Ambiguities.{Virtqueue,Transport,Console,Entropy}`); full ambiguity entries live in `traceability/ledgers/*.toml` and the Spec Viewer.
- **`LeanVirtio`** — Full umbrella (`Spec` + `Proofs` + `Ambiguities` + `RC11`).
