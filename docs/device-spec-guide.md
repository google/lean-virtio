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

# Chapter 5 Device Specification Guide

This guide explains how OASIS VIRTIO 1.4 Chapter 5 device specifications are
structured in `lean-virtio` and outlines how to add a new device (such as Block
§5.2, Network §5.1, or Balloon §5.5).

For the full directory layout and module dependency DAG, see
[`docs/layout.md`](layout.md).

---

## 1. Architecture

Every Chapter 5 device separates its **trusted specification surface**
(`LeanVirtio/Spec/`) from its **machine-checked proofs** (`LeanVirtio/Proofs/`)
using three shared abstractions:

```mermaid
flowchart LR
  subgraph SharedSpec["Shared Framework (Spec/Device)"]
    DS["DeviceSpec<br/>Executable profile, config & protocol"]
    DC["DeviceContract<br/>Declarative OASIS Prop rules"]
    RT["Generic Runtime<br/>PCI & MMIO transport bridge"]
    DS --> DC
    DS --> RT
  end

  subgraph SharedProofs["Shared Proofs (Proofs/Device)"]
    CERT["DeviceCertified<br/>Mandatory proof certificate"]
    UP["Universal Protocol Theorems<br/>liveness, invariants, non-vacuity"]
    UR["Universal PCI / MMIO Theorems<br/>trace inv, RAM confinement, reset, suspend"]
    CERT --> UP
    CERT --> UR
  end

  subgraph PerDev["Per Device (e.g., Entropy, Console)"]
    DEV_S["Device Spec<br/>Protocol & Runtime"]
    DEV_P["Device Proofs<br/>Protocol & Runtime"]
    DEV_W["Constructive Witnesses"]
  end

  DEV_S -. "defines" .-> DS
  DEV_S -. "defines" .-> DC
  DEV_S -. "delegates to" .-> RT
  DEV_P -. "proves" .-> CERT
  DEV_W -. "exercises" .-> DEV_S
  DC --> CERT
```

| Abstraction | Role |
| --- | --- |
| **Executable Spec** (`DeviceSpec`) | Defines the executable behavior of the device. |
| **Declarative Contract** (`DeviceContract`) | Defines the behavior permitted by the OASIS specification. |
| **Proof Certificate** (`DeviceCertified`) | Proves that `DeviceSpec` satisfies `DeviceContract` and the common device requirements. |

### What Certification Gives You Automatically

Proving a single `DeviceCertified` theorem for a device automatically unlocks
the universal protocol and transport theorem suites in
[`Proofs/Device/Contract.lean`](../LeanVirtio/Proofs/Device/Contract.lean) and
[`Proofs/Device/Runtime.lean`](../LeanVirtio/Proofs/Device/Runtime.lean) with no
duplicated PCI or MMIO proof boilerplate:

- **Protocol guarantees:**
  - The device profile is valid.
  - Executable configuration checks agree with the declarative specification.
  - Device operations preserve invariants.
  - Deferring a request leaves the device state and guest memory unchanged.
  - The device completes valid, ready requests in one step under a serviceable configuration.
  - Every supported operation has at least one successful execution (non-vacuity).
- **PCI & MMIO runtime guarantees:**
  - Every runtime transition preserves the device invariants.
  - Memory writes are confined to guest RAM.
  - Split and packed virtqueue completions satisfy the device contract.
  - A device reset clears all queues and resets the device state.
  - Resetting one queue does not affect other queues.
  - Queue operations are blocked before `DRIVER_OK`.
  - Configuration writes are rejected while the device is suspended.
  - Devices without configuration space retain an empty configuration space.
  - After `FEATURES_OK`, negotiated features are locked and queues
    unavailable under those features are disabled.

---

## 2. Shared Runtime and Device Events

The shared PCI/MMIO runtime in
[`Spec/Device/Runtime.lean`](../LeanVirtio/Spec/Device/Runtime.lean) owns the
transport state machine, virtqueue bridging, fault latching, and reset
bookkeeping. Implement `DeviceProtocol.onEvent` by matching on the event in
[`Framework.lean`](../LeanVirtio/Spec/Device/Framework.lean). The constructor
determines the result type:

- `.reset`, `.queueReset` and `.featuresLocked` return the next device state.
- `.configWrite` returns `DeviceConfigWriteOutcome`. Return `.delegateTransport`
  for standard writes. The runtime checks bounds, alignment, suspension and
  config length for device-handled writes.
- `.chain` returns `DeviceChainResult`. The readable and writable descriptor
  flags distinguish absent descriptors from zero-length ones. The runtime owns
  guest memory access and validates the response length before writing.

The following hooks are optional:

| Optional Hook | Default Behavior | Override When Your Device Needs… |
| :--- | :--- | :--- |
| **Scheduling deferral** | Always ready | Queue-level deferral or backpressure without popping descriptors or mutating state/RAM. |
| **Config-space image** | Zero-filled bytes | Structured §2.5 config bytes initialized on startup/reset, or an empty 0-byte config space. |
| **Post-`FEATURES_OK` queue mask** | Keep all queues | Disabling optional queues when a feature bit is not negotiated (§3.1.1). |

---

## 3. Start From an Existing Device Template

Rather than copying code snippets from documentation, use the existing device
closest in complexity as your template:

| Template | Best Starting Point For… | Spec | Proofs & Witnesses |
| :--- | :--- | :--- | :--- |
| **Entropy (§5.4)** | Minimal devices with fixed queues, 0-byte config space, and a non-trivial serviceability condition | [`Protocol`](../LeanVirtio/Spec/Device/Entropy/Protocol.lean), [`Runtime`](../LeanVirtio/Spec/Device/Entropy/Runtime.lean) | [`Protocol`](../LeanVirtio/Proofs/Device/Entropy/Protocol.lean), [`Runtime`](../LeanVirtio/Proofs/Device/Entropy/Runtime.lean), [`Witnesses`](../LeanVirtio/Proofs/Witnesses/Device/Entropy.lean) |
| **Console (§5.3)** | Feature-rich devices with structured config space, custom config writes, dynamic queue counts, feature-gated queues, mode-dependent operations, and host-initiated actions | [`Protocol`](../LeanVirtio/Spec/Device/Console/Protocol.lean), [`Runtime`](../LeanVirtio/Spec/Device/Console/Runtime.lean) | [`Protocol`](../LeanVirtio/Proofs/Device/Console/Protocol.lean), [`Runtime`](../LeanVirtio/Proofs/Device/Console/Runtime.lean), [`Witnesses`](../LeanVirtio/Proofs/Witnesses/Device/Console.lean) |

---

## 4. Workflow: Adding a New Device

```mermaid
flowchart TD
  S1["1. Pin OASIS Spec & Ledger<br/>Pin LaTeX sentences, add device ledger & ambiguities"]
  S2["2. Author Trusted Spec<br/>Define Protocol, Contract & thin Runtime delegations"]
  S3["3. Prove Certificate & Witnesses<br/>Prove DeviceCertified + positive/negative witnesses"]
  S4["4. Wire Oracle, Tests, Mutants & Viewer<br/>Add oracle commands, reference sim, mutants & docs"]
  S5["5. Run CI Verification Gates<br/>Build, lint, traceability, mutation & test suites"]

  S1 --> S2 --> S3 --> S4 --> S5
```

### Step 1 — Pin OASIS Spec & Traceability Ledger

1. Pin the device's OASIS LaTeX sources in [`traceability/oasis_tex.py`](../traceability/oasis_tex.py) and regenerate the extracted sentence index.
2. Create a device ledger under `traceability/ledgers/` covering every normative OASIS sentence, ambiguity, walkthrough, and glossary term, and register the new domain in [`traceability/check_trace.py`](../traceability/check_trace.py) (see [`traceability/README.md`](../traceability/README.md)).
3. Formalize specification ambiguities in a new module under `LeanVirtio/Ambiguities/` and import it from [`LeanVirtio/Ambiguities.lean`](../LeanVirtio/Ambiguities.lean).

### Step 2 — Author the Trusted Spec

Create a new directory under `LeanVirtio/Spec/Device/` with two modules and import them in [`LeanVirtio/Spec/Device.lean`](../LeanVirtio/Spec/Device.lean):

1. **Protocol module:** Define the static profile, config/state types, transport-independent request handler, executable `DeviceSpec` (overriding only the hooks you need), and independent declarative `DeviceContract`, tagged with `@[oasis]` citations.
2. **Runtime module:** Expose PCI/MMIO config factories, thin delegations to the shared runtime, and any host-initiated device actions.
3. **Keep structural hygiene clean from the start:**
   - Every config, profile, policy, or feature knob must actually affect executable behavior.
   - Every boolean state flag must gate transitions (register pure observability counters/logs in [`tools/lint/allowlist.toml`](../tools/lint/allowlist.toml)).
   - Keep declarative `Prop` rules independent of executable `Bool` checks, avoid dead helpers, and briefly document ignored wildcards with their OASIS `§x.y` rationale.

### Step 3 — Prove Certification & Witnesses

Create matching proof and witness modules and import them in [`LeanVirtio/Proofs/Device.lean`](../LeanVirtio/Proofs/Device.lean):

1. **Public theorems:** State each normative obligation separately as described in [AGENTS.md](../AGENTS.md#public-theorems).
2. **Private proofs:** Establish executable-to-declarative equivalences, config codec roundtrips, handler invariants and factory soundness. Prove a single closed, axiom-clean `DeviceCertified` theorem for every public `DeviceSpec` (no `Prop` hypotheses, no `sorry`, no custom axioms, no `native_decide`).
3. **Constructive witnesses:** Add positive and negative witnesses (private examples by default, or public `@[oasis_helper]` theorems when callers need a name) covering every data-inductive constructor and newly added transition function.

### Step 4 — Wire Oracle, Reference Simulator, Mutations & Viewer

1. **Oracle & tests:** Expose the device in `LeanVirtio/Oracle/Device/` (see [`PROTOCOL.md`](../LeanVirtio/Oracle/PROTOCOL.md)), add oracle vector tests under `tests/oracle/`, and add an independent Python reference simulator under `tests/reference/`.
2. **Mutation suite:** Add single-clause drop, paired `Bool`+`Prop` relaxation, and oracle scenario mutants in [`tools/mutation/device.py`](../tools/mutation/device.py) (see [`tools/mutation/README.md`](../tools/mutation/README.md)).
3. **Viewer & coverage map:** Register the device in [`tools/viewer/build_site.py`](../tools/viewer/build_site.py) and update [`docs/oasis-coverage.md`](oasis-coverage.md).

### Step 5 — Verify Against All CI Gates

Run the verification checklist in [CONTRIBUTING.md](../CONTRIBUTING.md#verification-before-submitting), together with the device mutation validator and your new device mutants described in [`tools/mutation/README.md`](../tools/mutation/README.md).

---

## 5. Automated CI Enforcement

All gates fail closed in CI so incomplete device specs cannot merge:

| Gate Suite | What It Enforces | Details |
| :--- | :--- | :--- |
| **Structural Lint (S1–S5)** | Every config/profile/policy field and boolean state flag affects executable behavior, each device has matching spec/proof/witness/mutant files and constructor coverage, every `DeviceSpec` has a closed `DeviceCertified` theorem, and ordering requirements have negative or ordering witnesses. | [`tools/lint/README.md`](../tools/lint/README.md) |
| **Traceability (R1–R13)** | SHA-256 OASIS spec pins, 100% normative sentence coverage, role bindings, axiom cleanliness, and Spec Viewer integrity. | [`traceability/README.md`](../traceability/README.md) |
| **Mutation & Hygiene** | Every spec clause is exercised by proofs and oracle tests; no dead helpers, undocumented wildcards, tautological `Prop` delegations, or unwitnessed transitions. | [`tools/mutation/README.md`](../tools/mutation/README.md) |
