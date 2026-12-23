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
    UP["Universal Protocol Theorems<br/>liveness, invariants, driver acceptance"]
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

| Abstraction | Where Defined | Role |
| :--- | :--- | :--- |
| **Executable Spec** (`DeviceSpec`) | [`Framework.lean`](../LeanVirtio/Spec/Device/Framework.lean) | Static OASIS identity/limits, configuration validity checks, and transport-independent queue/config logic executed by the oracle. |
| **Declarative Contract** (`DeviceContract`) | [`Contract.lean`](../LeanVirtio/Spec/Device/Contract.lean) | Independent `Prop` specification of OASIS normative rules (invariants, operation classes, permitted responses, faults, and driver acceptance). Allows non-deterministic OASIS behaviors without locking into one implementation choice. |
| **Proof Certificate** (`DeviceCertified`) | [`Proofs/Device/Contract.lean`](../LeanVirtio/Proofs/Device/Contract.lean) | Mandatory closed theorem proving that the executable spec refines its declarative contract, satisfies lifecycle and liveness properties, stays driver-compatible across allowed responses, and is non-vacuous. Enforced fail-closed by CI. |

### What Certification Gives You Automatically

Proving a single `DeviceCertified` theorem for a device automatically unlocks
the universal protocol and transport theorem suites in
[`Proofs/Device/Contract.lean`](../LeanVirtio/Proofs/Device/Contract.lean) and
[`Proofs/Device/Runtime.lean`](../LeanVirtio/Proofs/Device/Runtime.lean) with no
duplicated PCI or MMIO proof boilerplate:

- **Protocol guarantees:** static profile hygiene, executable-to-declarative config equivalence, invariant preservation, deferral no-op, 1-step liveness and driver acceptance, and non-vacuity (always-faulting models cannot be certified).
- **PCI & MMIO runtime guarantees:** full trace invariant preservation, guest RAM write confinement, Split/Packed completion refinement, full-device and per-queue reset soundness, pre-`DRIVER_OK` blocking, `SUSPEND` config-write rejection (§3.4.1), 0-byte config-space invariance, and post-`FEATURES_OK` feature locking and queue narrowing.

---

## 2. Shared Runtime & Optional Device Hooks

The shared PCI/MMIO runtime in
[`Spec/Device/Runtime.lean`](../LeanVirtio/Spec/Device/Runtime.lean) owns the
transport state machine, virtqueue bridging, fault latching, and reset
bookkeeping. Concrete devices supply only their transport-independent protocol
logic and thin runtime delegations, overriding optional hooks in
[`Framework.lean`](../LeanVirtio/Spec/Device/Framework.lean) only when needed:

| Optional Hook | Default Behavior | Override When Your Device Needs… |
| :--- | :--- | :--- |
| **Scheduling deferral** | Always ready | Queue-level deferral or backpressure without popping descriptors or mutating state/RAM. |
| **Config-space image** | Zero-filled bytes | Structured §2.5 config bytes initialized on startup/reset, or an empty 0-byte config space. |
| **Config-space writes** | Delegate to transport | Read-only fields, custom write validation, or write-triggered side effects (the shared runtime still enforces bounds, alignment, `!SUSPEND`, and length invariants automatically). |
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

1. **Protocol proofs:** Establish executable-to-declarative equivalences, config codec roundtrips, and handler invariants.
2. **Runtime proofs:** Prove factory soundness and a single closed, axiom-clean `DeviceCertified` theorem for every public `DeviceSpec` (no `Prop` hypotheses, no `sorry`, no custom axioms, no `native_decide`).
3. **Constructive witnesses:** Add positive and negative witnesses covering every data-inductive constructor and newly added transition function.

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
| **Structural Lint (S1–S5)** | No dead knobs or ghost flags, per-device file/witness/mutant/constructor symmetry, mandatory closed `DeviceCertified` theorem per `DeviceSpec`, and temporal flow witnesses. | [`tools/lint/README.md`](../tools/lint/README.md) |
| **Traceability (R1–R13)** | SHA-256 OASIS spec pins, 100% normative sentence coverage, role bindings, axiom cleanliness, and Spec Viewer integrity. | [`traceability/README.md`](../traceability/README.md) |
| **Mutation & Hygiene** | Every spec clause is exercised by proofs and oracle tests; no dead helpers, undocumented wildcards, tautological `Prop` delegations, or unwitnessed transitions. | [`tools/mutation/README.md`](../tools/mutation/README.md) |
