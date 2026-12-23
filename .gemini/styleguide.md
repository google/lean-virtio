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

# `lean-virtio` Review Guide

`lean-virtio` is a machine-checked Lean 4 formalization of the OASIS VIRTIO 1.4
CS01 specification paired with a compiled executable test oracle
(`lean_virtio_oracle`), an offline conformance trace auditor (`conformance/`),
and OASIS sentence-level traceability tooling (`traceability/`). Focus reviews
on specification soundness, OASIS fidelity, oracle state-machine correctness,
and contract stability before minor style issues.

## Priorities

*   **OASIS VIRTIO 1.4 CS01 fidelity & public theorem design.** `LeanVirtio/Spec/`
    is the trusted specification surface. Verify new or changed normative
    definitions against OASIS VIRTIO 1.4 CS01 semantics, especially `must` /
    `must not` boundaries, fixed-width `BitVec` fields and ring wrap-around /
    modulo arithmetic, descriptor write-confinement ordering, error precedence,
    and state-machine invariants across transitions (including reset and §3.4
    suspend/resume). Follow `AGENTS.md`: public theorems must state observable
    OASIS requirements rather than properties of an internal implementation
    strategy (never promote non-normative implementation notes into normative
    requirements); keep implementation-specific helper lemmas `private` without
    `@[oasis]` bindings or traceability ledger entries.
*   **Proof soundness and anti-hole hygiene.** Flag `sorry`, custom `axiom`,
    `native_decide`, `partial`, `unsafe`, `@[extern]`, or `@[implemented_by]` in
    exported specification or proof declarations (traceability rule R5). Also
    flag specification blind spots: unused fields on `*Config`/`*Policy`/
    `*Profile`/`*Features` structs (S1), unused `Bool` flags on `*State`/
    `*World` structs (S2a), or overly restrictive theorem hypotheses that make
    claims vacuously true or hide invalid inputs.
*   **Oracle faithfulness and stateful session correctness.** Optimizations in
    `LeanVirtio/Oracle/` (such as `FastEval` or `FastContracts`) must remain
    behaviorally equivalent to the trusted specification in `LeanVirtio/Spec/`.
    In stateful `SESSION_*` (`LeanVirtio/Oracle/Virtqueue/Session.lean`) and
    `DEV_*` (`LeanVirtio/Oracle/Device/Session.lean`) handlers, check that
    shadow ring/device state stays synchronized after error verdicts (e.g.,
    used-length overflow, stray writes, malformed chains) and that concurrent
    in-flight chains and indirect descriptor tables cannot collide.
*   **Versioned contracts.** `LeanVirtio/Oracle/PROTOCOL.md` defines the v1
    stdin/stdout line protocol (`CMD|...` pipe commands, `SESSION_*` and `DEV_*`
    session commands, dual-lane tab-separated output, and error codes),
    `conformance/auditor/audit/TRACE_FORMAT.md` defines `lv-trace-v1`, and
    `conformance/auditor/explain/SCORECARD_FORMAT.md` defines the deterministic
    `lv-scorecard-v1`, `lv-explain-v1`, and `lv-explain-catalog-v1` formats.
    Flag breaking wire/schema changes or undocumented new commands/fields.
*   **Untrusted inputs in C99 and Python tooling.** In
    `conformance/auditor/recorder/lv_trace_recorder.h` and Python scripts under
    `conformance/`, `traceability/`, and `tools/`, treat guest addresses,
    lengths, flags, and trace records as untrusted. Flag integer overflow,
    out-of-bounds access, non-deterministic output ordering, or unnecessary
    third-party dependencies (prefer the Python standard library).

## Repository Architecture & Conventions

See `CONTRIBUTING.md`, `AGENTS.md`, and `docs/layout.md` for full rules. Key invariants:

*   **Strict acyclic DAG.** `Trace.Attr` / `RC11` → `Spec.{Basic,Features}` →
    `Spec.{Lifecycle,Virtqueue}` → `Spec.Transport` → `Spec.Device`.
    `LeanVirtio.lean` must never import `Oracle` or `Tools`.
*   **`Spec/` vs. `Proofs/` separation.** `LeanVirtio/Spec/` holds only
    specification definitions (`Bool`/`Except`, `Prop`/`inductive`, plus minimal
    `Decidable` or termination obligations). Equivalence (`*_iff`), safety,
    confinement, and liveness theorems belong in the 1:1 mirrored module under
    `LeanVirtio/Proofs/`.
*   **Lean 4 `module` system.** Files under `LeanVirtio/` use `module`,
    `public import`, and `public section` for public APIs. `lakefile.toml`
    enforces `autoImplicit = false` and `warningAsError = true`.
*   **Per-device symmetry (S4).** Every concrete device `<Dev>` under
    `LeanVirtio/Spec/Device/<Dev>/` must provide `Protocol.lean` and
    `Runtime.lean` in both `Spec/` and `Proofs/`, constructive positive and
    negative witnesses in `LeanVirtio/Proofs/Witnesses/Device/<Dev>.lean`, an
    ambiguity module in `LeanVirtio/Ambiguities/<Dev>.lean`, and mutation tests
    in `tools/mutation/device.py`.
*   **Pinned OASIS submodule.** Do not bump the `third_party/virtio-spec`
    submodule pointer or modify files under `third_party/virtio-spec/`;
    extracted files are SHA-256-pinned in `traceability/oasis_tex.py`.
*   **License headers.** New source, script, config, and documentation files
    that support comments must carry the standard Apache 2.0
    `Copyright <year> Google LLC` header (excluding comment-less formats such as
    `.json`, `.jsonl`, or `lean-toolchain`, and short repository metadata files
    such as `CODEOWNERS`, `.gitignore`, `.gitmodules`, or root-level overview
    docs).

## Traceability & Testing

*   Changes to normative OASIS behavior should keep `@[oasis]` /
    `@[oasis_condition]` bindings, `traceability/ledgers/*.toml` entries
    (R1–R13), and constructive positive/negative witnesses in sync.
*   Bug fixes in the oracle, spec evaluators, trace converter, or auditor should
    include regression tests (under `tests/oracle/`, `tests/reference/`,
    `conformance/auditor/**/tests/`, `traceability/tests/`, or `tools/*/tests/`)
    covering both the failing/violating case and the valid case.

## Review Style

*   Do not comment on minor formatting, whitespace, or purely cosmetic style
    differences when the code is clear and idiomatic.
*   Keep comments concise, concrete, and anchored to the specific OASIS clause,
    invariant, or failure scenario affected.
