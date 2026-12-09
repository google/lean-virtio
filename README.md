# LeanVirtio: A Lean 4 Formal Specification and Conformance Suite for VIRTIO 1.4

[![License](https://img.shields.io/badge/License-Apache%202.0-green.svg)](LICENSE)
[![Specification](https://img.shields.io/badge/OASIS-VIRTIO%201.4%20CS01-orange.svg)](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html)
[![Spec Viewer](https://img.shields.io/badge/Spec%20Viewer-GitHub%20Pages-blue.svg)](https://google.github.io/lean-virtio/)

**LeanVirtio** provides a standalone, machine-checked declarative and executable formal specification of the [OASIS VIRTIO 1.4 CS01](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html) Virtqueue, Transport, and Device layers in Lean 4, together with an executable test oracle derived directly from the specification.

Browse the interactive **[Side-by-Side Specification Viewer](https://google.github.io/lean-virtio/)** (paired OASIS prose, aligned Lean clauses, execution traces, and ambiguity counterexamples) without installing Lean locally.

## Repository Layout

- `spec/` — Specifications & proofs and executable CLI test oracle.
- `trace/` — Sentence-exhaustive OASIS traceability ledgers, etc.
- `viewer/` — Side-by-Side Specification Book HTML generator.
- `conformance/` — VIRTIO offline trace auditing.
- `third_party/virtio-spec/` — Pinned upstream [OASIS VIRTIO 1.4 CS01](https://github.com/oasis-tcs/virtio-spec) LaTeX/C specification git submodule.

---

## Building & Traceability Audit

**Prerequisites:** [`elan`](https://github.com/leanprover/elan) (the Lean toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.35.0`) and **Python 3.11+** (uses stdlib `tomllib`). `lakefile.toml` sets `srcDir = "spec"`.

```bash
# 0. Initialize the pinned OASIS VIRTIO 1.4 CS01 specification submodule
git submodule update --init

# 1. Build specifications, proofs, oracle, and reflection exporter
lake build

# 2. Run oracle and RC11 litmus self-tests
lake exe lean_virtio_oracle --help
lake exe lean_virtio_oracle --self-test
lake exe rc11_litmus

# 3. Generate the sentence inventory, export kernel metadata, and verify traceability (R1-R13)
lake exe trace_export --out trace/build/export.json
python3 -B trace/tools/oasis_tex.py --write
python3 -B trace/tools/oasis_tex.py --check
python3 -B trace/tools/check_trace.py
python3 -B trace/tools/spec_structural_audit.py

# 4. Run traceability, oracle, clean-room simulator, AST mutation, & viewer test suites
python3 -B -m unittest discover -s tests -v
python3 -B -m unittest discover -s viewer -v

# 5. Build the self-contained Side-by-Side Specification Viewer (dist/index.html)
python3 -B viewer/build_site.py
```

Each layer is cross-checked by a clean-room independent simulator, oracle vector tests, and an out-of-tree Lean AST mutation and kernel hygiene suite (`trace/tools/*_spec_mutation.py`). See [`viewer/README.md`](viewer/README.md) for the Side-by-Side Specification Viewer.

---

## Using `LeanVirtio` as a Lean 4 Dependency

`lean_virtio` has zero external Lake dependencies and uses Lean 4's `module` system (`leanprover/lean4:v4.35.0`). Add it to your `lakefile.toml`:

```toml
[[require]]
name = "lean_virtio"
git = "https://github.com/google/lean-virtio"
rev = "main"
```

| Import | Contents |
| :--- | :--- |
| `LeanVirtio` | Full umbrella: all specifications, proofs, witnesses, and RC11 memory model |
| `LeanVirtio.Virtqueue` | Spec-only umbrella: Split/Packed queues, state machines, consumer contracts, ordering |
| `LeanVirtio.Transport` | Spec-only umbrella: lifecycle, §3.4 suspend/resume, config space, PCI/MMIO, bridged runtime |
| `LeanVirtio.Device` | Spec-only umbrella: reusable device framework, §5.3 Console, §5.4 Entropy |
| `LeanVirtio.Memory.RC11.{Basic,Relations,Consistency,Litmus,Robustness}` | Standalone RC11 weak-memory model and Shasha–Snir robustness proofs |
| `LeanVirtio.{Virtqueue,Transport,Device}.Proofs` | Declarative/executable `iff` equivalences, invariants, and witnesses |

---

## LeanVirtio Conformance Suite

[`conformance/`](conformance/README.md) provides VIRTIO 1.4 conformance testing and offline trace auditing with OASIS clause citations, SARIF diagnostics, and compliance scorecards. The suite tools themselves require only Python 3.11+ (stdlib) and, for the C components, a C99 compiler — the device or VMM under test never links against Lean. The **Queue Conformance Runner** (`queue/`), trace **Recorder** (`recorder/`), and **Clause Explainer** (`explain/`) are completely Lean-free; the **Offline Trace Auditor** (`audit/`) invokes `lean_virtio_oracle`, built from source with `lake build lean_virtio_oracle` (prebuilt release binaries are not currently published).

It ships two complementary workflows:

| Workflow | Entry points | VMM-side change |
|---|---|---|
| **Offline Trace Auditor** | [`conformance/recorder/lv_trace_recorder.h`](conformance/recorder/) + [`conformance/audit/lv_audit.py`](conformance/audit/) + [`conformance/explain/`](conformance/explain/) | A few C99 hook calls (or zero code for transport logs via `convert_log.py`) |
| **Queue Conformance Runner** | [`conformance/queue/`](conformance/queue/) C99 runner (`conformance_runner.h`) + 68 OASIS Virtqueue vectors | About 7 C/FFI callbacks (`--structural-only` for real devices) |

Every trace-audit finding is explained with its OASIS section, verbatim normative sentence, and a direct link into the [Side-by-Side Specification Viewer](https://google.github.io/lean-virtio/) (`conformance/explain/`), with text, JSON, SARIF 2.1.0, and Markdown/HTML scorecard outputs.

```bash
python3 -B conformance/audit/lv_audit.py audit --explain conformance/audit/examples/split_mmio_conformant.jsonl
python3 -B conformance/run_tests.py   # run the conformance suite's own tests
```

See [`conformance/README.md`](conformance/README.md) for the quickstart.

---

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for contribution guidelines and Contributor License Agreement (CLA) requirements.

## Security

Eligibility for the [Google Open Source Software Vulnerability Rewards
Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

## License

Released under the Apache-2.0 License. See [LICENSE](LICENSE) for details.

The optional git submodule at `third_party/virtio-spec/` references the upstream [OASIS VIRTIO specification](https://github.com/oasis-tcs/virtio-spec), which is not included in this repository's source tree and remains governed by the OASIS IPR Policy (with `virtio-queue.h` under BSD-3-Clause).
