# LeanVirtio: OASIS VIRTIO 1.4 Machine-Checked Formal Specification & Test Oracle

[![License](https://img.shields.io/badge/License-Apache%202.0-green.svg)](LICENSE)
[![Specification](https://img.shields.io/badge/OASIS-VIRTIO%201.4%20CS01-orange.svg)](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html)
[![Spec Viewer](https://img.shields.io/badge/Spec%20Viewer-GitHub%20Pages-blue.svg)](https://google.github.io/lean-virtio/)

**LeanVirtio** provides a standalone, machine-checked declarative and executable formal specification of the [OASIS VIRTIO 1.4 CS01](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html) Virtqueue, Transport, and Chapter 5 Device layers in Lean 4, together with an executable test oracle derived directly from the specification.

Browse the interactive **[Side-by-Side Specification Viewer](https://google.github.io/lean-virtio/)** (paired OASIS prose, aligned Lean clauses, execution traces, and ambiguity counterexamples) without installing Lean locally.

It formalizes:
1. **Split Virtqueues (§2.7)**: ring layout, descriptor chains, used-ring completion, and event suppression.
2. **Packed Virtqueues (§2.8)**: ring layout, wrap counters, descriptor chains, and event suppression.
3. **Notification obligations (§2.7.7, §2.7.10, §2.8.10)**: `MUST` / `SHOULD NOT` / `MAY` notification rules with and without `VIRTIO_F_EVENT_IDX`.
4. **Device-queue consumer contracts (§2.7.4, §2.8.4)**: message framing independence, memory-access confinement, and `used.len` accounting.
5. **Driver and device virtqueue state machines (§2.7.13–§2.7.14, §2.8.21–§2.8.22)**: separate Driver and Device models that communicate only through shared rings, with closed-loop safety and liveness proofs.
6. **RC11 weak-memory model and ordering contracts (§2.7.13, §2.8.21)**: a standalone RC11 memory model with litmus proofs, and the barrier requirements of the Split and Packed rings.
7. **Modern Transport (§2.1–§2.6, §2.9, §2.11, §3.1–§3.4, §4.1–§4.2, §6)**: device lifecycle, §3.4 Device Suspend/Resume (`VIRTIO_F_SUSPEND`), feature negotiation, configuration space, PCI and MMIO transports, and end-to-end bridged virtqueue execution.
8. **Chapter 5 devices (§5.3 Console, §5.4 Entropy)**: a reusable device framework and transport-bridged device runtime, instantiated for the Console and Entropy devices.
9. **Specification ambiguities**: machine-checked counterexamples for under-specified or defective OASIS requirements.

Each specification comes with paired executable (`Bool`) and declarative (`Prop`) definitions, `iff` equivalences, invariant theorems, and constructive positive and negative witnesses. Every normative OASIS sentence is traced to Lean declarations in `trace/requirements/`.

- **Proof hygiene**: Zero external Lake dependencies (pure Lean 4 standard library), `0 sorry`, and standard Lean axioms only (`propext`, `Quot.sound`, `Classical.choice`).
- **Scope at a glance**: 100 Lean modules, 132 OASIS requirements (386 required sentences), 21 protocol walkthroughs, and 26 machine-checked specification ambiguity counterexamples.

---

## Repository Layout

- `spec/` — Pure Lean 4 source (`srcDir = "spec"`): OASIS VIRTIO 1.4 CS01 specifications & proofs (`LeanVirtio/`), executable CLI test oracle (`Oracle/`), and reflection & RC11 litmus tooling (`Tooling/`).
- `trace/` — Sentence-exhaustive OASIS traceability ledgers (`requirements/`), language-neutral example & oracle vectors (`vectors/`), structural allowlist (`spec_audit_allowlist.toml`), and validation / AST mutation tools (`tools/`).
- `tests/` — Traceability, oracle, clean-room independent simulator, and AST mutation test suites (`python3 -B -m unittest discover -s tests -v`).
- `viewer/` — Zero-heuristic Side-by-Side Specification Book HTML generator (`viewer/build_site.py` → `dist/index.html`).
- `conformance/` — **LeanVirtio Conformance Suite**: standalone C99/Python VIRTIO 1.4 offline trace auditing (`recorder/`, `audit/`, `explain/`), Lean-free callback-driven queue conformance runner & vectors (`queue/`), and the versioned oracle line-protocol contract (`PROTOCOL.md`). Test with `python3 -B conformance/run_tests.py`.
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

## Differential Conformance Testing

The compiled oracle (`lean_virtio_oracle`) reads one command per line from standard input and writes one result per line (`RES|...` / `OK` on success, `ERR|...` on malformed input). It exposes four command families:

- **Virtqueue, Transport, and Device commands** (pipe-delimited `|`): e.g. `VIRTQ_NEED_EVENT`, `SPLIT_*`, `PACKED_*`, `CONSUMER_*`, `TRANSPORT_*`, `DEVICE_ENTROPY_*`, `DEVICE_CONSOLE_*`.
- **Stateful Inspector Session commands** (space-delimited): `SESSION_INIT`, `SESSION_INIT_PACKED`, `SESSION_RESET`, `SESSION_FREE`, `SESSION_STEP`, `SESSION_STEP_PACKED`, and `CLAUSE_CATALOG`.

Run `lake exe lean_virtio_oracle --help` for the full command synopsis; `trace/vectors/` holds language-neutral JSON test vectors with expected results.

```bash
# Query virtq_need_event (event_idx = 65533, new_idx = 3, old_idx = 65530)
echo "VIRTQ_NEED_EVENT|65533|3|65530" | lake exe lean_virtio_oracle
# Output: RES|1
```

The line protocol (framing, `ERR|` errors, command families, and stability policy for v0.1.x) is specified in [`conformance/PROTOCOL.md`](conformance/PROTOCOL.md).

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
