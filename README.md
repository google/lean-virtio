# LeanVirtio: OASIS VIRTIO 1.4 Machine-Checked Formal Specification & Test Oracle

[![License](https://img.shields.io/badge/License-Apache%202.0-green.svg)](LICENSE)
[![Specification](https://img.shields.io/badge/OASIS-VIRTIO%201.4%20CS01-orange.svg)](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html)

**LeanVirtio** provides a standalone, machine-checked declarative and executable formal specification of the [OASIS VIRTIO 1.4 CS01](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html) Virtqueue, Transport, and Chapter 5 Device layers in Lean 4, together with an executable test oracle derived directly from the specification.

It formalizes:
1. **Split Virtqueues (§2.7)**: ring layout, descriptor chains, used-ring completion, and event suppression.
2. **Packed Virtqueues (§2.8)**: ring layout, wrap counters, descriptor chains, and event suppression.
3. **Notification obligations (§2.7.7, §2.7.10, §2.8.10)**: `MUST` / `SHOULD NOT` / `MAY` notification rules with and without `VIRTIO_F_EVENT_IDX`.
4. **Device-queue consumer contracts (§2.7.4, §2.8.4)**: message framing independence, memory-access confinement, and `used.len` accounting.
5. **Driver and device virtqueue state machines (§2.7.13–§2.7.14, §2.8.21–§2.8.22)**: separate Driver and Device models that communicate only through shared rings, with closed-loop safety and liveness proofs.
6. **RC11 weak-memory model and ordering contracts (§2.7.13, §2.8.21)**: a standalone RC11 memory model with litmus proofs, and the barrier requirements of the Split and Packed rings.
7. **Modern Transport (§2.1–§2.6, §2.9, §3.1–§3.4, §4.1–§4.2, §6)**: device lifecycle, §3.4 Device Suspend/Resume (`VIRTIO_F_SUSPEND`), feature negotiation, configuration space, PCI and MMIO transports, and end-to-end bridged virtqueue execution.
8. **Chapter 5 devices (§5.3 Console, §5.4 Entropy)**: a reusable device framework and transport-bridged device runtime, instantiated for the Console and Entropy devices.
9. **Specification ambiguities**: machine-checked counterexamples for under-specified or defective OASIS requirements.

Each specification comes with paired executable (`Bool`) and declarative (`Prop`) definitions, `iff` equivalences, invariant theorems, and constructive positive and negative witnesses. Every normative OASIS sentence is traced to Lean declarations in `trace/requirements/`.

---

## Repository Layout

- `spec/` — Pure Lean 4 source (`srcDir = "spec"`): OASIS VIRTIO 1.4 CS01 specifications & proofs (`LeanVirtio/`), executable CLI test oracle (`Oracle/`), and reflection & RC11 litmus tooling (`Tooling/`).
- `trace/` — Sentence-exhaustive OASIS traceability ledgers (`requirements/`), language-neutral example & oracle vectors (`vectors/`), structural allowlist (`spec_audit_allowlist.toml`), and validation / AST mutation tools (`tools/`).
- `tests/` — Traceability, oracle, clean-room independent simulator, and AST mutation test suites (`python3 -B -m unittest discover -s tests -v`).
- `viewer/` — Zero-heuristic Side-by-Side Specification Book HTML generator (`viewer/build_site.py` → `dist/index.html`).
- `third_party/virtio-spec/` — Pinned upstream [OASIS VIRTIO 1.4 CS01](https://github.com/oasis-tcs/virtio-spec) LaTeX/C specification git submodule.

---

## Building & Traceability Audit

The Lean toolchain version is pinned in `lean-toolchain` (`lakefile.toml` sets `srcDir = "spec"`).

```bash
# 0. Initialize the pinned OASIS VIRTIO 1.4 CS01 specification submodule
git submodule update --init

# 1. Build specifications, proofs, oracle, and reflection exporter
lake build

# 2. Run oracle self-tests
lake exe lean_virtio_oracle --self-test

# 3. Generate the sentence inventory, export kernel metadata, and verify traceability
lake exe trace_export --out trace/build/export.json
python3 -B trace/tools/oasis_tex.py --write
python3 -B trace/tools/oasis_tex.py --check
python3 -B trace/tools/check_trace.py
python3 -B trace/tools/spec_structural_audit.py

# 4. Run traceability, oracle, clean-room simulator, AST mutation, & viewer test suites
python3 -B -m unittest discover -s tests -v
python3 -B trace/tools/transport_spec_mutation.py --validate-only
python3 -B trace/tools/device_spec_mutation.py --validate-only
python3 -B -m unittest discover -s viewer -v

# 5. Build the self-contained Side-by-Side Specification Audit Viewer (dist/index.html)
python3 -B viewer/build_site.py
```

Each layer is cross-checked by a clean-room independent simulator, oracle vector tests, and an out-of-tree Lean AST mutation and kernel hygiene suite (`trace/tools/*_spec_mutation.py`). See [`viewer/README.md`](viewer/README.md) for the Side-by-Side Specification Viewer.

---

## Differential Conformance Testing

The compiled oracle (`lean_virtio_oracle`) reads pipe-delimited commands on standard input and writes one result per line, emitting `ERR|...` on malformed input. `lake exe lean_virtio_oracle --help` lists every supported command, and `trace/vectors/` holds language-neutral test vectors with expected results.

```bash
# Query virtq_need_event (event_idx = 65533, new_idx = 3, old_idx = 65530)
echo "VIRTQ_NEED_EVENT|65533|3|65530" | lake exe lean_virtio_oracle
# Output: RES|1
```

---

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for contribution guidelines and Contributor License Agreement (CLA) requirements.

## Security

Eligibility for the [Google Open Source Software Vulnerability Rewards
Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

## License

Released under the Apache-2.0 License. See [LICENSE](LICENSE) for details.

The optional git submodule at `third_party/virtio-spec/` references the upstream [OASIS VIRTIO specification](https://github.com/oasis-tcs/virtio-spec), which is not included in this repository's source tree and remains governed by the OASIS IPR Policy (with `virtio-queue.h` under BSD-3-Clause).
