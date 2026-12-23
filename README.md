# LeanVirtio: An Executable Formal Specification of VIRTIO 1.4 in Lean 4

[![License](https://img.shields.io/badge/License-Apache%202.0-green.svg)](LICENSE)
[![Specification](https://img.shields.io/badge/OASIS-VIRTIO%201.4%20CS01-orange.svg)](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html)
[![Specification Viewer](https://img.shields.io/badge/Spec%20Viewer-GitHub%20Pages-blue.svg)](https://google.github.io/lean-virtio/)

**LeanVirtio** is a machine-checked Lean 4 formal specification of the [OASIS VIRTIO 1.4](https://docs.oasis-open.org/virtio/virtio/v1.4/virtio-v1.4.html) standard (Virtqueue, Transport, and Device layers). It also ships an executable test oracle compiled directly from the specification so real VMMs and device implementations can be audited offline.

## Where to Start

| Goal | Start here | Requires Lean? |
| :--- | :--- | :---: |
| **Read the spec side-by-side with Lean** | Open the interactive **[Specification Viewer](https://google.github.io/lean-virtio/)** in your browser | No |
| **Audit a VIRTIO device or VMM** | Follow the [Offline Trace Auditor quickstart](conformance/auditor/README.md) | Build oracle once |
| **Import the Lean 4 specification** | Add `lean_virtio` to `lakefile.toml` ([instructions below](#using-leanvirtio-as-a-lean-4-dependency)) | Yes |
| **Contribute to specs, proofs, or tools** | Read [CONTRIBUTING.md](CONTRIBUTING.md), [docs/layout.md](docs/layout.md), and the [Chapter 5 Device Guide](docs/device-spec-guide.md) | Yes |

## Repository Layout

- [`LeanVirtio/`](docs/layout.md) — Lean 4 specifications (`Spec/`), 1:1 mirrored proofs and concrete examples (`Proofs/`), 26 formalized OASIS specification ambiguities (`Ambiguities/`), weak-memory ordering model (`RC11/`), executable CLI test oracle (`Oracle/`, [`Oracle/PROTOCOL.md`](LeanVirtio/Oracle/PROTOCOL.md)), and metadata exporter (`Tools/TraceExport/`).
- [`conformance/`](conformance/auditor/README.md) — Offline Trace Auditor (`conformance/auditor/`): C99 trace recorder, trace auditor, OASIS clause explainer, and compliance scorecard generator.
- [`traceability/`](traceability/README.md) — Sentence-level mapping between the pinned OASIS LaTeX spec and Lean declarations (`ledgers/*.toml`, extractor, and checker).
- [`tests/`](tests/) — Oracle vector tests (`tests/oracle/`) and independent Python reference simulators (`tests/reference/`).
- [`tools/`](tools/) — [Specification Viewer](tools/viewer/README.md) (`tools/viewer/`), [structural linter](tools/lint/README.md) (`tools/lint/`), and [spec mutation suites](tools/mutation/README.md) (`tools/mutation/`).
- [`docs/`](docs/layout.md) — Repository architecture ([`layout.md`](docs/layout.md)), Chapter 5 device authoring guide ([`device-spec-guide.md`](docs/device-spec-guide.md)), and OASIS section coverage map ([`oasis-coverage.md`](docs/oasis-coverage.md)).
- `third_party/virtio-spec/` — Pinned upstream [OASIS VIRTIO 1.4](https://github.com/oasis-tcs/virtio-spec) specification git submodule.

## Quick Start (Build & Test)

**Prerequisites:** [`elan`](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain` to `leanprover/lean4:v4.35.0`) and **Python 3.11+** (stdlib only; uses `tomllib`).

```bash
# 1. Fetch the pinned OASIS VIRTIO 1.4 specification submodule
git submodule update --init

# 2. Build all specifications, proofs, and the executable oracle
lake build

# 3. Run the oracle self-tests and full Python test suite
lake exe lean_virtio_oracle --self-test
python3 -B run_tests.py --require-oracle --oracle .lake/build/bin/lean_virtio_oracle

# 4. (Optional) Build the standalone Specification Viewer -> dist/index.html
python3 -B tools/viewer/build_site.py
```

For the full CI verification checklist (traceability checks, structural linting, and mutation suites), see [CONTRIBUTING.md](CONTRIBUTING.md#verification-before-submitting).

## Auditing a VIRTIO Device (Conformance Suite)

[`conformance/auditor/`](conformance/auditor/README.md) checks recorded traces from a real VIRTIO 1.4 device or VMM offline against `lean_virtio_oracle`. The device under test never links against Lean and requires only Python 3.11+ (stdlib) and, for the C99 recorder, a C99 compiler.

- **Lean-free tools:** C99 trace recorder (`recorder/`) and OASIS clause lookup (`explain/`).
- **Oracle-backed tools:** Offline Trace Auditor (`audit/`) and trace scorecards (`explain/scorecard.py`), which invoke a standalone `lean_virtio_oracle` binary built with `lake build lean_virtio_oracle` (prebuilt release binaries are not currently published).
- **Outputs:** Terminal explanations with verbatim OASIS quotes, JSON, SARIF 2.1.0, and Markdown/HTML compliance scorecards linked into the [Specification Viewer](https://google.github.io/lean-virtio/).

```bash
# Run the auditor on a bundled example trace
python3 -B conformance/auditor/audit/lv_audit.py audit --explain \
    conformance/auditor/audit/examples/split_mmio_conformant.jsonl
```

See [`conformance/auditor/README.md`](conformance/auditor/README.md) for setup and [`conformance/auditor/QEMU_GUIDE.md`](conformance/auditor/QEMU_GUIDE.md) for a step-by-step QEMU walkthrough.

## Using `LeanVirtio` as a Lean 4 Dependency

`lean_virtio` has zero external Lake dependencies and uses Lean 4's `module` system (`leanprover/lean4:v4.35.0`). Add it to your `lakefile.toml`:

```toml
[[require]]
name = "lean_virtio"
git = "https://github.com/google/lean-virtio"
rev = "main"
```

Use `import LeanVirtio.Spec` for specification definitions only (without proofs), or `import LeanVirtio` for the full library. For layer-scoped entry points (`Virtqueue`, `Transport`, `Device`, `Proofs`, `Ambiguities`, `RC11`) and the OASIS section-to-module map, see [`docs/oasis-coverage.md`](docs/oasis-coverage.md#umbrella-entry-points).

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for contribution guidelines and Contributor License Agreement (CLA) requirements.

## Security

Eligibility for the [Google Open Source Software Vulnerability Rewards
Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

## License

Released under the Apache-2.0 License. See [LICENSE](LICENSE) for details.

The optional git submodule at `third_party/virtio-spec/` references the upstream [OASIS VIRTIO specification](https://github.com/oasis-tcs/virtio-spec), which is not included in this repository's source tree and remains governed by the OASIS IPR Policy (with `virtio-queue.h` under BSD-3-Clause).
