# How to contribute

We'd love to accept your patches and contributions to this project.

## Before you begin

### Sign our Contributor License Agreement

Contributions to this project must be accompanied by a
[Contributor License Agreement](https://cla.developers.google.com/about) (CLA).
You (or your employer) retain the copyright to your contribution; this simply
gives us permission to use and redistribute your contributions as part of the
project.

If you or your current employer have already signed the Google CLA (even if it
was for a different project), you probably don't need to do it again.

Visit <https://cla.developers.google.com/> to see your current agreements or to
sign a new one.

### Review our community guidelines

This project follows
[Google's Open Source Community Guidelines](https://opensource.google/conduct/).

## Contribution process

### Code reviews

All submissions, including submissions by project members, require review. We
use GitHub pull requests for this purpose. Consult
[GitHub Docs](https://docs.github.com/en/pull-requests) for more
information on using pull requests.

### Lean 4 & traceability conventions

- `lakefile.toml` enforces `autoImplicit = false` and `warningAsError = true`.
- Files under `LeanVirtio/` use Lean 4's `module` system (`module`, `public import`,
  and `public section` where definitions are part of the public API). Avoid
  `import all` so private proof-body edits do not invalidate downstream modules;
  promote shared proof helpers to `@[oasis_helper]` instead.
- See [`docs/layout.md`](docs/layout.md) for the `Spec/` ↔ `Proofs/` mirroring rule,
  [`docs/device-spec-guide.md`](docs/device-spec-guide.md) when adding a new Chapter 5 device,
  and [`tools/viewer/DESIGN.md`](tools/viewer/DESIGN.md) §7 before adding sentence-to-clause
  alignments, walkthroughs, glossary terms, or test vectors.

### Local build cache (Lake 5.0)

When switching branches or working across multiple git worktrees, you can enable
Lake 5.0's content-addressed artifact cache (stored under `~/.cache/lake` via
hard links, with no extra disk usage on the same filesystem):

```bash
export LAKE_ARTIFACT_CACHE=1
export LAKE_RESTORE_ARTIFACTS=1
lake build
```

Set `LAKE_RESTORE_ARTIFACTS=1` alongside `LAKE_ARTIFACT_CACHE=1` so `.lake/build/bin/lean_virtio_oracle`
and compiled `.olean` artifacts are materialized in `.lake/build/` for scripts
that invoke them directly. Run `lake cache clean` to clear `~/.cache/lake`.

### Verification before submitting

Please run the full build, traceability, and viewer test suite (matching CI)
before opening a pull request:

```bash
git submodule update --init
lake build
lake exe lean_virtio_oracle --help
lake exe lean_virtio_oracle --self-test
lake exe trace_export --out build/export.json
python3 -B traceability/oasis_tex.py --write
python3 -B traceability/oasis_tex.py --check
python3 -B traceability/check_trace.py
python3 -B tools/lint/spec_structure.py
python3 -B tools/lint/build_hygiene.py
python3 -B run_tests.py --require-oracle --oracle .lake/build/bin/lean_virtio_oracle
python3 -B tools/viewer/build_site.py
```

### OASIS submodule

- Do not modify the pinned OASIS VIRTIO 1.4 git submodule under
  `third_party/virtio-spec/`; its extracted files (`split-ring.tex`,
  `packed-ring.tex`, `virtio-queue.h`, transport and device `.tex`/`.c` files)
  are SHA-256-pinned in `traceability/oasis_tex.py`.
