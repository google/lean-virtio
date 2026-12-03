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
[GitHub Help](https://help.github.com/articles/about-pull-requests/) for more
information on using pull requests.

### Verification before submitting

Please run the full build, traceability, and viewer test suite
before opening a pull request:

```bash
git submodule update --init
lake build
lake exe lean_virtio_oracle --self-test
lake exe trace_export --out trace/build/export.json
python3 -B trace/tools/oasis_tex.py --write
python3 -B trace/tools/oasis_tex.py --check
python3 -B trace/tools/check_trace.py
python3 -B trace/tools/spec_structural_audit.py
python3 -B -m unittest discover -s tests -v
python3 -B -m unittest discover -s viewer -v
python3 -B viewer/build_site.py
```

### OASIS submodule

- Do not modify the pinned OASIS VIRTIO 1.4 git submodule under
  `third_party/virtio-spec/`; its extracted files (`split-ring.tex`,
  `packed-ring.tex`, `virtio-queue.h`, transport and device `.tex`/`.c` files)
  are SHA-256-pinned in `trace/tools/oasis_tex.py`.
