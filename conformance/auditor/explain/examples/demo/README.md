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

# Synthetic demo scorecard

Demo scorecards (`scorecard.json`, `scorecard.md`, and the self-contained
`scorecard.html`) are **generated on demand** and are never committed to the repository.
Generate them into a temporary directory such as `/tmp/sc` from the four synthetic
example traces in `conformance/auditor/audit/examples/`:

- `split_mmio_conformant.jsonl`: MMIO bring-up and split-queue service
- `packed_conformant.jsonl`: a packed queue, queue-only trace
- `pci_bringup_conformant.jsonl`: PCI bring-up with MSI-X, `EVENT_IDX` and a config change
- `split_mmio_used_len_overflow.jsonl`: the same synthetic reference device, mutated to
  over-report `used.len`

These traces exercise no real implementation, so the generated scorecard contains no
results for any real device. The mutated trace yields the single `violated` requirement,
`split.used.len_and_write_bounds` (§2.7.8.2), so the verdict at the top of `scorecard.md`
and `scorecard.html` is `FAIL`.

To generate the demo scorecard with Specification Viewer links (this needs the oracle), run:

```bash
python3 -B conformance/auditor/explain/scorecard.py conformance/auditor/audit/examples/*.jsonl \
    --out-dir /tmp/sc \
    --viewer-base https://google.github.io/lean-virtio/
```

To omit verbatim OASIS sentence text and quotes from all generated formats
(`scorecard.json`, `scorecard.md`, and `scorecard.html`), pass `--no-text`:

```bash
python3 -B conformance/auditor/explain/scorecard.py conformance/auditor/audit/examples/*.jsonl \
    --no-text --out-dir /tmp/sc \
    --viewer-base https://google.github.io/lean-virtio/
```

`conformance/auditor/explain/tests/test_lv_explain.py` generates this demo scorecard into a
temporary directory to check determinism, `--no-text` stripping across JSON/Markdown/HTML,
and verdict/schema invariants. The check is skipped when the oracle is missing.
