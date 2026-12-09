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

# LeanVirtio Specification Viewer

`tools/viewer/` builds the standalone **Specification Viewer**
(`build_site.py` → `dist/index.html`) that pairs verbatim OASIS VIRTIO 1.4
text with its aligned Lean 4 definitions, proofs, execution traces, and
ambiguity counterexamples.

For design principles, rejected alternatives, and extension rules, see
[`DESIGN.md`](DESIGN.md).

## Usage & Testing

```bash
# Initialize the OASIS submodule and build dist/index.html
git submodule update --init
python3 -B tools/viewer/build_site.py

# Force a fresh `lake build` + `trace_export` even when build/export.json exists
python3 -B tools/viewer/build_site.py --refresh

# Run viewer unit & full-build tests
python3 -B -m unittest discover -s tools/viewer/tests -v
```

## Pipeline Overview

Rather than matching text with regexes or heuristics, `build_site.py` renders
a self-contained HTML page from four deterministic, machine-checked stages:

1. **OASIS sentence inventory (`build/sentences.json`)** —
   `traceability/oasis_tex.py` parses the SHA-256-pinned OASIS LaTeX/C sources
   in `third_party/virtio-spec/`, preserving section numbers, list contexts,
   and RFC 2119 modalities.
2. **Lean kernel reflection (`build/export.json`)** —
   `lake exe trace_export` reads `@[oasis]` attributes, declaration ranges,
   types, axiom footprints, `.ilean` reference spans, and kernel-reduced
   example/trace values directly from Lean's compiled environment.
3. **Fail-closed traceability check (`build/trace.json`)** —
   `traceability/check_trace.py` validates rules R1–R13 (see
   [`traceability/README.md`](../../traceability/README.md)) and emits the
   validated graph of requirements, walkthroughs, alignments, and test vectors.
4. **Pure HTML rendering (`dist/index.html`)** —
   `build_site.py` + `template.html` bundle everything into one offline HTML
   file with zero external assets:
   - Hierarchical OASIS chapter sidebar with scroll-spy, `Cmd+K` / `/` search,
     and 4 tabs per section (`Verbatim OASIS`, `Walkthroughs`, `Requirements`,
     `Ambiguities`).
   - **Requirement cards** pairing verbatim OASIS sentences with aligned Lean
     clauses, full primary declarations, and folded proof/witness drawers.
   - **Walkthrough cards** pairing multi-step OASIS procedures row-by-row with
     aligned Lean slices and step-delta execution traces.
   - All phrase highlights, symbol hovers, and glossary links come from
     validated `trace.json` fields; any unplaceable span aborts the build.
