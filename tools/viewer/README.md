# LeanVirtio Specification Viewer

This directory implements the zero-heuristic **LeanVirtio Specification Viewer** (`build_site.py` -> `dist/index.html`) for `lean-virtio`.

The design principles, decisions and rejected alternatives behind it are recorded in [`DESIGN.md`](DESIGN.md).

## Usage & Testing

```bash
# Initialize OASIS submodule and build dist/index.html
git submodule update --init
python3 -B tools/viewer/build_site.py

# Force a fresh `lake build` + `trace_export` even when build/export.json exists
python3 -B tools/viewer/build_site.py --refresh

# Run viewer unit & full-build tests
python3 -B -m unittest discover -s tools/viewer/tests -v
```

## Architecture

Unlike heuristic post-hoc viewers that match substrings or infer coverage categories by regex, `tools/viewer/build_site.py` is a pure renderer over machine-checked compiler reflection artifacts:

1. **Deterministic OASIS Sentence Inventory (`build/sentences.json`)**:
   - Generated at build time by `traceability/oasis_tex.py --write` from the SHA-256-pinned `third_party/virtio-spec/` git submodule (OASIS VIRTIO 1.4 LaTeX `.tex` chapters and `.h`/`.c` definition files across Virtqueue, Transport, and Chapter 5 Device layers).
   - Preserves exact OASIS section numbers (Virtqueue `§2.7`–`§2.8`, Transport `§2.1`–`§2.6`, `§2.9`, `§2.11`, `§3.1`–`§3.4`, `§4.1` PCI, `§4.2` MMIO, `§6`, Chapter 5 Devices, and appendices), nested list condition contexts (`context`), and RFC 2119 modalities across all extracted units.
2. **Kernel Environment Reflection (`lake exe trace_export` -> `build/export.json`)**:
   - Reads `@[oasis "<req.id>" <role>]` and `@[oasis_condition "<FEATURE>"]` attributes directly from Lean's compiled `Environment` along with source declaration ranges, types, `type_hash`, and kernel axiom footprints.
   - Exports elaborator-derived presentation data (normalized into `trace.json` keys by `check_trace.py`): namespace-aware short-printed signatures, punctuation-free statement tokens tagged with the constant they denote, kernel theorem shapes, kernel-reduced literals of witness constants, `have`/`Eq`/`Ne` decompositions of counterexample theorems, kernel-reduced step-by-step execution traces (`trace_steps` + `trace_runs`) across Virtqueue, Transport, and Chapter 5 Device witnesses, and `.ilean` usage ranges inside each declaration.
3. **Fail-Closed Validation (`traceability/check_trace.py` -> `build/trace.json`)**:
   - Enforces rules R1–R13: pinned OASIS inventory (R1), 100% required sentence coverage (R2), declarative `Prop` + `refinement` + `witness` role completeness (R3), feature-condition dependency reachability (R4), standard-3-axiom purity (R5), exact `§` section resolution (R6), bidirectional `AMB-*` ambiguity tracking across Virtqueue, Transport, and Chapter 5 Device clauses (R7), sentence-to-clause alignments (R8), layout-preserving table/code HTML parity (R9), glossary resolution (R10), protocol/algorithm walkthroughs (R11), per-unit walkthrough coverage (R12), and temporal/causal flow-ordering closure (R13).
   - Emits the validated payload containing per-flow `unit_status` / `coverage`, display-only `sentences_ordinals`, `symbol_index`, per-requirement `evidence`, kernel-reduced `policy_matrix` (renderer also accepts `policy_matrices`), and test `vectors`.
4. **Pure HTML Rendering (`tools/viewer/build_site.py` + `tools/viewer/template.html`)**:
   - **OASIS Spec-Book Reader**: Single self-contained HTML file (`dist/index.html`) with inline CSS/JS, zero external network dependencies, `Auto` / `Light` / `Dark` themes, hierarchical OASIS chapter sidebar with live scroll-spy, `Cmd+K` / `/` command palette, in-section live filter, and 4 local tabs per section (`Verbatim OASIS | Walkthroughs | Requirements | Ambiguities`).
   - **Requirement Cards**: Pair sticky verbatim OASIS units on the left with eye-level aligned Lean clauses, unfolded primary Lean declarations, verification summary, and folded proof/witness/confinement/ambiguity drawers on the right.
   - **Walkthrough Cards**: Step-by-step aligned rows pairing OASIS procedure units with exact Lean slices (merging adjacent steps that share lines, collapsing non-modelled/narrative/subsumed units, and rendering multi-run execution traces with step-delta highlighting).
   - **Fail-Closed Phrase & Symbol Links**: Every highlight span, symbol hover, inline peek, and glossary link derives from explicit validated `trace.json` fields (`symbol-index` v2 compacted JSON with legacy v1 compatibility); unplaceable spans abort the build. All schema-2 fields are optional for backward compatibility with schema-1 payloads.
