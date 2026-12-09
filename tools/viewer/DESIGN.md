# Design Rationale: LeanVirtio Specification Viewer

This document records *why* the viewer is built the way it is. `README.md` describes *what*
the pipeline and the page do; this file explains the design principles, the decisions taken,
the alternatives that were rejected and the prior work the design draws on. Read it before
changing the viewer, the enrichment exporter or the traceability rules.

## 1. Purpose and reader model

The viewer exists so that a human can answer one question quickly and correctly:

> *Does this OASIS VIRTIO sentence mean the same thing as this Lean definition or theorem?*

The readers are **not** Lean experts. Two primary reading workflows matter:

| Reader | Question they bring | What they must see first |
| :--- | :--- | :--- |
| Specification author / TC reviewer | "Where is clause X encoded, and did you read it the way I meant?" | The verbatim OASIS sentence, the exact Lean clause it maps to, and any interpretation choice or ambiguity counterexample. |
| Device / VMM engineer | "What does the executable check or step transition actually do, and on which inputs?" | The decision function or operational transition, the aligned branch for this rule, concrete examples, execution traces, and test vectors. |

Everything else (proof text, signatures, module paths) is available inline one click below,
without audit dashboards, triage banners, or administrative provenance stamps cluttering the
reading surface.

Walkthrough cards (`[[flows]]`: protocol overviews and multi-step algorithms) are read with a
second question, which the first one does not cover:

> *Does the Lean model perform the same steps in the same order as this OASIS procedure, and
> what did it leave out or do differently?*

Answering it needs a different unit of correspondence. A requirement is judged phrase against
identifier; a procedure is judged step against statement, in both directions: every OASIS step
must show either the Lean lines that perform it or the reason there are none, and the reader
must be able to see which Lean lines no step accounts for. Sections 3a and 4 record how the
walkthrough view serves that question.

## 2. Non-negotiable principles

### P-1. Zero heuristics

Every link, marker, hover and badge on the page comes from an **explicit, machine-checked
field** of `build/trace.json`. The renderer never matches identifiers by substring or
regular expression to decide what a token refers to, which line a sentence corresponds to, or
what a theorem proves. An earlier generation of the viewer did exactly that (substring
"focus needles", regex phrase anchors) and was removed because such links drift silently when
code is renamed and cannot be audited.

Where a correspondence is not machine-derivable, it is written down by a human as **explicit
data** (`traceability/ledgers/*.toml`) and then **validated fail-closed** (`check_trace.py`, rules
R8–R13). The build fails on a dangling or ambiguous claim; it never guesses.

### P-2. Two representations, not three

The two representations that must agree are the pinned OASIS text and the Lean source. The
project deliberately does **not** introduce a third, hand-written intermediate representation
(controlled-natural-language paraphrases, Gentzen trees, a JavaScript re-implementation of the
semantics) as the reader's basis for judgement, because such a representation needs its own
audit and tends to drift from both ends.

Consequences:

- Docstrings are shown, but **below** the formal statement in a collapsed *Author note*
  drawer. They never replace or obscure the statement.
- Template sentences such as "decision procedure `f` agrees exactly with property `P`" are
  generated **only from the kernel term shape** (an `Iff` conclusion), never written by hand.
- Examples are kernel-reduced literals of real sample constants and kernel-checked right-hand
  sides of `rfl` theorems, not evaluated by a hand-written interpreter.

### P-3. Provenance is structurally separated

Every displayed element belongs to one of four provenance classes in the underlying pipeline,
separated visually by layout hierarchy (verbatim OASIS and Lean code at top level; folded
author notes, signatures, and test vectors subordinate below; non-constructive `Classical.choice`
surfaced as a compact badge when present) rather than noisy administrative stamps on every table
or drawer:

| Class | Source | Examples |
| :--- | :--- | :--- |
| **P0 verbatim** | Pinned OASIS text (byte-identical to `build/sentences.json`), Lean source snippets | Sentence text, tables, C structs, source folds |
| **P1 kernel / elaborator-derived** | Lean `Environment`, `Expr`, delaborator, `.ilean` reference tables | Short statements, tokenized signatures (`type_tokens`, `conclusion_tokens`, `binder_info`), granular `shape_kind` (`Iff`, `implication`, `equality`, `existential`, `negation`, `conjunction`, `atomic`), symbol spans, literals, instances, closed-loop execution traces (`trace_runs` / `trace_steps` with structured `state_fields`), kernel axiom footprint (`Classical.choice`) |
| **P2 anchored claim** | Human-written data whose anchors are checked by the build | Alignments (`[[requirements.alignments]]` including `polarity`, `[[flows.alignments]]` including `status`), walkthroughs (`[[flows]]`, `related_flows`), unaligned-unit reasons (`[[flows.unaligned]]`), state correspondence (`[[flows.state_map]]`), explicit ambiguity anchors (`[ambiguities.AMB-xx]` `declarations`, `linked_flows`, `oasis_issue_slug`), glossary (`[[glossary]]`), dispositions |
| **P3 unverified prose** | Human-written text with no mechanical check | Docstrings ("author notes"), requirement summaries |

Readers can therefore tell *how much* to trust each pixel.

### P-4. Presentation never alters normative Lean sources or `@[oasis]` bindings

Normative `@[oasis]` bindings and the five semantic requirement fields (`actor`, `disposition`,
`feature_gate`, `modality`, `sentence_ids`) belong strictly to formal specification auditing.
Presentation work must therefore:

- never add or move `@[oasis]` attributes merely for viewer layout;
- never change Lean specification sources for presentation (the enrichment lives in a separate
  module, `LeanVirtio/Tools/TraceExport/Enrich.lean`, and only *reads* the environment);
- put human-written correspondence data in dedicated TOML sub-tables (`alignments`, `flows`,
  `glossary`).

The raw pretty-printed type (`pp_type`) is kept verbatim in the export; the short form
(`pp_type_short`) is an additional field.

### P-5. One self-contained file

`dist/index.html` has no external assets, no network access, no build-time JavaScript
toolchain, and must render acceptably with a schema-1 `trace.json` (every schema-2 field is
optional). This keeps the artifact reviewable, archivable alongside a specification revision,
and publishable without infrastructure.

## 3. The core problem and the core decision

Measurement of the previous viewer showed that the dominant obstacle was a **granularity
mismatch**: trace links were declaration-level (`@[oasis]` on a whole structure or function),
but readers think sentence-by-sentence. In the initial Virtqueue corpus, 52 of 208 bound
declarations were shared by several requirements; `walkSplitChain` alone was bound to six. A
reader saw the same 50-line function on six cards with no indication of which `if` branch
encodes which rule, and a nine-field structure on three cards with no indication of which field
encodes which sentence.

The decision was to add a **sentence-to-clause alignment layer** with two properties:

1. **Human-authored, machine-anchored.** An alignment names a sentence (and optionally an
   exact phrase of it) and a Lean target. The *claim* that they correspond is human (P2); the
   *anchors* are verified: the sentence belongs to the requirement, the phrase occurs exactly
   once, and the Lean target exists and is located by compiler data, not by text search.
2. **Compiler-located targets.** Two kinds of target are supported:
   - a *structure field projection* (or a bound declaration itself), located by the source
     range the compiler recorded for that projection;
   - a *branch inside a definition*, located by the elaborator's own reference table
     (`.ilean`): the usage of a constant such as `ChainErr.IndirectNotModelled` whose enclosing
     declaration is the named `in_decl`. If a constant is used more than once in that
     definition, the author must quote the verbatim line (`line_text`); ordinal selectors are
     deliberately unsupported because inserting an earlier usage would silently retarget them.

## 3a. Walkthroughs: step rows, range anchors and unit coverage

Measuring a real review of §2.7.13 (*Supplying Buffers to the Device*) in the first walkthrough
view showed that reusing the requirement-card layout and data model for procedures failed in
three ways:

1. **No vertical correspondence.** The OASIS pane listed every unit of the walkthrough and the
   Lean pane stacked excerpts, theorems and complete declarations. The excerpt for the step being
   read was rarely on screen, and clicking a phrase scrolled the page, often moving the clicked
   phrase itself out of view.
2. **Phrase-to-identifier granularity.** Most alignments highlighted one identifier on one line,
   several steps pointed at the same line and each repeated it, and a branch excerpt showed the
   line before the identifier but not the line after it, cutting off the result of a condition.
3. **Coverage looked better than it was.** A unit counted as "linked" when it was merely listed
   in a walkthrough's `sentence_ids`; most listed units had no alignment and nothing said why.

The decisions:

- **Rows, not panes.** A walkthrough card is a list of rows. A row holds one OASIS unit and the
  Lean lines aligned with it, so the correspondence is spatial and clicking needs no scrolling.
  Consecutive units of one OASIS section whose excerpts are the same lines of one declaration
  share a row: the lines are printed once beside all the steps they implement. This grouping is a
  layout rule over validated line ranges (same declaration, claimed ranges at most two lines
  apart); it infers no correspondence.
- **Anchors that cover more than one identifier.** A branch alignment still starts from an
  elaborator-recorded usage of a constant. Two additions let it claim what a step actually
  covers: `end_line_text` extends the claim down to one verbatim line of the enclosing definition
  (a condition together with its result), and `all_usages = N` claims every usage site of the
  constant inside the definition (the same field set in each case of a pattern match) and states
  how many there are. Both are validated fail-closed; neither guesses a block from indentation.
  The stated count matters: without it, a usage added to the definition later would widen the
  claim while the build stayed green, which is the silent retargeting that ruled out ordinal
  selectors in §3.
- **Every unit accounted for (R12).** Each unit of a walkthrough is exactly one of: *aligned*;
  a sentence of a normative requirement (derived from the locked `sentence_ids`, shown as that
  requirement's chip); or *declared unaligned* with a reason (`narrative`, `not-modelled`,
  `subsumed` by a named aligned unit). An alignment may be marked `abstracted` with a mandatory
  note when Lean realises the step in a deliberately different shape. The build fails on a unit
  in none of these classes. The classes and notes are human claims (P2/P3): the build checks
  that they exist and are well-formed, not that they are right.
- **Per-walkthrough unit accounting.** Each walkthrough card displays its own interactive
  `aligned` / `normative clause` / `stated reason` row-filter chips directly above the step rows.

## 4. Decisions and rejected alternatives

| Decision | Chosen | Rejected | Why |
| :--- | :--- | :--- | :--- |
| Where alignment data lives | `[[requirements.alignments]]` in `traceability/ledgers/*.toml` | `@[oasis]` attributes on field projections; a term-level macro wrapping sub-expressions | Both change Lean sources; the attribute variant changes the normative bindings; the macro variant leaks wrapper syntax into the verbatim source display. |
| How branch targets are located | `.ilean` usage ranges with the enclosing declaration name | Kernel `typeDeps`/`valueDeps`; substring search for the constant name | Kernel dependencies of a structurally recursive function point only at its internal auxiliary (`walkSplitChain._f`), so the body constants are invisible. Substring search is a heuristic (and `WriteFollowedByRead` occurs on three lines of the file). |
| How statement tokens get hover links | `ppExprWithInfos` term info (head constant of the tagged term; local variables clear the tag) | Lexical matching of short names against a dictionary | Short names collide with local binders (`isWrite`, `len`, `size`) and with sibling projections (`SplitDesc.toRange` vs `PackedDesc.toRange`). |
| How source snippets get hover links | `.ilean` usages inside the declaration | Re-elaborating the modules at export time; adding a documentation library as a lake dependency | Re-elaboration multiplies export time; a new dependency breaks the zero-dependency, offline-buildable standalone package. The `.ilean` files are produced by the normal build for free. |
| Which constants get links | Only constants present in `symbol_index` | Every referenced constant | Standard-library constants (`Bool`, `And.left`, …) have no entry to show; linking them would produce dead links. |
| Equivalence wording | Only when the theorem's conclusion (after the binder telescope) is an `Iff` application | "Refinement theorem present ⇒ equivalent" | A clear majority of refinement theorems are one-directional soundness lemmas; showing ⇔ for them would overstate the assurance. |
| Layout-preserving OASIS tables / code | Separate `display_html` whose `plain_text` must equal the pinned sentence text (R9) | Changing the sentence inventory; stripping tags for comparison | The inventory is hashed as part of the R1 pin check. Plain tag stripping leaves HTML entities (`&gt;`) in the 13 code units containing `<`, `>` or `&`, so parity must go through the same `plain_text` normaliser that produced the inventory. |
| Prose units | Left as pinned text | Re-rendering prose from LaTeX with `<sup>`, `<code>` etc. | The HTML-side sentence splitter can diverge from the plain-text splitter on future specification revisions; tables and code carry almost all of the readability gain. |
| Example values | `whnf` of parameter-less sample constants, shown only when the result is a constructor application; function-typed samples shown as source | Evaluating function-typed samples over a chosen domain | A domain choice is arbitrary and a hand-written evaluator is a third representation. |
| Counterexample tables | `Eq`/`Ne`-conjuncts of ambiguity theorems (`f a₁ … aₙ = / ≠ v`, rendered with clickable `.lk-sym` function links and explicit `op` column) plus syntax-highlighted leading `have` bindings | Only `have` bindings or unhighlighted plain text | Only one of the ambiguity theorems uses `have`; others apply functions directly or assert `Ne` (`≠`) inequalities. |
| Symbol detail UI | Inline peek box under the current declaration | Slide-over drawer covering the Lean column | The drawer destroys the side-by-side comparison the page exists for. |
| Dependency visualisation | Per-card assurance strip | Global dependency-graph tab | A whole-project graph needs layout code and has little audit value; the per-card strip answers the auditor's question directly. |
| Card layout & detail hierarchy | Single unified layout: eye-level aligned clause slices (with `"phrase" ↔ Target`), unfolded full primary Lean declarations (header attributes stripped), and folded secondary metadata/drawers | Separate Audit / Engineer / Lean density modes or a mode showing only paraphrases | A single hierarchy lets readers verify 1-to-1 clause mappings and read full surrounding structures simultaneously without toggling modes or hiding formal statements (P-2). |
| Descriptive protocol & algorithmic prose | `[[flows]]` walkthroughs validated fail-closed by R11–R13, rendered in a dedicated `Walkthroughs` tab and inline inside `Verbatim OASIS`, pairing operational `driver-step` / `device-step` / `coupled-step` functions with round-trip & soundness theorems, kernel-reduced `trace_steps` execution tables, OASIS defect counterexamples, and downstream normative `[[requirements]]` | Adding `@[oasis]` tags on operational driver/device code; placing bare `def`s beside sentences without perspective tags or soundness anchors | Adding `@[oasis]` tags on non-normative operational code violates P-4. Bare operational `def`s without explicit producer/consumer perspective tags and round-trip theorems cannot be audited against protocol digest sentences or multi-sentence walkthrough loops. |
| Navigation | Inline expansion in the full-text view, bidirectional requirement ↔ walkthrough chips, URL-persisted filters, deep links per sentence | Switching views and resetting filters on every chip click | Loses the reader's place and context (split-attention). |
| Walkthrough card layout | Step rows: one OASIS unit beside its Lean lines; units sharing the same lines share a row; evidence and complete declarations full-width below | Two long side-by-side panes (the requirement-card layout); a third, always-visible column with the complete source | Two panes give no vertical correspondence once a card spans several screens. A third column leaves too little width for code; with rows a click needs no scrolling, and the complete declaration is one explicit jump away. |
| Extent of a branch excerpt | The claimed lines, plus one dimmed context line on each side; the claim is widened only by explicit `end_line_text` / `all_usages` data | Inferring the enclosing `if … then … else` or `| pat =>` block from indentation or keywords | Block inference is a heuristic (P-1) and silently changes what is claimed when code is reformatted. Dimming separates context from claim. |
| Claiming several usage sites | `all_usages = N`: every `.ilean` usage of the target inside `in_decl`, with the expected number of sites | Whitespace-sensitive `line_text`; ordinal selectors; "all usages" without a count | Two cases of a pattern match can contain textually identical lines, which `line_text` cannot tell apart; ordinals retarget silently. "All usages" needs no text match, and the count turns a usage added or removed later into a build error instead of a silently different claim. |
| Units with no Lean counterpart | Required reason per unit (R12); units owned by a normative requirement are recognised from locked data | Leaving them unmarked; requiring a hand-written reason for every unit | Unmarked units make "intentionally not modelled" indistinguishable from "forgotten". Deriving the requirement-owned ones avoids restating locked data by hand. |
| OASIS variable ↔ Lean state | `[[flows.state_map]]` pairs an OASIS term that occurs in the walkthrough with an exported Lean symbol reachable from its declarations | Mapping OASIS variables to local binder names (`b` ↔ `reg`) | Local binders are not exported and could only be checked by text search; such hints belong in an alignment `note`. |
| Scrolling on marker click | Scroll only when the clicked element and its counterpart both fit in the viewport afterwards; far navigation through explicit controls (source-location button, gutter marker) | `scrollIntoView` on the counterpart | Scrolling to a far counterpart moved the clicked phrase off screen in 22 of 95 measured clicks (37 of 95 on a smaller viewport), which loses exactly the pair the reader wanted to compare. |
| Phrase highlighting in tables and listings | Match on whitespace-collapsed text, map back to the displayed layout, and abort the build if a span cannot be placed | Exact substring search on the displayed HTML, silently skipping misses | The pinned text has collapsed whitespace and the display keeps line breaks, so spans over a line break were never highlighted; a marker without a highlighted phrase must not ship. |
| Witness and ambiguity/defect theorems (walkthrough and requirement cards) | Kernel-derived example / execution-trace / counterexample table first; the closed theorem statement folded directly below (`tables_first = True`); paired R3b positive (`Acceptance ✓`) and negative (`Minimal violation ✗`) witnesses plus `Write confinement proofs` surfaced explicitly when present | Statement first, as for primary definitions and refinement theorems | Closed witness and counterexample statements are long literal-instantiated terms that buried the table; the table is derived from the same kernel term (P1), so it is not a third representation. Primary definitions and refinement theorems remain unfolded. |
| Marker numbering on walkthroughs | OASIS reading order (sentence order, then position of the phrase) | Order of entries in `traceability/ledgers/*.toml` | A walkthrough spans dozens of units; numbers that jump (`⑪` before `①`) make the reader hunt. Requirement cards keep their authored numbers. |
| Multi-layer & OASIS Spec-Book navigation | Chapter-first **OASIS Spec-Book** reader built deterministically from OASIS section numbers (`sentences.json` + `trace.json`) that opens **directly on the first OASIS section** (`BOOK.default_node`, e.g., `§2.1–§2.4, §2.9, §2.11`) in the primary **`Verbatim OASIS`** tab: a left sidebar containing solely the searchable hierarchical **OASIS Chapter Tree** (`OASIS VIRTIO 1.4`, `Collapse` / `Expand`, `#book-toc-filter`, `Ch. 2`–`Ch. 6`, `Appendix A`, plus automatic data-driven `Ch. 5 Device Types` `§5.<k>` nodes using verbatim OASIS titles and auto-expanded `§5.<k>.<m>` sub-nodes when `>= 10` reqs or `>= 25` units, and arbitrary `Ch. N` chapters) with **live scroll-spy** (a dynamic in-page `#book-page-toc` sub-list under the active leaf/single-child section tracking OASIS subsections, walkthrough steps, requirements, or ambiguities as the reader scrolls, and descendant `.scroll-current` chapter-tree tracking when scrolling parent chapters or `__search__` views), focused section headers (`#book-section-header`) with clickable breadcrumbs (`Ch. X › Parent › Current`) + section title + local 4-tab bar (`Verbatim OASIS | Walkthroughs | Requirements | Ambiguities`, muting empty tabs), compact `← Previous | ↑ Top | Next →` pagination (`#book-pager`), topbar in-section live filter (`#search-input`) + zero-dependency `Cmd+K` / `/` **Command Palette** (`#cmdk-modal`) searching chapters, subsections, requirements, walkthroughs, ambiguities, defects, and `#symbol-index` constants (plus `"Search all sections for '<q>'"` entering `__search__` mode with a `"← Back to section"` button), and zero-DOM-duplication node-scoped routing (`data-book-node` / `data-book-nodes`) with full deep-link and legacy `?view=` URL compatibility | An Overview/Stack Atlas dashboard landing page, a Global Audit Index sidebar, disposition/audit triage banners, a single flat 100+ card infinite scroll behind 4 top-bar view tabs, starting sections on extracted normative fragments ahead of the verbatim OASIS prose, a static sidebar that stays frozen while scrolling long sections, hardcoded `split`/`else` binary bucketing, duplicating card DOM per section, or positional `#oasis-sec-{idx}` anchors | Readers open a Spec-Book to read OASIS prose in context first (expanding inline Lean mappings on demand) and then step progressively into procedural `Walkthroughs`, individual normative `Requirements`, and `Ambiguities`. Live scroll-spy keeps the sidebar continuously synchronized across both leaf subsections and multi-section chapters while zero DOM duplication and stable `#oasis-sec-<number>` anchors scale automatically to Chapter 5 devices and future OASIS chapters with zero hardcoding. |
| Whole-declaration & multi-line alignments | Subtle left-bar + light tint (`.align-block`) for `declaration`-mode or `> 6`-line spans; on requirement cards, `declaration`-mode alignments targeting a long (`> 8`-line) primary declaration already unfolded below render as a compact anchor-only `.clause-head` (`.clause-compact`); on walkthrough cards, `> 20`-line repeated `declaration`-mode excerpts show a 4-line preview + `<details class="excerpt-more">` | Solid yellow background wash across 10–150 lines and printing the same primary declaration twice back-to-back | Solid highlight walls impair syntax legibility, and back-to-back copies of the same primary declaration force unnecessary scrolling without adding provenance. |
| Terminology & clean reading chrome | Hybrid UI labels pairing plain-English concepts with Lean terms (`Spec rule (Prop)`, `Executable check (decision)`, `Refinement & equivalence theorems`, `Examples & witnesses`), and role-aware granular `shape_kind` badges inside `role == "refinement"` ONLY (keeping `⇔ equivalence` strictly for kernel `Iff` and suppressing shape badges on witness/ambiguity theorems), with zero administrative stamps (`Needs attention`, `ANCHORED CLAIM`, `UNLOCKED`, `KERNEL-REDUCED`, `KERNEL-CHECKED`, `partial N/M`, `declaration-level`, lock badges, or polarity badges `¬ violation` / `✗ rejected` / `✓ requires`) | Lean-only jargon in headings, showing `→ soundness lemma` on closed counterexamples, or repeating provenance/audit/polarity badges on every drawer, clause, and table | Non-Lean reviewers can orient immediately while Lean readers keep exact terminology and read specification clauses, alignment notes, and tables without visual badge clutter. |
| Keyboard & screen-reader parity | Focusable empty `<button class="ln-gutter">` on interactive walkthrough gutters (keeping `<code>` textContent byte-identical to clean Lean source), sticky `.oasis-sticky` / `.flow-sticky` prose panes (degrading to static on narrow screens), responsive slide-out sidebar drawer (`<= 1160px`), and non-destructive `CSS.highlights` search highlighting | Adding visible text inside gutter buttons, leaving wide cards stacked at `1100px`, or mutating `<code>` DOM nodes with `<mark>` during text search | Preserves the `strip_tags(code) == clean_source` invariant while keeping keyboard navigation, side-by-side comparison, and search highlighting intact across desktop and laptop viewports. |
| Execution-trace delta readability & multi-run witnesses | Kernel-exported structured `state_fields` (`[{k, v}]` + `outcome_head`, P1) compared by exact field key across consecutive steps (highlighting added/mutated `.sf-changed` fields and dimming unchanged `.sf-same` fields at WCAG AA `>= 4.5:1`), plus multi-run `trace_runs` sub-headers (`Run i/N · runner (K steps)`) with per-run delta reset | Regex-parsing pretty-printed `{ k := v }` strings in Python/JS, using low `opacity` for dimmed fields, or dropping secondary runs from multi-transport witnesses | Respects P-1 (zero heuristics), keeps dimmed fields accessible in both themes, and exposes every run of coupled PCI + MMIO witnesses. |
| Axiom provenance & ambiguity anchoring | Compact `Classical.choice` micro-badge in declaration headers, tooltips and peeks only when `"Classical.choice"` is in `axioms`; explicit `[ambiguities.AMB-xx]` `declarations`, `oasis_issue_slug`, and `linked_flows` (falling back to role scraping only when absent), plus a dedicated **Walkthrough Specification Defects** section in `#view-ambs` and **Coupled walkthroughs** (`related_flows`) chips | Scraping all roles from shared requirements on `AMB-xx` cards or hiding walkthrough counterexamples outside the Walkthroughs tab | Surfaces non-constructive axiom dependencies without per-declaration badge clutter, eliminates cross-contamination on `AMB-01` while populating downstream `AMB-*` cards, and unifies all specification defects in one audit view. |
| Bundle compaction (`symbol-index` v2) | Versioned string-interned `#symbol-index` JSON (`{"_v": 2, "_s": [...], "d": {...}}`) interning repeated symbol/file/requirement/axiom strings as integer indices, omitting same-line `end_line` in `refs` tuples, and omitting redundant defaults — transparently decoded alongside legacy v1 plain dicts at boot | Embedding raw repeated fully-qualified constant strings on every `.ilean` ref or splitting into external JSON assets | Cuts `#symbol-index` JSON size by >30% (~1.5 MB saved) while preserving P-5 (single self-contained HTML file) and v1 backward compatibility. |

## 5. Prior work and what was borrowed

Most of the presentation techniques are transferred from existing work; the contribution of
this viewer is to realise them under the constraints of §2 (no heuristics, no third
representation, presentation neutrality, one self-contained file). The table names the sources.

| Source | Technique borrowed | Where it appears |
| :--- | :--- | :--- |
| **Lean blueprint** (P. Massot, `leanblueprint` / plasTeX; used by the PFR and Equational Theories projects) | An informal statement paired with its `\lean{}` declaration; dependency graph with status colours (stated / proved); the informal text is the reading surface, the Lean statement is the judgement | Assurance strip colours; author notes kept next to, but subordinate to, the formal statement (P-2) |
| **Alectryon** (C. Pit-Claudel, SLE 2020), **Verso** / **doc-gen4** (Lean FRO) | Hovers and definition links derived from the real parser / elaborator (InfoTree) rather than from regexes; proofs folded behind the statement | `pp_type_tokens` from `ppExprWithInfos`, `.ilean` usage spans, symbol dictionary, folded proofs |
| **Isabelle/DOF** (A. D. Brucker and B. Wolff, SEFM 2019; CENELEC 50128 ontology) and Isabelle document antiquotations | Typed, machine-checked links between informal certification text and formal items; a dangling or ill-typed link is a build error | `[[requirements.alignments]]`, `[[glossary]]`, rules R8 and R10 (fail-closed) |
| **NASA FRET** (D. Giannakopoulou et al., IST 2021; A. Mavridou et al., RE 2020) and **EARS** (A. Mavin et al., RE 2009) | Requirements decomposed into coloured fields (scope / condition / component / response); a "Semantics" pane with a generated paraphrase, a diagram and simulation | Structured card header (actor · modality · feature gate · section); template wording generated only from the term shape; example, instance and vector tables |
| **nl2spec** (M. Cosler et al., CAV 2023); **JISET / ESMeta** (J. Park et al., ASE 2020, PLDI 2023) | Sub-translation tables aligning natural-language phrases with sub-formulas; synchronized highlighting of a specification step and its mechanized counterpart | Alignment markers ①②… with bidirectional highlighting between the OASIS phrase and the Lean field or branch |
| **WebAssembly SpecTec** (D. Youn et al., PLDI 2024) | One formal source generates both the formal rules and the prose; prose is never an independent source of truth | Principle P-2; ⇔ / → wording derived from the `Iff` shape of the kernel term |
| **Sail / asciidoctor-sail** (RISC-V ISA manual), **Arm ASL** pseudocode pages, **ecmarkup** (ECMA-262) and test262 `esid`, **Catala** (D. Merigoux et al., ICFP 2021) | Formal code transcluded by name into the normative document; stable per-clause / per-step anchors; literate interleaving of law text and code | Inline Lean expansion in the `Verbatim OASIS` tab; `#sent-…` deep links; table / code units rendered in place |
| **Alloy** instance visualisation (D. Jackson; N. Danas et al., SEFM 2017), A. Gerdes et al., "Understanding Formal Specifications through Good Examples" (Erlang Workshop 2018), C. Newcombe et al., "How Amazon Web Services Uses Formal Methods" (CACM 2015) | Concrete instances, counterexamples and traces are the most effective comprehension and persuasion device for non-experts | Kernel-reduced example values, counterexample tables of the ambiguity theorems, executable-oracle test vectors |
| Traceability research: O. Gotel and A. Finkelstein (RE 1994), Y. Li and W. Maalej (REFSQ 2012: matrices for overview, graphs for relations, hyperlinks for navigation), J. Cleland-Huang et al. (FOSE 2014); DO-178C / DO-333 bidirectional tracing | Link granularity is a design variable; coarse links raise audit cost; trace both requirement → code and code → requirement | Sentence-level alignments, `"Also formalizes"` / `"This declaration formalizes"` reverse links, untraced-predicate diagnostics |
| Cognitive-load research: split-attention effect (P. Chandler and J. Sweller, 1991), focus+context (G. Furnas, 1986) | Keep related information spatially together; focus without losing context | Inline peek instead of a drawer; inline expansion instead of view switching; filter-preserving navigation |
| **AWS Cedar** (OOPSLA 2024) | An executable Lean specification as the ground truth, with plain-English properties pointing at named theorems and differential testing as evidence | Pairing of each requirement with named theorems, witnesses and oracle vectors |

What is specific to this viewer rather than borrowed:

- Locating branch-level targets through the elaborator's `.ilean` reference tables keyed by the
  enclosing declaration (kernel dependencies of structurally recursive functions point only at
  the internal auxiliary, and text search is a heuristic).
- Verifying layout-preserving OASIS display by normalising it with the same `plain_text`
  function that produced the pinned sentence inventory (R9), without mutating the inventory.
- The four provenance classes (P0–P3) separated structurally, with primary formal declarations
  always unfolded and secondary prose/signatures folded cleanly below.
- Deciding the "equivalence" wording from the `Iff` shape of the kernel term after the binder
  telescope, because most refinement theorems in this project are one-directional.

Not borrowed: learned models that paraphrase or score informal–formal alignment (e.g.
back-translation faithfulness scoring). They may help an offline review, but using them as the
displayed basis for judgement would widen the human trusted computing base. Also not borrowed:
documentation-generator libraries as build dependencies or re-elaboration of the sources at
export time, which would break the zero-dependency, offline-buildable standalone package.

## 6. Data flow

```
third_party/virtio-spec/*.tex, *.h, *.c ──oasis_tex.py──▶ build/sentences.json (generated, hashed)
                                      └────────────────▶ display_html for table/code units (R9)
LeanVirtio (Virtqueue, Transport & Device specs + proofs) ──lake build──▶ .olean + .ilean reference tables
          └──lake exe trace_export──────▶ export.json  (kernel hashes + enrichment fields)
traceability/ledgers/*.toml (dispositions [normative fields] + alignments + flows + glossary)
          └──check_trace.py (R1–R13)────▶ trace.json schema 2
                                           (requirements + flows + alignment + evidence,
                                            per-flow unit_status / coverage / state_map,
                                            symbol_index, sentences_display, sentences_ordinals,
                                            glossary, policy_matrix / policy_matrices, vectors,
                                            counts, diagnostics)
          └──build_site.py + template.html ▶ dist/index.html (single file)
```

The exporter and `check_trace.py` are the only places that *interpret* anything; the renderer
only lays out validated data.

## 7. How to extend

- **Add an alignment**: append a `[[requirements.alignments]]` entry under the requirement in
  `traceability/ledgers/*.toml`. Prefer a projection target for structure fields and an
  `in_decl` + constant target for branches. Run `check_trace.py`; R8 tells you precisely why an
  entry is rejected (foreign sentence, non-unique span, unknown target, zero or several usages,
  theorem `in_decl`, unrelated parent structure).
- **Add a protocol or algorithm walkthrough**: append a `[[flows]]` entry
  (`<domain>.flow.*` across Virtqueue domains `split`, `packed`, Transport domains `lifecycle`,
  `config`, `bridge`, `pci`, `mmio`, Device domains `console`, `entropy`, or any future domain) with `kind` (e.g. `"protocol"`,
  `"algorithm"`, or any custom flow kind — filter pills are generated dynamically), `actor`,
  `sentence_ids`, `declarations` (operational functions / data structures), `theorems` (required
  round-trip / soundness / equivalence theorems referencing `declarations`), optional `witnesses`
  (closed trace executions across Virtqueue, Transport, and Device domains producing kernel-reduced `trace_steps` tables), optional `defects`
  (OASIS counterexamples), `related_requirements`, and `[[flows.alignments]]` (each carrying an
  explicit `perspective`). R11 checks all anchors and rejects unknown TOML keys fail-closed
  without altering normative `@[oasis]` bindings. R12 requires every unit in `sentence_ids` to be
  aligned, owned by a requirement, or listed in `[[flows.unaligned]]` (`status = "narrative" |
  "not-modelled" | "subsumed"`, a `note` for the last two, `by = "<aligned sentence id>"` for
  `subsumed`), and R13 checks temporal/causal flow-ordering closure.
- **Claim more than one line**: on a branch alignment add `end_line_text = "<verbatim line>"`
  (unique inside `in_decl`, at or below the usage line) to claim a contiguous range, or
  `all_usages = N` (instead of `line_text`) to claim all `N` usage sites of the target.
- **Mark a deliberate difference**: add `status = "abstracted"` and a `note` to a
  `[[flows.alignments]]` entry.
- **Add a state correspondence**: append `[[flows.state_map]]` with `oasis_term` (must occur
  verbatim in a unit of the flow) and `lean` (an exported symbol that is one of the flow's
  `declarations`, a field of one, or referenced by one).
- **Add a glossary term**: append `[[glossary]]` with `term`, `aliases`, `kind`, `lean`. R10
  requires the Lean name to exist and the term (or an alias) to occur in the pinned text.
- **Add a policy matrix**: emit a titled entry in `policy_matrices` (each with `title`, optional
  `heading`/`summary`, `trigger_decls`, optional `ambiguity_ids`/`domains`/`sections`, `fields`,
  and `columns`); the legacy singular `policy_matrix` remains supported for `ChainPolicy`.
- **Add a test-vector suite**: add `lean_decl` (or `lean_decls`) to the suite JSON under
  `tests/oracle/vectors/`; the viewer attaches the table to each named declaration.
- **Add a new enrichment field**: implement it in `LeanVirtio/Tools/TraceExport/Enrich.lean` as a pure function of
  the environment, pass it through `check_trace.py` (`ENRICH_FIELDS`), and make the renderer
  treat it as optional. Never derive it from source text.
- **Do not**: add `@[oasis]` attributes for presentation, add a lake dependency, fetch anything
  at page load, or render a hand-written paraphrase above the formal statement.

## 8. Known limits

- Alignment coverage is incremental: in the initial Virtqueue corpus (92 required sentences),
  alignment coverage started at 28 and reached all 75 in-scope required sentences (leaving only
  out-of-scope sentences without alignments). Additional specification layers (such as
  Transport and Chapter 5 Devices) extend alignment coverage incrementally; any unaligned sentences fall back to
  declaration-level rendering without clause-level highlights.
- Alignments and glossary entries are human claims; the build checks their anchors, not their
  meaning. Review them like code. The same holds for walkthrough `status` values, unaligned
  reasons and state-correspondence pairs: R12 guarantees that every unit is classified, not that
  the classification is right.
- Walkthrough coverage is checked from OASIS to Lean only. The complete declarations label the
  lines that are aligned, but lines no step accounts for are not yet marked or counted, and
  theorems and execution-trace steps are attached to the card, not to individual steps.
- An alignment whose target is a namespace member of a bound structure (for example a
  `PackedDesc.isWrite`-style function declared outside the structure body) is accepted in
  projection mode and shown in its row, but has no line in a complete declaration on the card.
- The `.ilean` format is a toolchain artifact (version 5 at the time of writing). A version
  change fails R8 explicitly; the fallback is to match usage ranges against the declaration's
  line range instead of the recorded enclosing name.
- The page is large (several MB uncompressed) because every token and line carries data; the
  embedded source snippets of the symbol index are the first thing to drop if size matters.
- Prose units are not re-rendered, so inline math and field names in prose appear as in the
  pinned text (`2^32`, `flags`).
