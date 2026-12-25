---
name: spec-fidelity-check
description: >-
  Checks whether LeanVirtio definitions and public theorem statements match
  the pinned OASIS VIRTIO specification. Use when formalizing a requirement,
  reviewing a change for semantic fidelity, or auditing a section for missing
  or overly restrictive obligations. Don't use for proof-only refactors,
  formatting, or testing an implementation against the oracle.
---

# Check specification fidelity

Review without editing. Start at the repository root. Run
`git submodule status third_party/virtio-spec` and check for local edits in
that checkout. If it is missing, dirty, or at a different revision, report
that limitation and request the pinned source rather than using web prose.

## Choose the scope

- **Change:** Use the requested diff and local edits to identify affected
  requirements. Follow changed helpers to their callers and public claims,
  even if no `@[oasis]` tag changed. Use the ledger only to locate the text.
- **Section:** Enumerate obligations from the TeX, including included files,
  tables and referenced conditions. Starting from the ledger would miss
  unmapped obligations. Track each independently, even within one sentence.

## Derive the contract before reading the model

Read the surrounding text in `third_party/virtio-spec`, including the driver
and device normative blocks. Record the source location and write down:
who acts, under what conditions, what must or may happen, and when an
observer can tell. Preserve negation, quantifiers, exceptions and ordering.
Distinguish recommendations from requirements and examples from mandates.
If two readings remain plausible, retain both until checking the model.

## Follow the mapping in both directions

Find every `sentence_ids` match in `traceability/ledgers/`, then search
`LeanVirtio/` for each requirement ID. For example:

```sh
git grep -n -F 'device-types/entropy/description.tex:drv-device-operation' -- traceability/ledgers
git grep -n -F 'entropy.op.driver_examine_written_len' -- LeanVirtio
```

A sentence can have both a formalized invariant and a `gap` for an action.
Check each row's actor, modality, feature gate, disposition and rationale.
Read linked ambiguities and compare their resolutions with the source.
For each changed public claim, also find the text authorizing its constraints.

Unfold definitions in `LeanVirtio/Spec/` through the actual transition or
observable result. Inspect theorem statements before proof bodies. Separate
what the hypotheses assume from what the conclusion establishes. Check
whether the inputs can arise and who supplies them. A function that slices
bytes at a supplied length does not show that a driver examined that length.
A final state alone cannot show that two operations occurred in order.

## Look for a distinguishing example

Keep actor, negotiated features, initial state and observation point fixed.
Compare the same input or short trace under both contracts:

- **Too weak:** What does Lean admit that the text forbids?
- **Too strong:** What permitted behavior does the specification predicate
  exclude? A reference implementation choosing one permitted behavior is
  not itself a restriction on all implementations.

Try the boundary on either side of a guard, a feature offered but declined,
or two histories ending in the same state. Check other applicable clauses
before declaring the example legal. Confirm it with an existing witness or
an isolated Lean evaluation when possible. Label hand traces as such.

## Report the result

Lead with mismatches. Give the TeX location and short quote, requirement ID
or missing mapping, Lean declaration and location, concrete example, expected
and actual outcomes, and how you checked them. Separate documented gaps,
ambiguous text and unverified suspicions from confirmed mismatches.
For a section, account for each obligation once and list unchecked items.
For a change, name the affected claims reviewed. Report no mismatch found
within that scope, not equivalence proved by passing tests or traceability.
