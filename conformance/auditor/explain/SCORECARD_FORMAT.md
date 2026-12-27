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

# `lv-scorecard-v1` and `lv-explain-v1` formats

This page specifies the JSON documents that `conformance/auditor/explain/` produces:

- `scorecard.py` writes `scorecard.json` (`lv-scorecard-v1`), plus a human-readable
  `scorecard.md` and a self-contained `scorecard.html` with the same content (§6).
- `lv_explain.py` writes the citation catalog (`lv-explain-catalog-v1`) and
  per-finding explanations (`lv-explain-v1`).

A future Specification Viewer overlay can join these documents to the viewer with the
stable `viewer_anchor` fragments described in §4. No viewer change is needed to use the
JSON today.

All three formats are deterministic. The same inputs always give byte-identical output:
there are no timestamps, every list has a defined order, and no absolute paths are
recorded unless they were passed in as input names.

## 1. Status vocabulary

| Status | Meaning |
|---|---|
| `violated` | At least one oracle verdict attributes a violation to the item (see §3). |
| `interpretation-dependent` | The item was exercised without a violation, but the verdict depends on an explicit ambiguity resolution or an `interpretation` disposition. The ambiguity resolution is an `ambiguity_ids` entry: an `AMB-*` record in `traceability/ledgers/*.toml`. |
| `conformant-exercised` | The item was exercised by at least one verdict and never violated. |
| `not-observable-for-actor` | The requirement (or queue clause) binds the peer actor, so the audited subject cannot be judged against it. Example: a `driver` rule in a device trace. This holds even when the peer actor was seen breaking the rule: such findings move to `peer_actor_violations` (see §3, Subject-actor rule), so no evidence is lost. |
| `unexercised` | No input contains evidence for the item. `reason` explains why when that can be derived, for example `out-of-scope disposition` or `no transport records in the inputs`. |

For an individual requirement or queue clause, a rule that does not bind the scorecard's
subject actor always takes `not-observable-for-actor` (see §3, Subject-actor rule). When
several requirements cite the same OASIS sentence, the sentence takes the strongest
status among them according to `status_order`:
`violated` > `interpretation-dependent` > `conformant-exercised` >
`not-observable-for-actor` > `unexercised` (so exercised subject evidence takes
precedence over a peer-actor rule citing the same sentence). Only a sentence that can be
violated takes `violated`: a required prose sentence with an RFC 2119 keyword other than
`MAY` / `OPTIONAL`. Descriptive text, sentences with no RFC 2119 keyword at all (e.g.
"... are expected to consult ..."), C listings and tables (`unit_kind` `code` / `table`)
and MAY-only sentences never take `violated`.

A violated requirement does not mark all of its violable sentences: only the ones its
violations break. Each violation names them with lowercase `sentence_focus` phrases
(from the lv_audit finding, else the default for its oracle reason,
`lv_explain.REASON_FOCUS`; e.g. `missed_must_irq` → "must send a
notification"). A sentence is marked when its text contains a phrase. If any violation of
the requirement has no focus, or the phrases match nothing, every violable sentence of
the requirement is marked, so a violation is never lost. The other sentences of the
requirement show `conformant-exercised` (or `interpretation-dependent`). The "Violated
OASIS sentences" list and `summary.required_sentences.violated` therefore count only
rules that were actually broken. Without the OASIS sentence inventory a sentence keeps
its requirements' status.

## 2. `scorecard.json` (`lv-scorecard-v1`)

```jsonc
{
  "schema": "lv-scorecard-v1",
  "oasis": {"tag": "v1.4-cs01", "commit": "<sha>", "title": "Virtual I/O Device (VIRTIO) Version 1.4"},
  "subject_actor": "device",            // "device" | "driver" | "mixed" (inputs, or --subject)
  "inputs": [{"name": "a.jsonl", "trace": "...", "subject_actor": "device",
              "verdict": "conformant", "steps": 39, "verdicts": 2, "errors": 0,
              "confinement_unobserved": false, "incomplete_evidence": false}],
  "status_order": ["violated", "interpretation-dependent", "conformant-exercised",
                   "not-observable-for-actor", "unexercised"],
  "summary": {
    "verdict": {"result": "fail",          // "fail" | "pass"; see "Verdict" below
                "violated_requirements": 1, "violated_queue_clauses": 2,
                "unattributed_errors": 0, "audit_errors": 1,
                "inputs_with_violations": 1, "evidence_gaps": 0},
    "requirements":       {"<status>": 0},   // every status key is always present
    "sentences":          {"<status>": 0},
    "required_sentences": {"<status>": 0},
    "queue_clauses":      {"<status>": 0},
    "by_layer":   {"queue": {"requirements": {..}, "sentences": {..}, "clauses": {..}},
                   "transport": {"requirements": {..}, "sentences": {..}},
                   "device":    {"requirements": {..}, "sentences": {..}}},
    "by_section": {"§2.7.8.2": {"<status>": 0}},  // keyed by a requirement's first section
    "peer_actor_violations": {"requirements": 0, "queue_clauses": 0}
  },
  "violations": [ /* subject findings, one row per (input, rule, section, message) */
    {"input": "x.jsonl", "lines": [36, 40], "count": 2, "layer": "queue", "actor": "device",
     "severity": "error", "rule": "split.used.len_and_write_bounds",
     "requirement": "split.used.len_and_write_bounds", "section": "§2.7.8.2",
     "message": "queue 0: used element id=1 reports len=200, ...",
     "quote": "The device MUST write at least len bytes ...",   // omitted with --no-text
     "quote_rfc2119": ["MUST"], "viewer_anchor": "#req-split-used-len_and_write_bounds",
     "ambiguity_ids": []}
  ],
  "evidence_gaps": [ /* missing evidence; never a violation */
    {"input": "x.jsonl", "line": null, "kind": "confinement_unobserved", "message": "..."}
  ],
  "requirements": [ /* one row per ledger requirement, sorted by id */
    {"id": "split.used.len_and_write_bounds", "layer": "queue", "title": "...",
     "actor": "device", "rfc2119": "MUST", "disposition": "formalized",
     "section": "§2.7.8.2", "sections": ["§2.7.8.2", "Appendix A"],
     "ambiguity_ids": [], "queue_clause_ids": [22],
     "viewer_anchor": "#req-split-used-len_and_write_bounds",
     "status": "violated", "reason": "",
     "evidence": {"exercised": 6, "violations": 1, "peer_violations": 0, "actor_mismatch": 0,
                  "peer_actor_violations": 0,
                  "first_violations": [{"input": "x.jsonl", "line": 36, "actor": "device",
                                        "reason": "used_len_exceeds_writable_cap", "tag": null}]}}
  ],
  "sentences": [ /* one row per OASIS sentence cited by any requirement, numeric section order */
    {"id": "split-ring.tex:dev-...#24faf1d1", "section": "§2.7.5.1", "layer": "queue",
     "required": true, "rfc2119": ["MUST NOT", "SHOULD NOT", "MAY"],
     "text": "A device MUST NOT write to a device-readable buffer, ...",   // omitted with --no-text
     "requirements": ["split.desc.no_write_readable"],
     "viewer_anchor": "#sent-24faf1d1", "status": "interpretation-dependent"}
  ],
  "queue_clauses": [ /* exactly 64 rows, ids 0..63 of the oracle CLAUSE_CATALOG */
    {"id": 63, "name": "consumer.contract.used_len_or_irq_violation",
     "section": "§2.7.8.2",            // display section: the requirement's first section,
     "oracle_section": "§2.7.8.2",     // else the oracle catalog's section
     "requirement": null, "mapping": "section",
     "candidates": ["split.used.len_and_write_bounds", "split.used.len_prior_to_idx"],
     "requirement_status": null,       // status of `requirement` (see legend in scorecard.md)
     "status": "violated", "reason": "", "evidence": {..}}
  ],
  "peer_actor_violations": [ /* findings against rules that do not bind the subject */
    {"kind": "requirement", "id": "packed.indirect.table_and_chaining_rules", "actor": "driver",
     "section": "§2.8.19", "violations": 1,
     "first_violations": [{"input": "f.jsonl", "line": 35, "actor": "driver",
                           "reason": "invalid_indirect_entry_flags", "tag": null}]},
    {"kind": "queue_clause", "id": 49, "actor": "driver", "section": "§2.8.19", "violations": 1,
     "first_violations": [..]}
  ],
  "unattributed_findings": [ /* findings with no derivable requirement, and protocol errors */
    {"input": "x.jsonl", "line": 12, "reason": null, "tag": "E:BAD_QSIZE", "actor": "device",
     "layer": "transport", "note": "no derivable requirement",
     "class": "error",                 // "error" (fails the verdict) | "policy"
     "severity": "error", "rule_id": "transport.bad_qsize", "requirement": null,
     "message": "..."}               // lv_audit's message, kept verbatim
  ]
}
```

`layer` on a sentence row is `queue`, `transport` or `device`. A sentence that is cited
by requirements from several layers gets the layer names joined with `+`.

## 3. How evidence is derived

The input is one or more `lv_audit.py audit --format json` documents (`lv-audit-v1`, see
`conformance/auditor/audit/TRACE_FORMAT.md`). `scorecard.py` can also take `.jsonl` traces and
audit them first, which needs the oracle.

The scorecard reads these fields:

- `verdict` (required: `"conformant"` or `"violations"`; `"error"`, an aborted audit, and
  missing/unknown values are rejected with exit code 2), `summary.findings.error`
- `subject_actor`
- `verdicts[]`, including `rule_id`, `message`, `severity`, `sentence_focus` and
  `ambiguity_ids`
- `exercised.clauses`
- `exercised.requirements`
- `confinement_unobserved`, `incomplete_evidence`, `incomplete_notes`

Every input is validated first: wrong types (e.g. `clauses: 5`, `clauses: "22,6"`, a list
as `requirement`, `exercised` that is not an object) are errors (exit code 2), never
iterated.

### Verdict

`summary.verdict.result` is `fail` when any of `violated_requirements`,
`violated_queue_clauses`, `unattributed_errors`, `audit_errors`, or
`inputs_with_violations` is non-zero, or whenever `violations[]` is non-empty, else
`pass`. `audit_errors` and `inputs_with_violations` only count inputs whose
`subject_actor` matches the scorecard's `subject_actor` (or all inputs when
`subject_actor` is `mixed`), so `--subject driver --fail-on-violation` on a device-only
bug exits 0 when no driver rule was broken. `--fail-on-violation` exits 1 on `fail`.
Queue clauses count on their own, so a section-mapped clause that reaches no requirement
(`consumer.contract.dirty_outside_writable` 62, the needs-reset latches 53 / 60, aliasing
54 / 61, in-order 52 / 59) still fails the verdict, and any unknown violated queue clause
id is routed to `unattributed_findings` (class `error`). `violations[]` lists every
finding that marked a subject requirement or clause `violated`, plus every `error`-class
unattributed finding; identical findings (same input, rule, section and message) are
folded into one row with all their `lines`.

### Evidence gaps

Missing evidence is reported in `evidence_gaps[]` and never counted as a violation or as
exercised (findings with `severity: "error"` or `outcome` in `2, 3, 4` are never treated
as evidence gaps):

- `confinement_unobserved: true` (queue records without `dirty`): the write-confinement
  clauses (`*.desc.no_write_readable` 6 / 38, `split.desc.no_write_desc_table` 7, and
  clause 62) and their requirements are not counted as exercised unless a verdict
  violated them.
- each `incomplete_notes[]` entry;
- findings with rule id `recorder.incomplete_trace`, actor `recorder` or
  `incomplete_evidence: true` (recorder `lv-rec:` notes, records lacking descriptors).

### Queue verdicts

Queue verdicts are records with `layer: "queue"` and carry the oracle `VERDICT` fields
`outcome`, `clauses`, `fault`, `err` and `reason`.

- **Exercised clauses.** Every non-empty clause slot of every verdict counts as
  exercised. `65535` marks an empty slot.
- **Violated clauses.** For outcome `2` (`spec_violation`) or `3`
  (`safety_or_contract_bug`), `lv_explain.violation_clauses()` decides which slots name
  the violation. The four slots are coverage attribution, not a list of broken rules. The
  rules are derived mechanically from the verdict record literals in
  `LeanVirtio/Oracle/Virtqueue/Session.lean`:
  1. **Slot 0** counts when either of these holds:
     - The reason is a fault token. Slot 0 is then `splitFaultClauseId` or
       `packedFaultClauseId` of the fault.
     - The reason's verdict record hard-codes slot 0.
  2. **The needs-reset latch clause** (catalog names `*.fault.needs_reset_latched`) counts
     when the reason's record hard-codes it and the verdict carries it.
  3. **The consumer-contract clauses** (`consumer.contract.*`) count whenever they are
     present.
  4. **Unknown reasons** fall back to every non-empty slot.
  5. **Used-buffer notification verdicts** (`missed_must_irq`) are disambiguated by
     reason, ring and `VIRTIO_F_EVENT_IDX`; `spurious_must_not_irq` is attributed only to
     the oracle no-progress contract clause 63 (see below).
- **Exercised clauses** also include every violated clause, so a notification clause
  chosen by rule 5 counts as exercised even though no slot carries it.
- **Driver violations.** Outcome `1` with reason `fault_latched_needs_reset` (where slot
  0 holds the fault clause) counts slot 0 as a peer violation and never as a subject
  violation; with subject actor `driver` it is a violation of slot 0 instead (the driver
  broke that rule). Outcome `1` with reason `driver_violation_tolerated` puts a coverage
  base clause in slot 0 and is not attributed as a clause violation.
- **Zero-length descriptor policy.** Fault `20` (`policyZeroLenDescriptor`) is an oracle
  policy rejection (`allow_zero_len_desc` false), not an OASIS rule: the verdict's slot-0
  stand-in clause (writable-after-readable, `split` 5 / `packed` 44, parsed from
  `Session.lean`) is dropped, no clause is violated, and the finding goes to
  `unattributed_findings`. `explain()` cites a `policy` citation (`unmapped`).
- **Protocol errors and unattributable errors.** Outcome `4` is listed under
  `unattributed_findings` (class `error`) without marking clauses exercised, in both queue
  and non-queue branches, as is any outcome `2` / `3` or `severity: "error"` queue verdict
  with no derivable violated clause.
- **Queue findings without clauses** (e.g. lv_audit's queue-service gate,
  `queue_service_before_driver_ok`, which carries `clauses: []` and a `requirement`) are
  handled like transport and device findings below.

#### Notification verdicts

The oracle records `missed_must_irq` and `spurious_must_not_irq` with the generic
consumer-contract clause 63 (`consumer.contract.used_len_or_irq_violation`) in slot 3.
Clause 63 has catalog section §2.7.8.2, the `used.len` section, and maps to no
requirement. For `missed_must_irq`, slot 3 held the ring's notification clause, which
clause 63 overwrites. `lv_explain.notification_clause()` restores the notification
requirement from the finding:

| Ring | `VIRTIO_F_EVENT_IDX` (bit 29) | Violated clause | Requirement | OASIS |
|---|---|---|---|---|
| `packed` | any | 35 | `packed.notify.event_suppression_protocol` | §2.8.10 |
| `split` | negotiated | 20 | `split.notify.dev_used_event_idx` | §2.7.7.2 |
| `split` | not negotiated | 19 | `split.notify.dev_used_no_event_idx` | §2.7.7.2 |
| `split` | unknown | 51 | none (`section`, §2.7.7.2 candidates) | §2.7.7.2 |

For `spurious_must_not_irq`, the oracle checks `completedSinceCheck == 0` (zero new
descriptor completions since the previous check), not active OASIS suppression.
`notification_clause()` returns `None`, `violation_clauses()` keeps only clause 63,
`explain()` emits a `contract` citation (`queue.contract.spurious_irq_without_completion`,
`mapping: "unmapped"`, no OASIS sentence) ahead of clause 63, and the scorecard marks
clause 63 `violated` (failing the scorecard) without marking any notification
requirement (`*.should_not`, `MUST`, or `packed.notify.*`), `used.len` requirement, or
OASIS sentence `violated`.

- **Ring.** The finding's `ring` field. Without it, the ring is `packed` if a slot holds a
  packed-only clause (30..49, 55..61), else `split`.
- **`VIRTIO_F_EVENT_IDX`.** The `event_idx` boolean, which `lv_audit` writes on every
  queue verdict from the features the queue session was opened with. Without it, bit 29
  of a `features` or `driver_features` mask is used. Otherwise an EVENT_IDX-only slot
  (17, 20, 26, 28, 50) or a non-EVENT_IDX slot (16, 19, 25, 27) decides. If none applies,
  the auditor cannot know, so clause 51 is cited at section level and no requirement is
  guessed.
- **Result (`missed_must_irq`).** The notification clause comes first in `violation_clauses()`, followed by
  clause 63. `explain()` makes it the `primary` citation, with `exact` mapping, the
  verbatim §2.8.10 or §2.7.7.2 sentences and the `#req-…` viewer anchor. Clause 63 stays
  in `related` with role `violated`. The scorecard marks the notification clause and,
  through its `exact` mapping, the notification requirement `violated`. Clause 63 is also
  `violated` in `queue_clauses`. The §2.7.8.2 `used.len` requirements are never marked.
  `lv_audit` applies the same rule to the finding's `rule_id`, `requirement`,
  `primary_clause` and `section`.
- **Suppression notes (`--note-should-not`).** `severity: "note"` findings with reason
  `notification_under_suppression` are skipped by the scorecard (not `unattributed_findings`):
  they record a suppressed send, so they never mark `*.should_not` `conformant-exercised` or
  double-count `packed.notify.event_suppression_protocol`.

### Actor rule

A violation marks a requirement `violated` only when the requirement binds the
violating actor, or is an `invariant`. The violating actor is the finding's `actor`,
falling back to the document's `subject_actor`. For example, take a device verdict
whose fault clause names a driver rule, such as a malformed chain the device then
mishandled. It is counted in `evidence.actor_mismatch` on both the driver clause and the
driver requirement (never misblamed as a peer violation or a driver violation), while the
dedicated device-side sub-clause, such as the needs-reset latch, keeps the violation. A
transport or device finding whose mapped requirements all bind the other actor (or a
queue verdict whose mapped violated clauses all mismatch its actor) goes to
`unattributed_findings` with an `actor mismatch` note. `explain()` adds an `actor_note`
to such citations.

### Subject-actor rule

The scorecard judges one subject actor: `--subject device|driver` (library:
`build_scorecard(..., subject=...)`), else the inputs' `subject_actor` (`lv_audit` writes
`device`), else `mixed` when inputs disagree.

- A requirement binds the subject when its ledger `actor` is the subject, `invariant`
  (binds both), or unset. A queue clause binds the actor of its `exact` / `prefix`
  requirement; an unmapped clause of a device-side family (`*.fault.needs_reset_latched`,
  `consumer.contract.*`, `*.notify.dev_*`) binds the device; other unmapped clauses bind
  both. A `mixed` subject is never filtered.
- A requirement or clause that does not bind the subject is always
  `not-observable-for-actor`, whether or not the peer actor was seen breaking it. A
  device scorecard therefore never shows a driver rule as `violated`, and
  `summary.requirements.violated` and `summary.required_sentences.violated` count only
  rules that bind the subject.
- Violations of such rules are moved, never dropped: the row's
  `evidence.peer_actor_violations` counts them (its `violations` becomes 0), its `reason`
  says how many were recorded, and the top-level `peer_actor_violations[]` lists each
  row (`kind` `requirement` or `queue_clause`, `id`, `actor`, `section`, `violations`,
  `first_violations`). `summary.peer_actor_violations` counts the rows, and both
  `scorecard.md` and `scorecard.html` have a "Peer-actor violations" section.
- For a `driver` subject, driver-actor `warning` findings (transport rejections,
  `FEATURES_OK` rejected) are violations of their requirements, and latched driver faults
  (outcome 1 with `reason: "fault_latched_needs_reset"`) violate their slot-0 clause.

### Clauses to requirements

Clause evidence reaches a requirement only through an `exact` or `prefix` mapping (§5).
A `section`-mapped clause, such as the consumer-contract clauses 62 and 63, keeps its own
status in `queue_clauses` and lists `candidates`. It never silently marks a requirement.

### Transport and device findings

- **Mapping.** A finding maps to its explicit `requirement` when one is set. Otherwise
  its `tag` maps through the catalog: `E:<TAG>`, `D_DFAULT:<TAG>:…` or
  `EF_FAULT:<TAG>:…` resolve to the requirements whose ledger record names the error
  constructor or wire tag.
- **Violations.** `severity: "error"`, or outcome 2 or 3, marks a violation. A non-error
  rejection tag counts as a peer violation.
- **Exercised requirements.** `exercised.requirements` is reported by `lv_audit`.

## 4. Viewer anchors

The anchors mirror the deterministic helpers in `tools/viewer/build_site.py`. They are URL
fragments; prefix them with `--viewer-base URL` or `LV_VIEWER_BASE` (validated to allow
only `https://`, `http://`, or relative paths without a `:` scheme before the first `/`,
`?`, or `#`, rejecting whitespace, control characters, and `)`) to get absolute links.
Without a viewer base, `scorecard.md`, `scorecard.html` and `lv_explain.py catalog
--format md` render ids as plain inline code: a bare `#req-...` fragment would be a dead
link on a code host. `scorecard.json` always carries the fragments.

| Item | Fragment | Example |
|---|---|---|
| Requirement | `#req-<id, [^A-Za-z0-9_-] → ->` | `#req-split-used-len_and_write_bounds` |
| Sentence | `#sent-<sha8 after '#'>` | `#sent-24faf1d1` |
| OASIS section | `#oasis-sec-<number slug>` | `#oasis-sec-2-7-8-2` |
| Ambiguity | `#amb-<id lowercased>` | `#amb-amb-con-02` |
| Walkthrough | `#flow-<id, [^A-Za-z0-9_-] → ->` | `#flow-split-flow-in_order_batching` |

If two OASIS sections share a number, the viewer adds a suffix to the second anchor. The
section fragment above is always the primary form.

## 5. `lv-explain-catalog-v1` and `lv-explain-v1`

To dump the catalog, run `lv_explain.py catalog --format json`. It has these keys:

- `queue_clauses[]`: `id`, `name`, `ring`, `section` (display section: the requirement's
  first OASIS section, else `oracle_section`), `oracle_section`, `requirement`, `mapping`,
  `candidates`, `viewer_anchor`. `clause_source` says whether they came from
  `Clauses.lean` or, with `--oracle`, the live `CLAUSE_CATALOG`.
- `faults[]`: `code`, `constructor`, `token`, `split_clause`, `packed_clause`,
  `sub_errors[]`.
- `session_reasons[]`: `reason`, `err`, `slot_literals`.
- `error_tags[]`: `layer`, `tag`, `families`, `constructors`, `requirements`, `mapping`.
- `requirements[]`: `id`, `layer`, `ledger`, `title`, `actor`, `modality`, `rfc2119`,
  `disposition`, `feature_gate`, `ambiguity_ids`, `sections`, `sentences[]`,
  `viewer_anchor`, `queue_clause_ids`.
- `ambiguities[]`, `outcomes[]`, `counts`.

Every `sentences[]` entry has these keys:

- `id`
- `section`
- `section_kind`
- `unit_kind`: `prose`, `code` (C listing) or `table`; quotes prefer RFC 2119 prose, then
  other prose, and use listings / tables only when a citation has nothing else
- `text`: the verbatim text from `traceability/oasis_tex.py`
- `context`: the list lead-in
- `rfc2119`
- `required`
- `anchor`
- `available`

The `mapping` basis is always one of:

| `mapping` | Meaning |
|---|---|
| `exact` | The oracle clause name is a ledger requirement id. |
| `prefix` | The longest dotted prefix of the clause name is a ledger requirement id (e.g. `…dev_used_event_idx.wrap_2pow16`). |
| `section` | No requirement is named. The citation is the oracle-declared OASIS section's required sentences, or all of the section's sentences if none is required. Ledger requirements and walkthroughs with sentences in that section are listed as `candidates` / `flows` and are never chosen automatically. |
| `ledger-mention` | A transport or device error constructor or wire tag appears verbatim in a ledger requirement record. |
| `unmapped` | Nothing could be derived. No requirement or sentence is reported. |

`explain(finding)` returns an `lv-explain-v1` object with these keys:

- `layer`
- `line`
- `outcome`
- `outcome_name`
- `violated_clauses`
- `fault`: the decoded fault constructor, sub-error and oracle clause
- `primary`
- `related[]`
- `ambiguities[]`
- `sentence_focus`: the lowercase phrases naming the violated sentence(s)
- `focused_sentence_ids`: the primary citation's sentences matching them
- `message`

`explain()` raises `lv_explain.ExplainError` (a `ValueError`) on a malformed record.
`explain_clause()` / `lv_explain.py clause` also accept the rule ids lv_audit synthesizes
when no requirement applies: `pci.common.read_value.<reg>` / `mmio.regs.read_value.<reg>`,
`clause.<n>`, `transport.<tag>`, `queue.init.<reason>`, `queue.policy.zero_len_descriptor`
and `recorder.incomplete_trace`.

`primary` and each `related[]` entry are citations with these keys:

- `kind`: `clause`, `requirement`, `tag`, `policy` (an oracle policy rejection with no
  OASIS rule, e.g. `queue.policy.zero_len_descriptor`; carries `policy` and `note`),
  `rule` (an lv_audit rule id without a requirement; carries `note`) or `recorder`
- `id`
- `name`
- `requirement`
- `mapping`
- `oracle_section`
- `oasis_section`
- `oasis_sections`
- `rfc2119`
- `sentences[]`
- `viewer_anchor`
- `ambiguities[]`
- `candidates[]`
- `role`: `violated` or `context`; queue citations only

## 6. `scorecard.md` and `scorecard.html`

Both start with what a reviewer needs in ten seconds:

1. `## Verdict: ✅ PASS` or `## Verdict: ❌ FAIL` with the counts of `summary.verdict`;
2. the inputs, then the **Violations** table (`source:line` with `×N (lines …)` for folded
   repeats, rule, OASIS §, lv_audit's message, and the focused verbatim OASIS quote);
3. evidence gaps, if any;
4. Unicode coverage bars per scope (`exercised / observable`, where exercised is
   violated + interpretation-dependent + conformant and the denominator excludes
   not-observable-for-actor).

The rest is reference material: sections and requirements with exercised rows (the
not-observable and unexercised rows are folded into `<details>`), violated and exercised
sub-clauses 50..63 (the full 64-clause table is folded, and each mapped clause shows its
requirement's status, explaining why a ✅ clause can sit under a ⚠️ requirement), the
violated sentences, peer-actor findings (one row per finding, listing every rule it
touched) and unattributed findings (folded, with class and message). Badges are ❌ ⚠️ ✅ ➖ ⬜.

`scorecard.html` is a single file with inline CSS (light and dark) and a few lines of
inline JavaScript for the status/layer filter buttons; it loads nothing from the network,
and mirrors every section of `scorecard.md` (including peer-actor violations and
`--no-text` prose omission). `--html-out PATH` writes it anywhere; `--out-dir` writes it
next to the other two files.

## 7. Stability

These are v0.1.x formats. Fields may be added. Within v0.1.x, existing fields are not
renamed or removed, and status strings do not change.
