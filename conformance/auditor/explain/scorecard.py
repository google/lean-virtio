#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Spec Compliance Scorecard: per-requirement / per-sentence OASIS status from lv-audit results.

Reads one or more `lv_audit.py audit --format json` documents (`lv-audit-v1`) and emits
`scorecard.json` (`lv-scorecard-v1`, see SCORECARD_FORMAT.md), `scorecard.md` and a
self-contained `scorecard.html`.

Statuses (precedence top to bottom in `status_order`, used when aggregating multiple
requirements onto an OASIS sentence):
  violated                  an oracle verdict attributes a violation to the item, and the item
                            binds the subject actor (or is an invariant)
  interpretation-dependent  exercised without violation, but the verdict depends on an
                            explicit ambiguity (AMB) resolution or an `interpretation` disposition
  conformant-exercised      exercised by at least one verdict, never violated
  not-observable-for-actor  the requirement binds the peer actor (e.g. a driver rule in a
                            device trace), so the subject cannot be judged against it; peer
                            violations are kept under `peer_actor_violations`
  unexercised               no evidence in any input

The overall verdict (`summary.verdict`) is FAIL when any subject requirement or queue clause
is violated, any input audit reported violations, or any finding without a derivable
requirement is an error (not an oracle policy finding or an evidence gap).

Usage:
  scorecard.py AUDIT.json|TRACE.jsonl [...] [--out-dir DIR] [--stdout json|md|html]
               [--html-out PATH] [--oracle PATH] [--subject device|driver]
               [--viewer-base URL] [--fail-on-violation]

Exit codes: 0 success (and PASS with --fail-on-violation), 1 FAIL with
--fail-on-violation, 2 unusable input (unreadable, malformed, or an aborted audit).
"""

from __future__ import annotations

import argparse
import collections
import html
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Iterable

if sys.version_info < (3, 11):  # lv_explain needs `tomllib`
    sys.stderr.write("scorecard.py: Python 3.11+ is required\n")
    sys.exit(2)

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lv_explain  # noqa: E402

SCHEMA = "lv-scorecard-v1"
AUDIT_FORMAT = "lv-audit-v1"

VIOLATED = "violated"
INTERP = "interpretation-dependent"
CONFORMANT = "conformant-exercised"
NOT_OBSERVABLE = "not-observable-for-actor"
UNEXERCISED = "unexercised"
STATUS_ORDER = (VIOLATED, INTERP, CONFORMANT, NOT_OBSERVABLE, UNEXERCISED)
EXERCISED = (VIOLATED, INTERP, CONFORMANT)
_RANK = {s: i for i, s in enumerate(STATUS_ORDER)}

LAYERS = ("queue", "transport", "device")

# Classes of `unattributed_findings` entries. Only `error` fails the verdict.
UNATTR_ERROR = "error"
UNATTR_POLICY = "policy"
UNATTR_GAP = "evidence-gap"

RECORDER_RULE = lv_explain.RECORDER_INCOMPLETE_RULE


class ScorecardError(Exception):
    pass


def _worst(statuses: Iterable[str]) -> str:
    ss = list(statuses)
    return min(ss, key=lambda s: _RANK[s]) if ss else UNEXERCISED


def load_audit(path: Path) -> dict[str, Any]:
    try:
        raw = path.read_bytes().decode("utf-8")
        doc = json.loads(raw)
    except OSError as exc:
        raise ScorecardError(f"{path}: cannot read lv-audit JSON: {exc.strerror or exc}") from exc
    except UnicodeDecodeError as exc:
        raise ScorecardError(f"{path}: not valid UTF-8 ({exc.reason} at byte {exc.start})") from exc
    except RecursionError as exc:
        raise ScorecardError(f"{path}: JSON nested too deeply") from exc
    except ValueError as exc:
        raise ScorecardError(f"{path}: cannot read lv-audit JSON: {exc}") from exc
    return _check_audit(str(path), doc)


def _check_list(name: str, where: str, v: Any, item_types: tuple[type, ...]) -> None:
    if v is None:
        return
    if not isinstance(v, list):
        raise ScorecardError(f"{name}: `{where}` must be a list, not {type(v).__name__}")
    for x in v:
        if not isinstance(x, item_types) or isinstance(x, bool):
            raise ScorecardError(f"{name}: `{where}` entries must be {'/'.join(t.__name__ for t in item_types)}")


def _check_audit(name: str, doc: Any) -> dict[str, Any]:
    """Validate an lv-audit-v1 document; reject aborted audits (`verdict: "error"`)."""
    if not isinstance(doc, dict) or doc.get("format") != AUDIT_FORMAT:
        raise ScorecardError(f"{name}: not an {AUDIT_FORMAT} document (format={doc.get('format') if isinstance(doc, dict) else None!r})")
    if doc.get("verdict") == "error":
        msg = doc.get("error") if isinstance(doc.get("error"), str) else "no reason given"
        raise ScorecardError(f"{name}: lv_audit aborted this audit (verdict \"error\"): {msg}")
    if doc.get("verdict") not in ("conformant", "violations"):
        raise ScorecardError(f"{name}: missing or unknown audit verdict {doc.get('verdict')!r}")
    verdicts = doc.get("verdicts", [])
    if not isinstance(verdicts, list):
        raise ScorecardError(f"{name}: `verdicts` must be a list")
    for i, v in enumerate(verdicts):
        try:
            lv_explain.validate_finding(v)
        except lv_explain.ExplainError as exc:
            raise ScorecardError(f"{name}: verdicts[{i}]: {exc}") from exc
    ex = doc.get("exercised")
    if ex is not None and not isinstance(ex, dict):
        raise ScorecardError(f"{name}: `exercised` must be an object, not {type(ex).__name__}")
    _check_list(name, "exercised.clauses", (ex or {}).get("clauses"), (int, str))
    _check_list(name, "exercised.requirements", (ex or {}).get("requirements"), (str,))
    _check_list(name, "layers", doc.get("layers"), (str,))
    _check_list(name, "incomplete_notes", doc.get("incomplete_notes"), (str,))
    subj_actor = doc.get("subject_actor")
    if subj_actor is not None and subj_actor not in ("device", "driver"):
        raise ScorecardError(
            f"{name}: `subject_actor` must be 'device', 'driver', or null, not {subj_actor!r}")
    if doc.get("trace") is not None and not isinstance(doc.get("trace"), str):
        raise ScorecardError(f"{name}: `trace` must be a string")
    if doc.get("summary") is not None and not isinstance(doc.get("summary"), dict):
        raise ScorecardError(f"{name}: `summary` must be an object")
    return doc


LV_AUDIT = lv_explain.REPO_ROOT / "conformance" / "auditor" / "audit" / "lv_audit.py"


def audit_trace(trace: Path, oracle: str | None, repo_root: Path | None = None) -> dict[str, Any]:
    """Run `lv_audit.py audit --format json` on an lv-trace-v1 file (needs the oracle)."""
    lv_audit = (Path(repo_root) / "conformance" / "auditor" / "audit" / "lv_audit.py"
                if repo_root is not None else LV_AUDIT)
    if not lv_audit.is_file():
        raise ScorecardError(f"{trace}: lv_audit.py not found at {lv_audit}")
    cmd = [sys.executable, "-B", str(lv_audit), "audit", str(trace), "--format", "json"]
    if oracle:
        cmd += ["--oracle", oracle]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8",
                              errors="replace", check=False)
    except OSError as exc:
        raise ScorecardError(f"{trace}: cannot run lv_audit: {exc}") from exc
    if proc.returncode not in (0, 1):
        raise ScorecardError(f"{trace}: lv_audit exited {proc.returncode}: {proc.stderr.strip()[:500]}")
    try:
        return _check_audit(str(trace), json.loads(proc.stdout))
    except (ValueError, RecursionError) as exc:
        raise ScorecardError(f"{trace}: lv_audit produced invalid JSON: {exc}") from exc


def _public(where: dict[str, Any]) -> dict[str, Any]:
    """A `where` record without its private (`_`-prefixed) bookkeeping keys."""
    return {k: v for k, v in where.items() if not k.startswith("_")}


class _Evidence:
    def __init__(self) -> None:
        self.exercised = 0
        self.violations: list[dict[str, Any]] = []
        self.peer_violations = 0
        self.actor_mismatch: list[dict[str, Any]] = []
        # Violations of a rule that does not bind the subject actor (moved out of
        # `violations` by the subject-actor rule, see SCORECARD_FORMAT.md section 3).
        self.peer_actor: list[dict[str, Any]] = []

    def status(self) -> str | None:
        if self.violations:
            return VIOLATED
        if self.exercised:
            return CONFORMANT
        return None

    def to_json(self) -> dict[str, Any]:
        return {"exercised": self.exercised, "violations": len(self.violations),
                "peer_violations": self.peer_violations,
                "actor_mismatch": len(self.actor_mismatch),
                "peer_actor_violations": len(self.peer_actor),
                "first_violations": [_public(w) for w in self.violations[:5]]}


def binds_subject(req_actor: str, subject: str) -> bool:
    """Whether a requirement with ledger `actor` binds the scorecard's subject actor.

    `invariant` (and an unset actor) binds both; a `mixed` subject is never filtered.
    """
    return (req_actor in ("invariant", "both", "") or subject not in ("device", "driver")
            or req_actor == subject)


def _peer_row(kind: str, rid: Any, actor: str, section: str, ev: _Evidence) -> dict[str, Any]:
    return {"kind": kind, "id": rid, "actor": actor, "section": section,
            "violations": len(ev.peer_actor), "first_violations": [_public(w) for w in ev.peer_actor[:5]]}


_PERMISSIVE = frozenset({"MAY", "OPTIONAL"})


def clause_actor(c: dict[str, Any], cat: lv_explain.Catalog) -> str:
    """Actor bound by a queue clause: its mapped requirement's actor; for unmapped clauses
    the device-side families named by the oracle catalog (`*.fault.needs_reset_latched`:
    the device latches DEVICE_NEEDS_RESET; `consumer.contract.*`; `*.notify.dev_*`: the
    device's used-buffer notification); otherwise unknown (`""`, binds both)."""
    if c["requirement"]:
        return str(cat.requirements[c["requirement"]]["actor"])
    name = c["name"]
    if (name.startswith("consumer.contract.") or ".fault.needs_reset_latched" in name
            or ".notify.dev_" in name):
        return "device"
    return ""


def confinement_clauses(cat: lv_explain.Catalog) -> set[int]:
    """Clauses that only write-confinement evidence (`dirty`) can exercise."""
    return {c["id"] for c in cat.queue_clauses
            if c["name"] in lv_explain.CONFINEMENT_CLAUSE_NAMES}


def violable(s: dict[str, Any]) -> bool:
    """Whether an OASIS sentence states something that can be violated.

    Only required (normative or binding) prose sentences with an RFC 2119 keyword other
    than MAY / OPTIONAL can. Descriptive units, sentences without any RFC 2119 keyword,
    C listings and tables (`unit_kind` code / table) and MAY/OPTIONAL-only sentences
    cannot. Without the sentence inventory nothing is known, so a sentence keeps the
    status of its requirements.
    """
    if s.get("available") is False:
        return True
    if not s.get("required") or lv_explain.is_listing(s):
        return False
    kws = set(s.get("rfc2119") or [])
    return bool(kws) and not kws <= _PERMISSIVE


def actor_compatible(finding_actor: str | None, req_actor: str) -> bool:
    """A violation by `finding_actor` may only mark a requirement that binds that actor
    (or an `invariant`); otherwise it is recorded as an actor mismatch, never `violated`."""
    return req_actor in ("invariant", "") or not finding_actor or finding_actor == req_actor


def _attribute(ev: _Evidence, where: dict[str, Any], req: dict[str, Any]) -> bool:
    if actor_compatible(where.get("actor"), req["actor"]):
        ev.violations.append(where)
        return True
    ev.actor_mismatch.append(where)
    return False


def _is_evidence_gap(v: dict[str, Any]) -> bool:
    if v.get("severity") == "error" or lv_explain._as_int(v.get("outcome")) in (2, 3, 4):
        return False
    return (v.get("rule_id") == RECORDER_RULE or v.get("actor") == "recorder"
            or bool(v.get("incomplete_evidence")))


def violated_sentence_ids(req: dict[str, Any], violations: list[dict[str, Any]]) -> set[str]:
    """Sentences of a violated requirement that the violations actually break.

    Only violable sentences qualify. When every violation names its sentence(s)
    (`sentence_focus`, or the default focus of its oracle reason) only matching sentences
    are marked; a violation without focus, or a focus matching nothing, marks every
    violable sentence (the violation is never lost)."""
    cands = [s for s in req["sentences"] if violable(s)]
    focus: list[str] = []
    for w in violations:
        f = w.get("_focus") or []
        if not f:
            return {s["id"] for s in cands}
        focus.extend(f)
    hits = lv_explain.focus_sentences(cands, focus)
    return {s["id"] for s in (hits or cands)}


def build_scorecard(docs: list[tuple[str, dict[str, Any]]],
                    catalog: lv_explain.Catalog | None = None,
                    subject: str | None = None) -> dict[str, Any]:
    """Build an `lv-scorecard-v1` document.

    `subject` (`device` / `driver`) overrides the inputs' `subject_actor`: only
    requirements that bind it can be `violated`; findings against rules of the peer actor
    are kept under `peer_actor_violations`.
    """
    cat = catalog or lv_explain.load_catalog()
    for name, doc in docs:
        _check_audit(name, doc)
    clause_ev: dict[int, _Evidence] = collections.defaultdict(_Evidence)
    req_ev: dict[str, _Evidence] = collections.defaultdict(_Evidence)
    unmapped_findings: list[dict[str, Any]] = []
    evidence_gaps: list[dict[str, Any]] = []
    inputs = []
    layers_seen: set[str] = set()
    doc_actors = {str(doc.get("subject_actor") or "device") for _n, doc in docs}
    subj = subject or (sorted(doc_actors)[0] if len(doc_actors) == 1 else "mixed")
    conf_clauses = confinement_clauses(cat)
    conf_reqs = {cat.clause(c)["requirement"] for c in conf_clauses if cat.clause(c)["requirement"]}
    all_verdicts: list[tuple[str, dict[str, Any]]] = []  # index = `_vid`

    for name, doc in docs:
        actor = str(doc.get("subject_actor") or "device")
        verdicts = doc.get("verdicts") or []
        summ = doc.get("summary") or {}
        errors = lv_explain._as_int((summ.get("findings") or {}).get("error")
                                    if isinstance(summ.get("findings"), dict) else None) or 0
        conf_unobserved = bool(doc.get("confinement_unobserved"))
        doc_clauses_seen: set[int] = set()
        doc_reqs_seen: set[str] = set()
        inputs.append({"name": name, "trace": doc.get("trace"), "subject_actor": actor,
                       "verdict": doc.get("verdict"), "steps": doc.get("steps"),
                       "verdicts": len(verdicts), "errors": errors,
                       "confinement_unobserved": conf_unobserved,
                       "incomplete_evidence": bool(doc.get("incomplete_evidence"))})
        if conf_unobserved:
            evidence_gaps.append({"input": name, "line": None, "kind": "confinement_unobserved",
                                  "message": "queue records carry no `dirty` field, so write "
                                             "confinement was not observed; write-confinement "
                                             "clauses (`*.desc.no_write_readable`, "
                                             "`split.desc.no_write_desc_table`, and clause 62) "
                                             "are not counted as exercised"})
        for note in doc.get("incomplete_notes") or []:
            evidence_gaps.append({"input": name, "line": None, "kind": "incomplete_evidence",
                                  "message": note})
        layers_field = doc.get("layers")
        for layer in layers_field if isinstance(layers_field, list) else []:
            layers_seen.add(str(layer))
        if (doc.get("exercised") or {}).get("clauses"):
            layers_seen.add("queue")
        for rid in (doc.get("exercised") or {}).get("requirements") or []:
            if rid in cat.requirements:
                layers_seen.add(cat.requirements[rid]["layer"])
        for v in verdicts:
            layer = str(v.get("layer") or "")
            if layer:
                layers_seen.add(layer)
            severity = str(v.get("severity") or "")
            if _is_evidence_gap(v):
                if severity:
                    evidence_gaps.append({"input": name, "line": v.get("line"),
                                          "kind": str(v.get("rule_id") or "incomplete_evidence"),
                                          "message": str(v.get("message") or "")})
                continue
            vid = len(all_verdicts)
            all_verdicts.append((name, v))
            where = {"input": name, "line": v.get("line"), "reason": v.get("reason"),
                     "tag": v.get("tag"), "actor": str(v.get("actor") or actor),
                     "_vid": vid, "_focus": lv_explain.finding_focus(v)}
            extra = {"severity": v.get("severity"), "rule_id": v.get("rule_id"),
                     "requirement": v.get("requirement"), "message": v.get("message")}
            outcome = lv_explain._as_int(v.get("outcome"))
            if layer == "queue" and lv_explain.clause_list(v):
                if outcome == 4:
                    unmapped_findings.append(dict(where, layer=layer, note="protocol_error",
                                                  **extra, **{"class": UNATTR_ERROR}))
                    continue
                raw = [lv_explain._as_int(c) for c in lv_explain.clause_list(v)]
                policy = lv_explain.is_zero_len_policy(v)
                if (policy and raw
                        and raw[0] == cat.zero_len_standin.get(lv_explain.finding_ring(v))):
                    raw = raw[1:]  # the oracle's stand-in clause is not exercised evidence
                violated = set(lv_explain.violation_clauses(v, cat))
                if not violated and (severity == "error" or outcome in (2, 3)):
                    if not (policy and severity != "error"):
                        unmapped_findings.append(dict(
                            where, layer=layer, note="no violated clause derivable",
                            **extra, **{"class": UNATTR_ERROR}))
                        continue
                known_violated = {c for c in violated if cat.clause(c) is not None}
                unknown_violated = sorted(violated - known_violated)
                if unknown_violated:
                    unmapped_findings.append(dict(
                        where, layer=layer,
                        note=f"unknown queue clause id(s): {', '.join(map(str, unknown_violated))}",
                        **extra, **{"class": UNATTR_ERROR}))
                # Violated clauses may name a clause outside the four slots: the IRQ
                # verdicts' notification requirement (see `notification_clause`).
                cids = sorted({c for c in raw if c is not None and c != lv_explain.CLAUSE_EMPTY
                               and cat.clause(c) is not None} | known_violated)
                attributed = False
                mismatched_actors: set[str] = set()
                for cid in cids:
                    if conf_unobserved and cid in conf_clauses and cid not in known_violated:
                        continue  # no `dirty` evidence: confinement was not observed
                    ev = clause_ev[cid]
                    ev.exercised += 1
                    doc_clauses_seen.add(cid)
                    if cid in known_violated:
                        c_obj = cat.clause(cid)
                        assert c_obj is not None
                        if c_obj["requirement"]:
                            req_actor = cat.requirements[c_obj["requirement"]]["actor"]
                            if actor_compatible(where.get("actor"), req_actor):
                                ev.violations.append(where)
                                attributed = True
                            else:
                                ev.actor_mismatch.append(where)
                                mismatched_actors.add(req_actor)
                        else:
                            ev.violations.append(where)
                            attributed = True
                if known_violated and not attributed and not unknown_violated:
                    binds = sorted(mismatched_actors)
                    unmapped_findings.append(dict(
                        where, layer=layer, **extra,
                        note=f"actor mismatch: {where['actor']} finding, clause(s) bind the {'/'.join(binds)}",
                        **{"class": UNATTR_ERROR}))
                if (outcome == 1 and v.get("reason") == "fault_latched_needs_reset"
                        and raw and raw[0] not in (None, lv_explain.CLAUSE_EMPTY)
                        and not policy):
                    c0 = raw[0]
                    if cat.clause(c0) is not None:
                        if subj == "driver":
                            # Latched driver fault: slot 0 is the driver's broken fault clause.
                            clause_ev[c0].violations.append(
                                dict(where, actor=str(v.get("actor") or "driver")))
                        else:
                            clause_ev[c0].peer_violations += 1
                    elif subj == "driver":
                        unmapped_findings.append(dict(
                            where, layer=layer, note=f"unknown queue clause id(s): {c0}",
                            **extra, **{"class": UNATTR_ERROR}))
                if outcome in (2, 3) and not violated and policy and severity != "error":
                    unmapped_findings.append(dict(
                        where, layer=layer, **extra,
                        note=("oracle policy finding (zero-length descriptor, header policy "
                              "allow_zero_len_desc=false); no OASIS requirement"),
                        **{"class": UNATTR_POLICY}))
            else:
                if severity == "note" and v.get("reason") == "notification_under_suppression":
                    # `--note-should-not` reports a suppressed send, not compliance with it;
                    # never mark `*.should_not` conformant or double-count Packed.
                    continue
                if outcome == 4:
                    unmapped_findings.append(dict(where, layer=layer, note="protocol_error",
                                                  **extra, **{"class": UNATTR_ERROR}))
                    continue
                rids: list[str] = []
                if v.get("requirement") in cat.requirements:
                    rids.append(v["requirement"])
                if v.get("tag"):
                    tag = cat.error_tag(layer, lv_explain._tag_token(str(v["tag"])),
                                        transport=str(v.get("transport") or ""))
                    if tag is not None:
                        rids.extend(r for r in tag["requirements"] if r not in rids)
                is_violation = (severity == "error" or outcome in (2, 3)
                                or (severity == "warning" and subj in ("device", "driver")
                                    and where["actor"] == subj))
                is_rejection = str(v.get("tag") or "").startswith(("E:", "D_DFAULT:", "EF_FAULT:"))
                attributed = False
                for rid in rids:
                    if conf_unobserved and rid in conf_reqs and not is_violation:
                        continue
                    ev = req_ev[rid]
                    ev.exercised += 1
                    doc_reqs_seen.add(rid)
                    if is_violation:
                        attributed |= _attribute(ev, where, cat.requirements[rid])
                    elif is_rejection:
                        ev.peer_violations += 1
                if is_violation and not rids:
                    unmapped_findings.append(dict(where, layer=layer, note="no derivable requirement",
                                                  **extra, **{"class": UNATTR_ERROR}))
                elif is_violation and not attributed:
                    binds = sorted({cat.requirements[r]["actor"] for r in rids})
                    unmapped_findings.append(dict(
                        where, layer=layer, **extra,
                        note=f"actor mismatch: {where['actor']} finding, requirement(s) bind the {'/'.join(binds)}",
                        **{"class": UNATTR_ERROR}))
        ex = doc.get("exercised") or {}
        for cid in ex.get("clauses") or []:
            c = lv_explain._as_int(cid)
            if c is None or cat.clause(c) is None or (conf_unobserved and c in conf_clauses):
                continue
            if c not in doc_clauses_seen:
                clause_ev[c].exercised += 1
                doc_clauses_seen.add(c)
        for rid in ex.get("requirements") or []:
            if conf_unobserved and rid in conf_reqs:
                continue
            if rid in cat.requirements and rid not in doc_reqs_seen:
                req_ev[rid].exercised += 1
                doc_reqs_seen.add(rid)

    subject = subj
    peer_rows: list[dict[str, Any]] = []

    # -- clause evidence -> requirements --------------------------------------------------
    # Only exact / prefix mappings propagate to requirements (never section candidates).
    for c in cat.queue_clauses:
        ev = clause_ev.get(c["id"])
        if ev and c["requirement"]:
            rev = req_ev[c["requirement"]]
            rev.exercised += ev.exercised
            for where in ev.violations:
                _attribute(rev, where, cat.requirements[c["requirement"]])
            rev.actor_mismatch.extend(ev.actor_mismatch)
            rev.peer_violations += ev.peer_violations

    # -- requirement rows -----------------------------------------------------------------
    req_rows = []
    violated_sents: dict[str, set[str]] = {}
    for rid in sorted(cat.requirements):
        r = cat.requirements[rid]
        ev = req_ev.get(rid)
        st = ev.status() if ev else None
        reason = ""
        if not binds_subject(r["actor"], subject):
            # Subject-actor rule: the subject is not bound by this rule, so it is never
            # `violated`, even when the peer actor broke it. Peer-actor violations move to
            # `evidence.peer_actor_violations` and the top-level `peer_actor_violations`.
            reason = f"binds the {r['actor']}; subject is the {subject}"
            if ev and ev.violations:
                ev.peer_actor, ev.violations = ev.violations, []
                peer_rows.append(_peer_row("requirement", rid, r["actor"],
                                           r["sections"][0] if r["sections"] else "", ev))
                reason += f"; {len(ev.peer_actor)} {r['actor']} violation(s) recorded"
            st = NOT_OBSERVABLE
        elif st == CONFORMANT and (r["ambiguity_ids"] or r["disposition"] == "interpretation"):
            st = INTERP
            reason = "verdict depends on " + (", ".join(r["ambiguity_ids"]) or "an interpretation disposition")
        elif st is None:
            st = UNEXERCISED
            if r["disposition"] == "out-of-scope":
                reason = "out-of-scope disposition (not checked by the oracle)"
            elif r["layer"] not in layers_seen:
                reason = f"no {r['layer']} records in the inputs"
            elif rid in conf_reqs and any(i["confinement_unobserved"] for i in inputs):
                reason = "write confinement not observed (no `dirty` evidence)"
        if st == VIOLATED and ev is not None:
            violated_sents[rid] = violated_sentence_ids(r, ev.violations)
        req_rows.append({
            "id": rid, "layer": r["layer"], "title": r["title"], "actor": r["actor"],
            "rfc2119": r["rfc2119"], "disposition": r["disposition"],
            "section": r["sections"][0] if r["sections"] else "", "sections": r["sections"],
            "ambiguity_ids": r["ambiguity_ids"], "queue_clause_ids": r["queue_clause_ids"],
            "viewer_anchor": r["viewer_anchor"], "status": st, "reason": reason,
            "evidence": (ev or _Evidence()).to_json(),
        })
    req_status = {row["id"]: row["status"] for row in req_rows}

    # -- clause rows ----------------------------------------------------------------------
    clause_rows = []
    for c in cat.queue_clauses:
        ev = clause_ev.get(c["id"])
        st = (ev.status() if ev else None) or UNEXERCISED
        reason = ""
        bound = clause_actor(c, cat)
        if not binds_subject(bound, subject):
            # Subject-actor rule: a clause naming a peer-actor rule is never `violated`.
            if ev and ev.violations:
                ev.peer_actor, ev.violations = ev.violations, []
                peer_rows.append(_peer_row("queue_clause", c["id"], bound, c["section"], ev))
            st, reason = NOT_OBSERVABLE, f"names a {bound} rule; subject is the {subject}"
        elif st == UNEXERCISED and c["id"] in conf_clauses and any(i["confinement_unobserved"] for i in inputs):
            reason = "write confinement not observed (no `dirty` evidence)"
        clause_rows.append({
            "id": c["id"], "name": c["name"], "section": c["section"],
            "oracle_section": c["oracle_section"],
            "requirement": c["requirement"], "mapping": c["mapping"], "candidates": c["candidates"],
            "requirement_status": req_status.get(c["requirement"]) if c["requirement"] else None,
            "status": st, "reason": reason, "evidence": (ev or _Evidence()).to_json(),
        })

    # -- sentence rows --------------------------------------------------------------------
    sent_reqs: dict[str, list[str]] = collections.defaultdict(list)
    sent_view: dict[str, dict[str, Any]] = {}
    for rid in sorted(cat.requirements):
        for s in cat.requirements[rid]["sentences"]:
            sent_reqs[s["id"]].append(rid)
            sent_view[s["id"]] = s

    def sentence_status(sid: str, rid: str) -> str:
        st = req_status[rid]
        if st == VIOLATED and sid not in violated_sents.get(rid, set()):
            # Another sentence of the requirement was broken: this one was only exercised.
            r = cat.requirements[rid]
            return INTERP if (r["ambiguity_ids"] or r["disposition"] == "interpretation") else CONFORMANT
        return st

    sent_rows = []
    for sid in sorted(sent_view, key=lambda k: (lv_explain._section_key(sent_view[k].get("section") or ""), k)):
        s = sent_view[sid]
        rids = sent_reqs[sid]
        layers = sorted({cat.requirements[r]["layer"] for r in rids})
        st = _worst(sentence_status(sid, r) for r in rids)
        sent_rows.append({
            "id": sid, "section": s.get("section") or "", "layer": layers[0] if len(layers) == 1 else "+".join(layers),
            "required": s.get("required"), "rfc2119": s.get("rfc2119", []), "text": s.get("text"),
            "requirements": rids, "viewer_anchor": s["anchor"],
            "status": st,
        })

    # -- violations (subject findings, folded) ----------------------------------------------
    subject_vids: set[int] = set()
    for evs in (req_ev, clause_ev):
        for ev in evs.values():
            subject_vids.update(w["_vid"] for w in ev.violations if "_vid" in w)
    subject_vids.update(f["_vid"] for f in unmapped_findings if f["class"] == UNATTR_ERROR)
    violations = _fold_violations([all_verdicts[i] for i in sorted(subject_vids)], cat)

    # -- summaries ------------------------------------------------------------------------
    def counts(rows: Iterable[dict[str, Any]]) -> dict[str, int]:
        c = collections.Counter(r["status"] for r in rows)
        return {s: c.get(s, 0) for s in STATUS_ORDER}

    by_layer = {layer: {"requirements": counts(r for r in req_rows if r["layer"] == layer),
                        "sentences": counts(s for s in sent_rows if layer in s["layer"].split("+"))}
                for layer in LAYERS}
    by_layer["queue"]["clauses"] = counts(clause_rows)
    by_section: dict[str, dict[str, int]] = {}
    for sec in sorted({r["section"] for r in req_rows}, key=lv_explain._section_key):
        by_section[sec] = counts(r for r in req_rows if r["section"] == sec)
    unattributed = [_public(f) for f in unmapped_findings]
    req_counts, clause_counts = counts(req_rows), counts(clause_rows)
    matching_inputs = [i for i in inputs
                       if subject not in ("device", "driver") or i["subject_actor"] == subject]
    verdict = {
        "violated_requirements": req_counts[VIOLATED],
        "violated_queue_clauses": clause_counts[VIOLATED],
        "unattributed_errors": sum(1 for f in unattributed if f["class"] == UNATTR_ERROR),
        "audit_errors": sum(i["errors"] for i in matching_inputs),
        "inputs_with_violations": sum(1 for i in matching_inputs if i["verdict"] == "violations"),
        "evidence_gaps": len(evidence_gaps),
    }
    failing = ("violated_requirements", "violated_queue_clauses", "unattributed_errors",
               "audit_errors", "inputs_with_violations")
    is_fail = any(verdict[k] for k in failing) or bool(violations)
    verdict = {"result": "fail" if is_fail else "pass", **verdict}

    return {
        "schema": SCHEMA,
        "oasis": cat.oasis,
        "subject_actor": subject,
        "inputs": inputs,
        "status_order": list(STATUS_ORDER),
        "summary": {
            "verdict": verdict,
            "requirements": req_counts,
            "sentences": counts(sent_rows),
            "required_sentences": counts(s for s in sent_rows if s["required"]),
            "queue_clauses": clause_counts,
            "by_layer": by_layer,
            "by_section": by_section,
            "peer_actor_violations": {
                "requirements": sum(1 for p in peer_rows if p["kind"] == "requirement"),
                "queue_clauses": sum(1 for p in peer_rows if p["kind"] == "queue_clause"),
            },
        },
        "violations": violations,
        "evidence_gaps": evidence_gaps,
        "requirements": req_rows,
        "sentences": sent_rows,
        "queue_clauses": clause_rows,
        "peer_actor_violations": peer_rows,
        "unattributed_findings": unattributed,
    }


def _fold_violations(items: list[tuple[str, dict[str, Any]]], cat: lv_explain.Catalog) -> list[dict[str, Any]]:
    """One row per distinct (input, rule, section, message), with every source line."""
    rows: dict[tuple[Any, ...], dict[str, Any]] = {}
    for name, v in items:
        ex = lv_explain.explain(v, cat)
        prim = ex.get("primary") or {}
        sents = prim.get("sentences") or []
        sec = prim.get("oasis_section") or (lv_explain.section_label(str(v["section"]))
                                            if v.get("section") else "")
        # Quote a sentence that can be violated; failing that, prose of the cited section
        # (never a MAY-only sentence of another section that reads like a permission).
        pool = ([s for s in sents if violable(s)]
                or [s for s in sents if s.get("section") == sec and not lv_explain.is_listing(s)]
                or sents)
        best = lv_explain.cited_sentences(pool, ex.get("sentence_focus") or [])
        best = [s for s in best if not lv_explain.is_listing(s)] or best
        rule = str(v.get("rule_id") or prim.get("requirement") or prim.get("id") or v.get("reason") or "?")
        msg = str(v.get("message") or ex.get("message") or "")
        key = (name, rule, sec, msg)
        row = rows.get(key)
        if row is None:
            row = rows[key] = {
                "input": name, "lines": [], "count": 0, "layer": v.get("layer"),
                "actor": v.get("actor"), "severity": v.get("severity"), "rule": rule,
                "requirement": prim.get("requirement"), "section": sec, "message": msg,
                "quote": best[0]["text"] if best and best[0].get("text") else "",
                "quote_rfc2119": list(best[0].get("rfc2119") or []) if best else [],
                "viewer_anchor": prim.get("viewer_anchor") or "",
                "ambiguity_ids": [a["id"] for a in ex.get("ambiguities") or []],
            }
        row["count"] += 1
        if v.get("line") is not None:
            row["lines"].append(v.get("line"))
    return list(rows.values())


# --------------------------------------------------------------------------------------
# Markdown
# --------------------------------------------------------------------------------------

_ICON = {VIOLATED: "\u274c", INTERP: "\u26a0\ufe0f", CONFORMANT: "\u2705", NOT_OBSERVABLE: "\u2796",
         UNEXERCISED: "\u2b1c"}
_SHORT = {VIOLATED: "violated", INTERP: "interpretation-dependent", CONFORMANT: "conformant",
          NOT_OBSERVABLE: "not observable", UNEXERCISED: "unexercised"}
BAR_WIDTH = 20
DASH = "\u2014"
_FULL, _LIGHT = "\u2588", "\u2591"


def _md(s: Any) -> str:
    text = re.sub(r"(?:\r\n|\r|\n)+", " ", str(s if s is not None else ""))
    return re.sub(r"(\\*)\|", lambda m: m.group(1) * 2 + r"\|", text)


def _code(s: Any) -> str:
    """Inline code span with dynamic backtick fencing and table-safe escaping."""
    t = _md(s)
    if not t:
        return ""
    runs = re.findall(r"`+", t)
    fence = "`" * (max((len(r) for r in runs), default=0) + 1)
    if t.startswith("`") or t.endswith("`") or (t.startswith(" ") and t.endswith(" ") and t.strip()):
        return f"{fence} {t} {fence}"
    return f"{fence}{t}{fence}"


def _ref(text: str, anchor: str, viewer_base: str) -> str:
    """`text` as inline code, linked into the Spec-Book Viewer only when a viewer base URL
    is configured (a bare `#req-...` fragment is a dead link on GitHub / Gerrit)."""
    code = _code(text) or DASH
    return f"[{code}]({viewer_base}{anchor})" if viewer_base and anchor else code


def _lines(row: dict[str, Any]) -> str:
    lines = row.get("lines") or []
    head = _code(f"{row['input']}:{lines[0]}") if lines else _code(row["input"])
    if row.get("count", 1) > 1:
        shown = ", ".join(str(x) for x in lines[:8]) + (", \u2026" if len(lines) > 8 else "")
        head += f" \u00d7{row['count']}" + (f" (lines {shown})" if lines else "")
    return head


def coverage(c: dict[str, int]) -> tuple[int, int]:
    """(exercised, observable) where observable excludes not-observable-for-actor."""
    return sum(c[s] for s in EXERCISED), sum(c.values()) - c[NOT_OBSERVABLE]


def coverage_bar(c: dict[str, int], width: int = BAR_WIDTH) -> str:
    ex, den = coverage(c)
    filled = round(width * ex / den) if den else 0
    pct = f"{100.0 * ex / den:.1f}%" if den else "n/a"
    return f"{_FULL * filled}{_LIGHT * (width - filled)} {ex:>3}/{den:<3} {pct:>6}"


def verdict_line(sc: dict[str, Any]) -> str:
    v = sc["summary"]["verdict"]
    subj = sc["subject_actor"]
    if v["result"] == "pass":
        return f"No violation by the {subj} in {len(sc['inputs'])} input(s)."
    bits = [f"{v['violated_requirements']} {subj} requirement(s) violated",
            f"{v['violated_queue_clauses']} queue clause(s) violated",
            f"{v['audit_errors']} audit error(s)",
            f"{v['unattributed_errors']} error finding(s) without a derivable requirement"]
    return " \u00b7 ".join(bits)


def _coverage_rows(sc: dict[str, Any]) -> list[tuple[str, dict[str, int]]]:
    s = sc["summary"]
    rows = [("all requirements", s["requirements"])]
    rows += [(f"{layer} requirements", s["by_layer"][layer]["requirements"]) for layer in LAYERS]
    rows += [("required sentences", s["required_sentences"]), ("queue clauses 0..63", s["queue_clauses"])]
    return rows


def _req_table(rows: list[dict[str, Any]], viewer_base: str) -> list[str]:
    L = ["| status | requirement | \u00a7 | actor | RFC 2119 | evidence | note |",
         "|---|---|---|---|---|---|---|"]
    for r in rows:
        ev = r["evidence"]
        evs = f"{ev['exercised']} ex / {ev['violations']} viol" if ev["exercised"] else ""
        L.append(f"| {_ICON[r['status']]} {_SHORT[r['status']]} | {_ref(r['id'], r['viewer_anchor'], viewer_base)} | "
                 f"{_md(r['section'])} | {_md(r['actor'])} | {_md(r['rfc2119']) or DASH} | {evs} | {_md(r['reason'])} |")
    return L


def _clause_table(rows: list[dict[str, Any]]) -> list[str]:
    L = ["| status | id | clause | \u00a7 | requirement (its status) | evidence |",
         "|---|---:|---|---|---|---|"]
    for c in rows:
        ev = c["evidence"]
        evs = f"{ev['exercised']} ex / {ev['violations']} viol" if ev["exercised"] else ""
        if c["requirement"]:
            tgt = f"{_code(c['requirement'])} ({_ICON[c['requirement_status']]})"
        else:
            tgt = ("candidates: " + ", ".join(_md(x) for x in c["candidates"])) if c["candidates"] else DASH
        L.append(f"| {_ICON[c['status']]} {_SHORT[c['status']]} | {c['id']} | {_code(c['name'])} | "
                 f"{_md(c['section'])} | {tgt} | {evs} |")
    return L


def _details(summary: str, body: list[str]) -> list[str]:
    return ["<details>", f"<summary>{summary}</summary>", "", *body, "", "</details>"]


def render_markdown(sc: dict[str, Any], viewer_base: str = "") -> str:
    viewer_base = lv_explain.validate_viewer_base(viewer_base)
    v = sc["summary"]["verdict"]
    ok = v["result"] == "pass"
    L = ["# Spec Compliance Scorecard", "",
         "## Verdict: " + ("\u2705 PASS" if ok else "\u274c FAIL"), "",
         f"**{_md(verdict_line(sc))}**"
         + (f" \u26a0\ufe0f {v['evidence_gaps']} evidence gap(s), see below." if v["evidence_gaps"] else ""), ""]
    o = sc.get("oasis") or {}
    oasis = (f"OASIS {_md(o.get('title') or 'VIRTIO')} {_code(o['tag'])}" if o.get("tag")
             else f"OASIS VIRTIO 1.4 ({lv_explain.SENTENCES_UNAVAILABLE_HINT})")
    L += [f"{oasis} \u00b7 subject actor: **{_md(sc['subject_actor'])}**", "",
          "| input | audit verdict | verdicts | audit errors |", "|---|---|---:|---:|"]
    for i in sc["inputs"]:
        L.append(f"| {_code(i['name'])} | {_md(i.get('verdict'))} | {i['verdicts']} | {i.get('errors', 0)} |")
    L += ["", "## Violations", ""]
    if not sc["violations"]:
        L.append(f"None: no finding breaks a rule that binds the {_md(sc['subject_actor'])}.")
    else:
        L += ["| source:line | rule | OASIS \u00a7 | message | OASIS quote |", "|---|---|---|---|---|"]
        for r in sc["violations"]:
            quote = f"\u201c{_md(r['quote'])}\u201d" if r.get("quote") else DASH
            amb = f" ({_md(', '.join(r['ambiguity_ids']))})" if r.get("ambiguity_ids") else ""
            L.append(f"| {_lines(r)} | {_ref(r['rule'], r['viewer_anchor'], viewer_base)}{amb} | "
                     f"{_md(r['section']) or DASH} | {_md(r['message'])} | {quote} |")
    if sc.get("evidence_gaps"):
        L += ["", "## Evidence gaps", "",
              "The trace is missing evidence for some checks (no verdict is derived from it):", ""]
        for g in sc["evidence_gaps"]:
            where = _code(f"{g['input']}:{g['line']}") if g.get("line") is not None else _code(g["input"])
            L.append(f"- {where} {_md(g['kind'])}: {_md(g['message'])}")
    L += ["", "## Coverage", "", "```"]
    width = max(len(label) for label, _c in _coverage_rows(sc))
    for label, c in _coverage_rows(sc):
        tail = "  ".join(f"{_ICON[st]}{c[st]}" for st in STATUS_ORDER if st != NOT_OBSERVABLE)
        L.append(f"{label:<{width}}  {coverage_bar(c)}  {tail}  \u2796{c[NOT_OBSERVABLE]}")
    L += ["```", "",
          "Exercised = \u274c violated + \u26a0\ufe0f interpretation-dependent + \u2705 conformant. The "
          f"denominator excludes \u2796 not-observable-for-actor (rules binding the peer of the "
          f"{_md(sc['subject_actor'])}); \u2b1c is unexercised.", ""]
    sections = sc["summary"]["by_section"]
    live = {k: c for k, c in sections.items() if any(c[s] for s in EXERCISED)}
    rest = {k: c for k, c in sections.items() if k not in live}
    head = ["| section | " + " | ".join(_ICON[st] for st in STATUS_ORDER) + " |",
            "|---|" + "---:|" * len(STATUS_ORDER)]

    def sec_rows(d: dict[str, dict[str, int]]) -> list[str]:
        return [f"| {_md(k) or DASH} | " + " | ".join(str(c[st]) for st in STATUS_ORDER) + " |" for k, c in d.items()]

    L += ["## By OASIS section (exercised requirements)", ""]
    L += head + sec_rows(live) if live else ["No requirement was exercised."]
    if rest:
        L += [""] + _details(f"{len(rest)} section(s) with no exercised requirement", head + sec_rows(rest))
    for layer in LAYERS:
        rows = [r for r in sc["requirements"] if r["layer"] == layer]
        shown = [r for r in rows if r["status"] in EXERCISED]
        folded = [r for r in rows if r["status"] not in EXERCISED]
        L += ["", f"## {layer.capitalize()} requirements", ""]
        L += _req_table(shown, viewer_base) if shown else ["None exercised."]
        if folded:
            n_no = sum(1 for r in folded if r["status"] == NOT_OBSERVABLE)
            L += [""] + _details(f"{n_no} \u2796 not observable for the {_md(sc['subject_actor'])}, "
                                 f"{len(folded) - n_no} \u2b1c unexercised", _req_table(folded, viewer_base))
    L += ["", "## Queue clauses (oracle catalog)", "",
          "A clause is one oracle check; a requirement can group several. A clause is \u2705 when "
          "exercised without violation, while its requirement can still be \u26a0\ufe0f because the "
          "requirement's verdict depends on an ambiguity (AMB) resolution. The requirement's own "
          "status is shown in brackets.", ""]
    visible = [c for c in sc["queue_clauses"]
               if c["status"] == VIOLATED or (c["id"] >= 50 and c["status"] in EXERCISED)]
    L += _clause_table(visible) if visible else ["No violated clause and no exercised sub-clause (50..63)."]
    L += [""] + _details("All 64 queue clauses", _clause_table(sc["queue_clauses"]))
    viol = [x for x in sc["sentences"] if x["status"] == VIOLATED]
    L += ["", "## Violated OASIS sentences", ""]
    if not viol:
        L.append("None.")
    for x in viol:
        parts = []
        if x.get("section"):
            parts.append(f"**{_md(x['section'])}**")
        if x.get("rfc2119"):
            parts.append(f"[{_md('/'.join(x['rfc2119']))}]")
        if x.get("text"):
            parts.append(f"\u201c{_md(x['text'])}\u201d")
        else:
            parts.append(_code(x["id"]))
        L.append("- " + " ".join(parts) + " \u2014 "
                 + ", ".join(_ref(r, lv_explain.req_anchor(r), viewer_base) for r in x["requirements"]))
    L += _peer_section(sc)
    L += _unattributed_section(sc)
    L.append("")
    return "\n".join(L)


def _peer_findings(sc: dict[str, Any]) -> list[dict[str, Any]]:
    """Peer-actor violations deduplicated by finding (a clause and its requirement list the
    same finding once), each with every rule it was recorded against."""
    by: dict[tuple[Any, ...], dict[str, Any]] = {}
    for p in sc.get("peer_actor_violations") or []:
        rule = f"clause {p['id']}" if p["kind"] == "queue_clause" else str(p["id"])
        for w in p["first_violations"]:
            key = (w.get("input"), w.get("line"), w.get("reason") or w.get("tag"))
            row = by.setdefault(key, {"input": w.get("input"), "line": w.get("line"),
                                      "actor": w.get("actor"), "what": key[2] or "", "rules": []})
            if rule not in row["rules"]:
                row["rules"].append(rule)
    return list(by.values())


def _peer_section(sc: dict[str, Any]) -> list[str]:
    rows = _peer_findings(sc)
    if not rows:
        return []
    L = ["", f"## Peer-actor violations (not counted against the {_md(sc['subject_actor'])})", "",
         f"These rules bind the other actor, so they stay {_ICON[NOT_OBSERVABLE]} "
         f"{NOT_OBSERVABLE} above; the findings are kept here.", "",
         "| source:line | actor | finding | rules |", "|---|---|---|---|"]
    for r in rows:
        src = _code(f"{r['input']}:{r['line']}") if r.get("line") is not None else _code(r["input"])
        L.append(f"| {src} | {_md(r['actor'])} | {_md(r['what'])} | "
                 + ", ".join(_code(x) for x in r["rules"]) + " |")
    return L


def fold_unattributed(findings: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by: dict[tuple[Any, ...], dict[str, Any]] = {}
    for f in findings:
        key = (f.get("input"), f.get("class"), f.get("layer"), f.get("rule_id"),
               f.get("reason") or f.get("tag"), f.get("message"), f.get("note"))
        row = by.setdefault(key, dict(f, lines=[], count=0))
        row["count"] += 1
        if f.get("line") is not None:
            row["lines"].append(f.get("line"))
    return list(by.values())


_CLASS_ICON = {UNATTR_ERROR: "\u274c error", UNATTR_POLICY: "\u2139\ufe0f policy", UNATTR_GAP: "\u26a0\ufe0f gap"}


def _unattributed_section(sc: dict[str, Any]) -> list[str]:
    if not sc["unattributed_findings"]:
        return []
    L = ["", "## Findings without a derivable requirement", "",
         "\u274c errors count in the verdict; \u2139\ufe0f oracle policy findings do not.", "",
         "| source:line | class | layer | rule / reason | message | note |", "|---|---|---|---|---|---|"]
    for f in fold_unattributed(sc["unattributed_findings"]):
        what = f.get("rule_id") or f.get("reason") or f.get("tag") or ""
        what_cell = _code(what) if what else DASH
        L.append(f"| {_lines(f)} | {_md(_CLASS_ICON.get(f.get('class'), f.get('class')))} | {_md(f.get('layer'))} | "
                 f"{what_cell} | {_md(f.get('message') or '')} | {_md(f['note'])} |")
    return L


# --------------------------------------------------------------------------------------
# HTML (self-contained, zero dependencies)
# --------------------------------------------------------------------------------------

_CSS = """
:root{--bg:#fff;--fg:#1f2328;--mute:#59636e;--line:#d1d9e0;--card:#f6f8fa;--bad:#cf222e;
--warn:#9a6700;--ok:#1a7f37;--na:#818b98;--bar:#2da44e}
@media (prefers-color-scheme:dark){:root{--bg:#0d1117;--fg:#e6edf3;--mute:#9198a1;--line:#3d444d;
--card:#151b23;--bad:#f85149;--warn:#d29922;--ok:#3fb950;--na:#656c76;--bar:#2ea043}}
body{font:14px/1.45 system-ui,sans-serif;background:var(--bg);color:var(--fg);margin:0 auto;
max-width:1200px;padding:16px}
h1{font-size:22px;margin:0 0 8px}h2{font-size:17px;border-bottom:1px solid var(--line);padding-bottom:4px}
.banner{padding:14px 18px;border-radius:8px;font-size:18px;font-weight:600;color:#fff}
.banner.fail{background:var(--bad)}.banner.pass{background:var(--ok)}.banner small{display:block;
font-weight:400;font-size:14px;opacity:.95}
table{border-collapse:collapse;width:100%;margin:6px 0}td,th{border:1px solid var(--line);
padding:4px 6px;text-align:left;vertical-align:top}th{background:var(--card)}
code{font:12px ui-monospace,monospace}.mute{color:var(--mute)}
.card{background:var(--card);border-left:4px solid var(--bad);padding:8px 12px;margin:8px 0;border-radius:4px}
blockquote{margin:6px 0;padding-left:10px;border-left:3px solid var(--line);color:var(--mute)}
.cov{display:grid;grid-template-columns:180px 1fr 90px;gap:4px 10px;align-items:center}
.bar{height:12px;background:var(--line);border-radius:6px;overflow:hidden}
.bar>span{display:block;height:100%;background:var(--bar)}
.s-violated{color:var(--bad)}.s-interpretation-dependent{color:var(--warn)}
.s-conformant-exercised{color:var(--ok)}.s-not-observable-for-actor,.s-unexercised{color:var(--na)}
button{background:var(--card);color:var(--fg);border:1px solid var(--line);border-radius:12px;
padding:2px 10px;margin:2px;cursor:pointer}button.on{border-color:var(--fg);font-weight:600}
"""

_JS = """
const st=new Set(['violated','interpretation-dependent','conformant-exercised']),ly=new Set(['queue','transport','device']);
function sync(){document.querySelectorAll('#reqs tbody tr').forEach(r=>{r.hidden=!(st.has(r.dataset.status)&&ly.has(r.dataset.layer))});
document.querySelectorAll('button[data-f]').forEach(b=>{const s=b.dataset.f==='s'?st:ly;b.classList.toggle('on',s.has(b.dataset.v))})}
document.querySelectorAll('button[data-f]').forEach(b=>b.onclick=()=>{const s=b.dataset.f==='s'?st:ly;
s.has(b.dataset.v)?s.delete(b.dataset.v):s.add(b.dataset.v);sync()});sync();
"""


def _h(s: Any) -> str:
    return html.escape(str(s if s is not None else ""), quote=True)


def _href(text: str, anchor: str, viewer_base: str) -> str:
    code = f"<code>{_h(text)}</code>"
    return f'<a href="{_h(viewer_base + anchor)}">{code}</a>' if viewer_base and anchor else code


def render_html(sc: dict[str, Any], viewer_base: str = "") -> str:
    viewer_base = lv_explain.validate_viewer_base(viewer_base)
    v = sc["summary"]["verdict"]
    ok = v["result"] == "pass"
    o = sc.get("oasis") or {}
    oasis_html = (f"OASIS {_h(o.get('title') or 'VIRTIO')} <code>{_h(o['tag'])}</code>"
                  if o.get("tag")
                  else f"OASIS VIRTIO 1.4 ({_h(lv_explain.SENTENCES_UNAVAILABLE_HINT)})")
    H = ["<!DOCTYPE html>", "<!-- Generated by conformance/auditor/explain/scorecard.py (lv-scorecard-v1); do not edit. -->",
         '<html lang="en"><head><meta charset="utf-8">',
         '<meta name="viewport" content="width=device-width,initial-scale=1">',
         "<title>Spec Compliance Scorecard</title>", f"<style>{_CSS}</style></head><body>",
         "<h1>Spec Compliance Scorecard</h1>",
         f'<div class="banner {"pass" if ok else "fail"}">Verdict: {"PASS" if ok else "FAIL"}'
         f"<small>{_h(verdict_line(sc))}"
         + (f" &middot; {v['evidence_gaps']} evidence gap(s)" if v["evidence_gaps"] else "") + "</small></div>",
         f'<p class="mute">{oasis_html}'
         f" &middot; subject actor: <b>{_h(sc['subject_actor'])}</b> &middot; inputs: "
         + ", ".join(f"<code>{_h(i['name'])}</code> ({_h(i.get('verdict'))})" for i in sc["inputs"]) + "</p>",
         "<h2>Violations</h2>"]
    if not sc["violations"]:
        H.append(f"<p>None: no finding breaks a rule that binds the {_h(sc['subject_actor'])}.</p>")
    for r in sc["violations"]:
        lines = ", ".join(str(x) for x in r["lines"])
        meta_bits = []
        if lines:
            meta_bits.append(f"line(s) {_h(lines)}")
        if r["count"] > 1:
            meta_bits.append(f"&times;{r['count']}")
        meta = f' <span class="mute">{" ".join(meta_bits)}</span>' if meta_bits else ""
        H.append(f'<div class="card"><b>{_h(r["input"])}</b>{meta} &middot; '
                 f"{_href(r['rule'], r['viewer_anchor'], viewer_base)}"
                 + (f" &middot; {_h(r['section'])}" if r.get("section") else "")
                 + (f" &middot; {_h(', '.join(r['ambiguity_ids']))}" if r.get("ambiguity_ids") else "")
                 + f"<div>{_h(r['message'])}</div>"
                 + (f"<blockquote>&ldquo;{_h(r['quote'])}&rdquo;</blockquote>" if r.get("quote") else "")
                 + "</div>")
    if sc.get("evidence_gaps"):
        H.append("<h2>Evidence gaps</h2><ul>")
        H += [f"<li><code>{_h(g['input'])}{':' + _h(g['line']) if g.get('line') is not None else ''}</code> "
              f"{_h(g['kind'])}: {_h(g['message'])}</li>" for g in sc["evidence_gaps"]]
        H.append("</ul>")
    H.append('<h2>Coverage</h2><div class="cov">')
    for label, c in _coverage_rows(sc):
        ex, den = coverage(c)
        pct = 100.0 * ex / den if den else 0.0
        H.append(f'<span>{_h(label)}</span><div class="bar" title="{ex}/{den}"><span style="width:{pct:.1f}%">'
                 f'</span></div><span>{ex}/{den} ({pct:.1f}%)</span>')
    H.append('</div><p class="mute">Exercised = violated + interpretation-dependent + conformant; '
             "the denominator excludes not-observable-for-actor.</p>")
    H.append("<h2>Requirements</h2><div>Status: " + "".join(
        f'<button data-f="s" data-v="{_h(s)}">{_ICON[s]} {_h(_SHORT[s])}</button>' for s in STATUS_ORDER)
        + " &nbsp; Layer: " + "".join(f'<button data-f="l" data-v="{_h(x)}">{_h(x)}</button>' for x in LAYERS)
        + "</div>")
    H.append('<table id="reqs"><thead><tr><th>status</th><th>requirement</th><th>&sect;</th><th>actor</th>'
             "<th>RFC 2119</th><th>evidence</th><th>note</th></tr></thead><tbody>")
    for r in sc["requirements"]:
        ev = r["evidence"]
        evs = f"{ev['exercised']} ex / {ev['violations']} viol" if ev["exercised"] else ""
        st_h = _h(r["status"])
        ly_h = _h(r["layer"])
        H.append(f'<tr data-status="{st_h}" data-layer="{ly_h}"><td class="s-{st_h}">'
                 f'{_ICON[r["status"]]} {_h(_SHORT[r["status"]])}</td><td>{_href(r["id"], r["viewer_anchor"], viewer_base)}'
                 f'</td><td>{_h(r["section"])}</td><td>{_h(r["actor"])}</td><td>{_h(r["rfc2119"])}</td>'
                 f"<td>{evs}</td><td>{_h(r['reason'])}</td></tr>")
    H.append("</tbody></table>")
    viol = [x for x in sc["sentences"] if x["status"] == VIOLATED]
    if viol:
        H.append("<h2>Violated OASIS sentences</h2>")
        for x in viol:
            parts = []
            if x.get("section"):
                parts.append(f"<b>{_h(x['section'])}</b>")
            if x.get("rfc2119"):
                parts.append(f"[{_h('/'.join(x['rfc2119']))}]")
            if x.get("text"):
                parts.append(f"&ldquo;{_h(x['text'])}&rdquo;")
            else:
                parts.append(f"<code>{_h(x['id'])}</code>")
            refs = ", ".join(_href(r, lv_explain.req_anchor(r), viewer_base) for r in x["requirements"])
            H.append(f"<blockquote>{' '.join(parts)} {refs}</blockquote>")
    H.append("<details><summary>All 64 queue clauses</summary><table><tr><th>status</th><th>id</th>"
             "<th>clause</th><th>&sect;</th><th>requirement</th></tr>")
    for c in sc["queue_clauses"]:
        cst_h = _h(c["status"])
        H.append(f'<tr><td class="s-{cst_h}">{_ICON[c["status"]]} {_h(_SHORT[c["status"]])}</td>'
                 f'<td>{_h(c["id"])}</td><td><code>{_h(c["name"])}</code></td><td>{_h(c["section"])}</td>'
                 f'<td>{_h(c["requirement"] or ", ".join(c["candidates"]) or "")}</td></tr>')
    H.append("</table></details>")
    peers = _peer_findings(sc)
    if peers:
        H.append(f"<h2>Peer-actor violations (not counted against the {_h(sc['subject_actor'])})</h2>"
                 f'<p class="mute">These rules bind the other actor, so they stay '
                 f"{_ICON[NOT_OBSERVABLE]} {_h(NOT_OBSERVABLE)} above; the findings are kept here.</p>"
                 "<table><thead><tr><th>source:line</th><th>actor</th><th>finding</th>"
                 "<th>rules</th></tr></thead><tbody>")
        for r in peers:
            src = f"{r['input']}:{r['line']}" if r.get("line") is not None else str(r["input"])
            rules = ", ".join(f"<code>{_h(x)}</code>" for x in r["rules"])
            H.append(f"<tr><td><code>{_h(src)}</code></td><td>{_h(r['actor'])}</td>"
                     f"<td>{_h(r['what'])}</td><td>{rules}</td></tr>")
        H.append("</tbody></table>")
    unattr = fold_unattributed(sc["unattributed_findings"])
    if unattr:
        H.append("<h2>Findings without a derivable requirement</h2><table><tr><th>source</th><th>class</th>"
                 "<th>rule / reason</th><th>message</th><th>note</th></tr>")
        H += [f"<tr><td><code>{_h(f['input'])}</code>"
              + (f" {_h(', '.join(map(str, f['lines'])))}" if f["lines"] else "")
              + (f" &times;{f['count']}" if f["count"] > 1 else "") + f"</td><td>{_h(f.get('class'))}</td>"
              f"<td><code>{_h(f.get('rule_id') or f.get('reason') or f.get('tag') or '')}</code></td>"
              f"<td>{_h(f.get('message') or '')}</td><td>{_h(f['note'])}</td></tr>" for f in unattr]
        H.append("</table>")
    H.append(f"<script>{_JS}</script></body></html>")
    return "\n".join(H) + "\n"


# --------------------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------------------


def _input_display_names(paths: list[Path]) -> list[str]:
    """Basename when unique; shortest unique trailing POSIX path suffix when basenames
    collide (falling back to `#<n>` only if identical paths are passed repeatedly)."""
    parts_list = [p.parts for p in paths]
    names = [p.name for p in paths]
    by_name: dict[str, list[int]] = collections.defaultdict(list)
    for idx, n in enumerate(names):
        by_name[n].append(idx)
    for idxs in by_name.values():
        if len(idxs) <= 1:
            continue
        max_len = max(len(parts_list[i]) for i in idxs)
        pending = list(idxs)
        k = 2
        while pending and k <= max_len:
            cand = {i: Path(*parts_list[i][-k:]).as_posix() for i in pending}
            counts = collections.Counter(cand.values())
            still: list[int] = []
            for i in pending:
                if counts[cand[i]] == 1:
                    names[i] = cand[i]
                else:
                    still.append(i)
            pending = still
            k += 1
        if pending:
            res_parts = {i: paths[i].resolve().parts for i in pending}
            r_max = max(len(ps) for ps in res_parts.values())
            k = 2
            while pending and k <= r_max:
                cand = {i: Path(*res_parts[i][-k:]).as_posix() for i in pending}
                counts = collections.Counter(cand.values())
                still = []
                for i in pending:
                    if counts[cand[i]] == 1:
                        names[i] = cand[i]
                    else:
                        still.append(i)
                pending = still
                k += 1
            for i in pending:
                names[i] = paths[i].as_posix()
        final_counts = collections.Counter(names)
        seen_dup: dict[str, int] = collections.Counter()
        for i in idxs:
            if final_counts[names[i]] > 1:
                seen_dup[names[i]] += 1
                names[i] = f"{names[i]}#{seen_dup[names[i]]}"
    return names


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="scorecard.py", description=__doc__.split("\n", 1)[0])
    ap.add_argument("inputs", nargs="+",
                    help="lv-audit-v1 JSON files (`lv_audit.py audit --format json`), or lv-trace-v1 "
                         "`.jsonl` traces which are audited first (requires the oracle)")
    ap.add_argument("--out-dir", default=None,
                    help="write scorecard.json, scorecard.md and scorecard.html here")
    ap.add_argument("--html-out", default=None, help="write the self-contained HTML report to this path")
    ap.add_argument("--stdout", choices=("json", "md", "html"), default=None, help="print one format to stdout")
    ap.add_argument("--oracle", default=None,
                    help="oracle for `.jsonl` inputs and the live CLAUSE_CATALOG (default: "
                         "$LEAN_VIRTIO_ORACLE or <repo>/.lake/build/bin/lean_virtio_oracle)")
    ap.add_argument("--no-text", action="store_true",
                    help="omit verbatim OASIS sentence text and quotes from all outputs (JSON, Markdown, and HTML)")
    ap.add_argument("--repo-root", default=None)
    ap.add_argument("--subject", choices=("device", "driver"), default=None,
                    help="actor the scorecard judges (default: the inputs' subject_actor); only "
                         "requirements binding it (or invariants) can be violated")
    ap.add_argument("--viewer-base", default=os.environ.get("LV_VIEWER_BASE", ""),
                    help="Spec-Book Viewer URL prefix for links (default: $LV_VIEWER_BASE); without "
                         "it no viewer links are emitted")
    ap.add_argument("--fail-on-violation", action="store_true",
                    help="exit 1 when the verdict is FAIL (any violated requirement or queue clause, "
                         "audit error, or error finding without a derivable requirement)")
    args = ap.parse_args(argv)
    try:
        viewer_base = lv_explain.validate_viewer_base(args.viewer_base)
        repo_root = Path(args.repo_root) if args.repo_root else None
        oracle = str(lv_explain.resolve_oracle(args.oracle)) if args.oracle else None
        cat = lv_explain.load_catalog(args.repo_root, oracle)
        paths = [Path(p) for p in args.inputs]
        disp_names = _input_display_names(paths)
        docs = []
        for p, disp in zip(paths, disp_names):
            if p.suffix == ".jsonl":
                docs.append((disp, audit_trace(p, oracle, repo_root=repo_root)))
            else:
                docs.append((disp, load_audit(p)))
        sc = build_scorecard(docs, cat, subject=args.subject)
        if args.no_text:
            for s in sc["sentences"]:
                s.pop("text", None)
            for r in sc["violations"]:
                r.pop("quote", None)
        md = render_markdown(sc, viewer_base)
        page = render_html(sc, viewer_base)
    except (ScorecardError, lv_explain.ExplainError) as exc:
        print(f"scorecard: {exc}", file=sys.stderr)
        return 2
    except (OSError, ValueError) as exc:  # catalog sources unreadable / malformed
        print(f"scorecard: cannot build catalog: {exc}", file=sys.stderr)
        return 2
    js = json.dumps(sc, indent=2, ensure_ascii=False) + "\n"
    written = []
    try:
        if args.out_dir or not (args.stdout or args.html_out):
            out = Path(args.out_dir or ".")
            out.mkdir(parents=True, exist_ok=True)
            for fname, text in (("scorecard.json", js), ("scorecard.md", md), ("scorecard.html", page)):
                (out / fname).write_text(text, encoding="utf-8")
                written.append(str(out / fname))
        if args.html_out:
            Path(args.html_out).write_text(page, encoding="utf-8")
            written.append(args.html_out)
    except OSError as exc:
        print(f"scorecard: cannot write output: {exc}", file=sys.stderr)
        return 2
    v = sc["summary"]["verdict"]
    line = (f"scorecard: {v['result'].upper()} - {v['violated_requirements']} requirement(s) and "
            f"{v['violated_queue_clauses']} queue clause(s) violated, {v['audit_errors']} audit error(s), "
            f"{v['unattributed_errors']} unattributed error(s), {v['evidence_gaps']} evidence gap(s)")
    if args.stdout:
        sys.stdout.write({"json": js, "md": md, "html": page}[args.stdout])
        print(line, file=sys.stderr)
    else:
        print(line + (f" -> {', '.join(written)}" if written else ""))
    if args.fail_on_violation and v["result"] == "fail":
        return 1
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BrokenPipeError:  # e.g. `| head`
        sys.stderr.close()
        sys.exit(0)
