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

"""Structural Anti-Hole Auditor for LeanVirtio Specifications (Rules S1-S5).

Consumes kernel-exact semantic field-liveness data (`fieldLiveness`) and declaration
metadata from `build/export.json` plus `tools/lint/allowlist.toml`,
`tools/mutation/device.py`, `LeanVirtio/Spec/Device/`, and `traceability/ledgers/`
to fail closed on structural specification blind spots:

  S1 (Zero Dead Knobs)        : Every field on `*Config`, `*Policy`, `*Profile`, or
                                `*Features` structs MUST be `execSemantic = true`
                                (never allowlistable).
  S2a (Zero Ghost State Flags): Every `Bool` field on an active `*State` or `*World`
                                struct MUST be `execSemantic = true` (never allowlistable).
  S2b (Complete Accounting)   : Every other non-`execSemantic` field MUST be listed in
                                `tools/lint/allowlist.toml` with a valid category,
                                and every `observable_*` / `diagnostic_output` /
                                `result_output` field MUST be read in a Lean proof
                                (`proofTypeUsed = true`) or in `LeanVirtio/Oracle/**/*.lean`.
  S3 (No Stale Allowlist)     : Every allowlist entry MUST resolve to an existing
                                non-`execSemantic` field in `export.json`.
  S4 (Per-Device Symmetry)    : Every concrete device directory `<Dev>/` under
                                `LeanVirtio/Spec/Device/` MUST have:
                                  - S4a: `Spec/Device/<Dev>/{Protocol,Runtime}.lean`,
                                         `Proofs/Device/<Dev>/{Protocol,Runtime}.lean`,
                                         `Proofs/Witnesses/Device/<Dev>.lean`
                                  - S4b: non-zero `S*`, `P*`, and `M*` mutants in
                                         `tools/mutation/device.py`
                                  - S4c: 100% constructor reference coverage in theorems
                                         for multi-constructor `inductive` types declared in
                                         `LeanVirtio/Spec/Device/<Dev>/Protocol.lean`
                                  - S4d: `DeviceEvent.chain` exposes BOTH
                                         `hasReadableDesc : Bool` and `hasWritableDesc : Bool`,
                                         and the executors reference all five events.
                                  - S4e: every concrete device under `LeanVirtio/Spec/Device/<Dev>/`
                                         declares a closed public `DeviceSpec` and every such `DeviceSpec`
                                         has a closed, binder-free, axiom-clean, `native_decide`-free
                                         `theorem ... : DeviceCertified <spec> _` under
                                         `LeanVirtio.Proofs.Device.<Dev>.*` (kernel-exact via
                                         `returnHeadConst` / `returnHeadArgs` / `hasPropHypotheses` /
                                         `binderCount`)
  S5 (Temporal Flow Closure)  : Every temporal/causal ordering sentence in a
                                `kind = "protocol"` flow across `traceability/ledgers/*.toml`
                                MUST be backed by a requirement with `negative_witnesses`,
                                a linked `[ambiguities.*]` entry with a `neg_*` witness, or
                                an explicit verified `order_witness` on its flow alignment.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import re
import sys
import tomllib
from pathlib import Path
from typing import Any

TOOLS_LINT_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TOOLS_LINT_DIR.parents[1]
BUILD_DIR = LEAN_VIRTIO_DIR / "build"
SPEC_DIR = LEAN_VIRTIO_DIR

DEFAULT_EXPORT = BUILD_DIR / "export.json"
DEFAULT_ALLOWLIST = TOOLS_LINT_DIR / "allowlist.toml"
DEFAULT_SENTENCES = BUILD_DIR / "sentences.json"
DEFAULT_REQUIREMENTS = LEAN_VIRTIO_DIR / "traceability" / "ledgers"


def _spec_src_root(lean_root: Path) -> Path:
    spec_dir = lean_root / "spec"
    return spec_dir if spec_dir.is_dir() else lean_root

KNOB_STRUCT_SUFFIXES = ("Config", "Policy", "Profile", "Features")
STATE_STRUCT_SUFFIXES = ("State", "World")

VALID_ALLOW_CATEGORIES = frozenset(
    {
        "observable_counter",
        "observable_log",
        "observable_metadata",
        "diagnostic_output",
        "result_output",
        "ring_register_shadow",
        "legacy_superseded",
    }
)

OBSERVABLE_CATEGORIES = frozenset(
    {
        "observable_counter",
        "observable_log",
        "observable_metadata",
        "diagnostic_output",
        "result_output",
    }
)

# Matches explicit temporal/causal protocol ordering statements in OASIS prose.
TEMPORAL_FLOW_RE = re.compile(
    r"(?:"
    r"\bcan then\b"
    r"|\bafter (?:creating|initializing|receiving|sending|setting|reading|writing|resetting|negotiating)\b"
    r"|\bin response to\b"
    r"|\bbefore (?:sending|receiving|using|adding|removing|setting|reading|writing|notifying|updating|making|presenting|transitioning|completing|resuming)\b"
    r"|\bonly after\b"
    r"|\bprior to\b"
    r"|\bonce (?:the |a |each )?(?:driver|device|port|feature|queue|buffer|configuration)\b"
    r")",
    re.IGNORECASE,
)


def _strip_lean_comments(text: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments.
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def _load_oracle_corpus(lean_root: Path) -> dict[str, str]:
    src_root = _spec_src_root(lean_root)
    oracle_dir = src_root / "LeanVirtio" / "Oracle"
    if not oracle_dir.is_dir():
        oracle_dir = src_root / "Oracle"
    if not oracle_dir.is_dir():
        return {}
    files: dict[str, str] = {}
    for p in sorted(oracle_dir.rglob("*.lean")):
        rel = p.relative_to(src_root).as_posix()
        files[rel] = _strip_lean_comments(p.read_text(encoding="utf-8"))
    return files


def _short_struct_name(full_struct: str) -> str:
    return full_struct.rsplit(".", 1)[-1]


def _struct_module_hints(full_struct: str, module_name: str) -> tuple[str, ...]:
    hints: list[str] = []
    short = _short_struct_name(full_struct)
    if short:
        hints.append(short)
    if module_name:
        hints.append(module_name)
    return tuple(dict.fromkeys(hints))


def _is_knob_struct(full_struct: str) -> bool:
    short = _short_struct_name(full_struct)
    return short.endswith(KNOB_STRUCT_SUFFIXES)


def _is_active_state_struct(full_struct: str) -> bool:
    short = _short_struct_name(full_struct)
    if short.endswith("Result"):
        return False
    return short.endswith(STATE_STRUCT_SUFFIXES)


def _field_used_in_oracle(
    field_name: str,
    oracle_corpus: str | dict[str, str],
    struct_name: str = "",
    module_name: str = "",
) -> bool:
    if not oracle_corpus or not field_name:
        return False
    fld_re = re.compile(rf"\.{re.escape(field_name)}\b")
    if isinstance(oracle_corpus, str):
        return bool(fld_re.search(oracle_corpus))
    short = _short_struct_name(struct_name) if struct_name else ""
    hints = _struct_module_hints(struct_name, module_name)
    for text in oracle_corpus.values():
        if not fld_re.search(text):
            continue
        if short:
            if re.search(rf"\b{re.escape(short)}\b", text):
                return True
        elif not hints or any(re.search(rf"\b{re.escape(h)}\b", text) for h in hints):
            return True
    return False


def check_field_liveness(
    export_data: dict[str, Any],
    allowlist_doc: dict[str, Any],
    oracle_corpus: str | dict[str, str],
) -> tuple[list[str], dict[str, Any]]:
    """Enforce Rules S1, S2a, S2b, and S3 over kernel `fieldLiveness`."""
    errors: list[str] = []
    field_rows = export_data.get("fieldLiveness")
    if not isinstance(field_rows, list) or not field_rows:
        return [
            "S1/S2: `export.json` is missing non-empty `fieldLiveness` array "
            "(rebuild and re-run `lake exe trace_export`)"
        ], {}

    if allowlist_doc.get("schema_version") != 1:
        errors.append(
            f"S2/S3: allowlist `schema_version` must be 1, got {allowlist_doc.get('schema_version')!r}"
        )

    allow_by_proj: dict[str, dict[str, Any]] = {}
    for entry in allowlist_doc.get("allow", []):
        proj = str(entry.get("proj", "")).strip()
        cat = str(entry.get("category", "")).strip()
        just = str(entry.get("justification", "")).strip()
        if not proj:
            errors.append("S3: allowlist entry missing non-empty `proj`")
            continue
        if proj in allow_by_proj:
            errors.append(f"S3: duplicate allowlist entry `{proj}`")
            continue
        if cat not in VALID_ALLOW_CATEGORIES:
            errors.append(
                f"S2: allowlist entry `{proj}` has invalid category {cat!r} "
                f"(valid: {sorted(VALID_ALLOW_CATEGORIES)})"
            )
        if not just:
            errors.append(f"S2: allowlist entry `{proj}` missing non-empty `justification`")
        allow_by_proj[proj] = entry

    by_proj: dict[str, dict[str, Any]] = {}
    non_exec_count = 0
    for row in field_rows:
        proj = str(row.get("proj") or row.get("field") or "")
        field_name = str(row.get("field", "")).rsplit(".", 1)[-1]
        struct_name = str(row.get("struct", ""))
        exec_sem = bool(row.get("execSemantic", False))
        is_bool = bool(row.get("isBool", False))
        proof_used = bool(row.get("proofTypeUsed", False))
        by_proj[proj] = row

        if exec_sem:
            continue
        non_exec_count += 1

        # Rule S1: Dead config/policy/profile/feature knob (never allowlistable).
        if _is_knob_struct(struct_name):
            errors.append(
                f"S1 (DeadKnob): `{proj}` on `{struct_name}` has `execSemantic = false` "
                "(config/policy/profile/feature knobs MUST affect executable semantics; cannot be allowlisted)"
            )
            continue

        # Rule S2a: Ghost Bool state flag on active *State/*World struct (never allowlistable).
        if is_bool and _is_active_state_struct(struct_name):
            errors.append(
                f"S2a (GhostStateFlag): `{proj} : Bool` on `{struct_name}` has `execSemantic = false` "
                "(active protocol `Bool` state flags MUST gate executable transitions/guards; cannot be allowlisted)"
            )
            continue

        # Rule S2b: Non-execSemantic field must be explicitly allowlisted and (if observable) observed.
        allow_entry = allow_by_proj.get(proj)
        if allow_entry is None:
            errors.append(
                f"S2b (UnaccountedField): `{proj}` (`{row.get('fieldType', '?')}`) has `execSemantic = false` "
                "and is not registered in `tools/lint/allowlist.toml`"
            )
            continue

        cat = str(allow_entry.get("category", ""))
        if cat in OBSERVABLE_CATEGORIES:
            if not proof_used and not _field_used_in_oracle(
                field_name, oracle_corpus, struct_name=struct_name, module_name=str(row.get("module", ""))
            ):
                errors.append(
                    f"S2b (UnobservedField): `{proj}` is allowlisted as `{cat}` "
                    "but is read in neither any Lean proof/witness (`proofTypeUsed = false`) "
                    "nor `Oracle/**/*.lean`"
                )

    # Rule S3: Stale allowlist entries (removed fields or fields that became execSemantic).
    for proj in sorted(allow_by_proj):
        row = by_proj.get(proj)
        if row is None:
            errors.append(
                f"S3 (StaleAllowlist): allowlist entry `{proj}` does not match any field in `export.json`"
            )
        elif bool(row.get("execSemantic", False)):
            errors.append(
                f"S3 (StaleAllowlist): allowlist entry `{proj}` is now `execSemantic = true`; "
                "remove it from `tools/lint/allowlist.toml`"
            )

    summary = {
        "fields_total": len(field_rows),
        "fields_exec_semantic": len(field_rows) - non_exec_count,
        "fields_non_exec_semantic": non_exec_count,
        "allowlist_entries": len(allow_by_proj),
    }
    return errors, summary


def _uses_new_layout(lean_root: Path) -> bool:
    return (_spec_src_root(lean_root) / "LeanVirtio" / "Spec" / "Device").is_dir()


def discover_concrete_devices(lean_root: Path) -> list[str]:
    """Discover all concrete device spec modules under `LeanVirtio/Spec/Device/<Dev>/Protocol.lean`
    (with fallback to legacy `LeanVirtio/Device/<Dev>.lean` for synthetic unit tests)."""
    src_root = _spec_src_root(lean_root)
    new_dev_dir = src_root / "LeanVirtio" / "Spec" / "Device"
    if new_dev_dir.is_dir():
        devices: list[str] = []
        for sub in sorted(new_dev_dir.iterdir()):
            if sub.is_dir() and (sub / "Protocol.lean").is_file():
                devices.append(sub.name)
        return devices
    dev_dir = src_root / "LeanVirtio" / "Device"
    if not dev_dir.is_dir():
        return []
    devices = []
    for p in sorted(dev_dir.glob("*.lean")):
        stem = p.stem
        if stem in {"Common", "Bridged", "Proofs"} or stem.endswith("Bridged"):
            continue
        devices.append(stem)
    return devices


def _load_device_mutants(lean_root: Path) -> list[Any]:
    mut_path = lean_root / "tools" / "mutation" / "device.py"
    if not mut_path.is_file():
        return []
    spec = importlib.util.spec_from_file_location("_lv_s4_device_mutation", str(mut_path))
    if spec is None or spec.loader is None:
        return []
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    if hasattr(mod, "MUTANTS"):
        return list(mod.MUTANTS)
    return []


def check_device_symmetry(
    lean_root: Path,
    export_data: dict[str, Any],
    *,
    mutants: list[Any] | None = None,
) -> tuple[list[str], dict[str, Any]]:
    """Enforce Rule S4 (Per-Device Assurance Symmetry) across every concrete device."""
    errors: list[str] = []
    new_layout = _uses_new_layout(lean_root)
    devices = discover_concrete_devices(lean_root)
    if not devices:
        loc = "LeanVirtio/Spec/Device/" if new_layout else "LeanVirtio/Device/"
        return [f"S4: no concrete device modules discovered under `{loc}`"], {}

    src_root = _spec_src_root(lean_root)
    decls = export_data.get("declarations", [])
    by_name = {d["name"]: d for d in decls}

    # S4d: inspect the chain constructor itself, not unrelated fields or comments.
    chain = by_name.get("LeanVirtio.Device.DeviceEvent.chain", {})
    flags = {p["name"] for p in chain.get("params", []) if p.get("type") == "Bool"}
    if chain.get("kind") != "ctor" or not {"hasReadableDesc", "hasWritableDesc"} <= flags:
        errors.append(
            "S4d (ProtocolBoundaryAsymmetry): `DeviceEvent.chain` MUST expose both "
            "`hasReadableDesc : Bool` and `hasWritableDesc : Bool` to distinguish zero-length descriptors"
        )

    # Field liveness sees only onEvent. Check the constructor references at each dispatch site.
    transport_events = ("reset", "queueReset", "featuresLocked", "configWrite")
    for executor, events in (
        ("execDeviceProtocolChain", ("chain",)),
        ("stepPciDevice", transport_events),
        ("stepMmioDevice", transport_events),
    ):
        deps = by_name.get(f"LeanVirtio.Device.{executor}", {}).get("valueDeps", [])
        for event in events:
            if f"LeanVirtio.Device.DeviceEvent.{event}" not in deps:
                errors.append(f"S4d (MissingDeviceEvent): `{executor}` does not reference `DeviceEvent.{event}`")

    # Prepare user-authored theorem/witness dependency index from export.json for S4c.
    # Exclude Lean compiler-synthesized theorems (`.sizeOf_spec`, `.injEq`, `.eq_def`,
    # `.noConfusion*`, `.inj`, `isInternal`, or `lineStart is None` when present) so
    # auto-generated lemmas cannot mask an unverified inductive constructor.
    _auto_thm_suffixes = (
        ".rec", ".recOn", ".casesOn", ".below", ".brecOn", ".ibelow", ".binductionOn",
        ".noConfusion", ".noConfusionType", ".inj", ".injEq", ".sizeOf_spec", ".eq_def",
        ".ofNat_ctorIdx", ".ctorIdx", ".toCtorIdx",
    )
    _auto_thm_re = re.compile(r"\.(?:_?eq_\d+|match_\d+)$")
    thm_referenced: set[str] = set()
    for d in decls:
        if d.get("kind") != "thm":
            continue
        if d.get("isInternal"):
            continue
        dname = str(d.get("name", ""))
        if dname.endswith(_auto_thm_suffixes) or _auto_thm_re.search(dname):
            continue
        if "lineStart" in d and d.get("lineStart") is None:
            continue
        thm_referenced.update(d.get("typeDeps", ()))
        thm_referenced.update(d.get("valueDeps", ()))

    # Load mutants once for S4b.
    loaded_mutants = _load_device_mutants(lean_root) if mutants is None else mutants

    per_device_summary: dict[str, Any] = {}
    for dev in devices:
        dev_lower = dev.lower()
        # S4a: Required runtime/proof/witness modules.
        if new_layout:
            expected_files = [
                f"LeanVirtio/Spec/Device/{dev}/Runtime.lean",
                f"LeanVirtio/Proofs/Device/{dev}/Protocol.lean",
                f"LeanVirtio/Proofs/Device/{dev}/Runtime.lean",
            ]
            wit_candidates = [
                src_root / f"LeanVirtio/Proofs/Witnesses/Device/{dev}.lean",
            ]
            wit_label = f"LeanVirtio/Proofs/Witnesses/Device/{dev}.lean"
            dev_rel_prefixes = {
                f"LeanVirtio/Spec/Device/{dev}/Protocol.lean",
                f"LeanVirtio/Spec/Device/{dev}/Runtime.lean",
                f"LeanVirtio/Proofs/Device/{dev}/Protocol.lean",
                f"LeanVirtio/Proofs/Device/{dev}/Runtime.lean",
                f"LeanVirtio/Proofs/Witnesses/Device/{dev}.lean",
            }
            dev_target_mods = {
                f"{dev}.Protocol",
                f"{dev}.Runtime",
                dev,
                f"{dev}Bridged",
            }
            dev_mod = f"LeanVirtio.Spec.Device.{dev}.Protocol"
        else:
            expected_files = [
                f"LeanVirtio/Device/{dev}Bridged.lean",
                f"LeanVirtio/Device/Proofs/{dev}.lean",
                f"LeanVirtio/Device/Proofs/{dev}Bridged.lean",
            ]
            wit_candidates = [
                src_root / f"LeanVirtio/Device/Proofs/{dev}Witnesses.lean",
                src_root / "LeanVirtio/Device/Proofs/Witnesses.lean",
            ]
            wit_label = f"LeanVirtio/Device/Proofs/{dev}Witnesses.lean"
            dev_rel_prefixes = {
                f"LeanVirtio/Device/{dev}.lean",
                f"LeanVirtio/Device/{dev}Bridged.lean",
                f"LeanVirtio/Device/Proofs/{dev}.lean",
                f"LeanVirtio/Device/Proofs/{dev}Bridged.lean",
                f"LeanVirtio/Device/Proofs/{dev}Witnesses.lean",
            }
            dev_target_mods = {dev, f"{dev}Bridged"}
            dev_mod = f"LeanVirtio.Device.{dev}"

        for rel in expected_files:
            if not (src_root / rel).is_file():
                errors.append(f"S4a (MissingDeviceArtifact): device `{dev}` is missing `{rel}`")

        wit_files = [p for p in wit_candidates if p.is_file()]
        if not wit_files:
            errors.append(
                f"S4a (MissingDeviceArtifact): device `{dev}` is missing `{wit_label}`"
            )
        else:
            wit_text = "\n".join(_strip_lean_comments(p.read_text(encoding="utf-8")) for p in wit_files)
            if not re.search(rf"\btheorem\s+pos_{re.escape(dev_lower)}_", wit_text):
                errors.append(
                    f"S4a (MissingDeviceWitness): device `{dev}` has no `pos_{dev_lower}_*` positive witness"
                )
            if not re.search(rf"\btheorem\s+neg_{re.escape(dev_lower)}_", wit_text):
                errors.append(
                    f"S4a (MissingDeviceWitness): device `{dev}` has no `neg_{dev_lower}_*` negative witness"
                )

        # S4b: Mutation family symmetry (S*, P*, M* all non-zero for every concrete device).
        counts = {"S": 0, "P": 0, "M": 0}
        for m in loaded_mutants:
            mid = str(getattr(m, "mutant_id", getattr(m, "mid", "")))
            tmod = str(getattr(m, "target_module", ""))
            edits = getattr(m, "edits", ()) or ()
            edit_paths = {str(getattr(e, "rel_path", "")) for e in edits}
            rel_single = str(getattr(m, "rel_file", ""))
            if rel_single:
                edit_paths.add(rel_single)
            if tmod in dev_target_mods or bool(edit_paths & dev_rel_prefixes):
                prefix = mid[:1]
                if prefix in counts:
                    counts[prefix] += 1
        for fam in ("S", "P", "M"):
            if counts[fam] == 0:
                errors.append(
                    f"S4b (MutationAsymmetry): device `{dev}` has 0 `{fam}*` mutants in "
                    "`tools/mutation/device.py` (every concrete device MUST have S*, P*, and M* coverage)"
                )

        # S4c: Multi-constructor non-Prop inductive coverage in theorems/witnesses.
        induct_ctors: dict[str, list[str]] = {}
        for d in decls:
            if d.get("module") != dev_mod or d.get("kind") != "ctor":
                continue
            cname = str(d["name"])
            parent = cname.rsplit(".", 1)[0]
            pdecl = by_name.get(parent)
            if pdecl is None or pdecl.get("kind") != "induct":
                continue
            ptype = str(pdecl.get("ppType", ""))
            if ptype.rstrip().endswith("Prop"):
                continue
            induct_ctors.setdefault(parent, []).append(cname)

        uncovered_ctors: list[str] = []
        checked_ctors = 0
        for parent, cnames in sorted(induct_ctors.items()):
            # Single-constructor inductives are structures (already audited by S1/S2).
            if len(cnames) < 2:
                continue
            for cname in sorted(cnames):
                checked_ctors += 1
                if cname not in thm_referenced:
                    uncovered_ctors.append(cname)
                    errors.append(
                        f"S4c (UncoveredInductiveCtor): constructor `{cname}` of `{parent}` "
                        f"in `{dev_mod}` is never referenced in any theorem/witness in `export.json`"
                    )

        # S4e v2: Mandatory DeviceSpec + kernel-exact DeviceCertified theorem check (fail-closed).
        device_specs: list[str] = []
        certified_specs: set[str] = set()
        if new_layout:
            spec_mod_prefix = f"LeanVirtio.Spec.Device.{dev}."
            proof_mod_prefix = f"LeanVirtio.Proofs.Device.{dev}."
            standard_axioms = {"propext", "Classical.choice", "Quot.sound"}

            spec_binders = {
                str(d["name"]): d.get("binderCount")
                for d in decls
                if not d.get("isInternal")
                and str(d.get("module", "")).startswith(spec_mod_prefix)
                and d.get("kind") == "defn"
                and d.get("returnHeadConst") == "LeanVirtio.Device.DeviceSpec"
            }
            device_specs = sorted(spec_binders)
            if not device_specs:
                errors.append(
                    f"S4e (MissingDeviceSpec): device `{dev}` has no public `DeviceSpec` "
                    f"definition under `{spec_mod_prefix}*` in `export.json`"
                )
            else:
                for d in decls:
                    if d.get("isInternal"):
                        continue
                    if not str(d.get("module", "")).startswith(proof_mod_prefix):
                        continue
                    if d.get("kind") != "thm":
                        continue
                    if d.get("returnHeadConst") != "LeanVirtio.Device.DeviceCertified":
                        continue
                    if d.get("hasPropHypotheses", True):
                        continue
                    if d.get("binderCount") != 0:
                        continue
                    if d.get("usesNativeDecide", False):
                        continue
                    axioms = set(d.get("axioms") or ())
                    if "sorryAx" in axioms or not axioms.issubset(standard_axioms):
                        continue
                    # @DeviceCertified Cfg St spec contract: only the bare spec argument counts.
                    match d.get("returnHeadArgs"):
                        case [_, _, str(spec_name), _] if spec_binders.get(spec_name) == 0:
                            certified_specs.add(spec_name)
                for spec_name in device_specs:
                    if spec_binders[spec_name] != 0:
                        errors.append(
                            f"S4e (NonClosedDeviceSpec): `{spec_name}` must have zero binders; "
                            "a certificate for one instance cannot cover a family"
                        )
                    elif spec_name not in certified_specs:
                        errors.append(
                            f"S4e (MissingDeviceCertificate): `DeviceSpec` `{spec_name}` for "
                            f"device `{dev}` has no valid closed, axiom-clean `theorem ... : "
                            f"DeviceCertified {spec_name} _` under `{proof_mod_prefix}*`"
                        )

        per_device_summary[dev] = {
            "mutants": counts,
            "inductive_ctors_checked": checked_ctors,
            "inductive_ctors_uncovered": len(uncovered_ctors),
            "device_specs": device_specs,
            "device_specs_certified": sorted(certified_specs),
        }

    return errors, {"devices": per_device_summary}


def _load_requirements_merged(req_path: Path) -> dict[str, Any]:
    if req_path.is_file():
        return tomllib.loads(req_path.read_text(encoding="utf-8"))
    merged: dict[str, Any] = {"schema_version": 1, "requirements": [], "ambiguities": {}, "flows": []}
    for p in sorted(req_path.glob("*.toml")):
        if p.name == "spec_audit_allowlist.toml":
            continue
        doc = tomllib.loads(p.read_text(encoding="utf-8"))
        merged["requirements"].extend(doc.get("requirements", []))
        merged["ambiguities"].update(doc.get("ambiguities", {}))
        merged["flows"].extend(doc.get("flows", []))
    return merged


def _is_code_or_struct_unit(text: str) -> bool:
    stripped = text.strip()
    if stripped.startswith(("struct ", "enum ", "#define ", "le16 ", "le32 ", "le64 ", "u8 ", "u16 ", "u32 ")):
        return True
    if "{" in stripped and "}" in stripped and ";" in stripped:
        return True
    return False


def _is_neg_witness_name(decl_name: str) -> bool:
    short = decl_name.rsplit(".", 1)[-1]
    return short.startswith("neg_") or short.startswith("refute_")


def _decl_type_dep_closure(start: str, decls_by_name: dict[str, dict[str, Any]]) -> set[str]:
    """Closure starting strictly from the statement (`typeDeps`) of `start`.

    Does NOT traverse `start`'s proof term (`valueDeps`), preventing vacuous
    `True` theorems from smuggling unrelated symbol references inside proof terms.
    """
    visited: set[str] = {start}
    d0 = decls_by_name.get(start)
    if not d0:
        return visited
    stack = [dep for dep in (d0.get("typeDeps") or ()) if isinstance(dep, str)]
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited.add(cur)
        d = decls_by_name.get(cur)
        if not d:
            continue
        for dep in (*(d.get("typeDeps") or ()), *(d.get("valueDeps") or ())):
            if isinstance(dep, str) and dep not in visited:
                stack.append(dep)
    return visited


def check_temporal_flow_closure(
    sentences_doc: dict[str, Any],
    req_doc: dict[str, Any],
    export_data: dict[str, Any],
) -> tuple[list[str], dict[str, Any]]:
    """Enforce Rule S5 / R13: temporal/causal ordering sentences in `kind = "protocol"` flows
    must be backed by a requirement with negative witnesses, an ambiguity with a negative
    witness, or a verified `order_witness` on the flow alignment."""
    errors: list[str] = []
    sentences_by_id = {s["id"]: s for s in sentences_doc.get("sentences", [])}
    decls_by_name = {d["name"]: d for d in export_data.get("declarations", [])}

    # Index requirements with negative witnesses by sentence_id.
    sent_has_neg_req: set[str] = set()
    req_by_id = {r["id"]: r for r in req_doc.get("requirements", [])}
    for r in req_doc.get("requirements", []):
        neg_wits = [
            w for w in (r.get("negative_witnesses") or [])
            if isinstance(w, str) and w in decls_by_name and decls_by_name[w].get("kind") == "thm"
        ]
        if neg_wits:
            for sid in r.get("sentence_ids", []):
                sent_has_neg_req.add(sid)

    # Index ambiguities with negative witnesses by linked flow and linked requirement sentences.
    flow_has_amb_neg: dict[str, set[str]] = {}
    for amb_id, amb in (req_doc.get("ambiguities") or {}).items():
        amb_decls = [d for d in (amb.get("declarations") or []) if isinstance(d, str)]
        has_neg = any(
            _is_neg_witness_name(d) and d in decls_by_name and decls_by_name[d].get("kind") == "thm"
            for d in amb_decls
        )
        if not has_neg:
            continue
        for rid in amb.get("linked_requirements", []):
            r = req_by_id.get(rid)
            if r:
                for sid in r.get("sentence_ids", []):
                    sent_has_neg_req.add(sid)
        for fid in amb.get("linked_flows", []):
            flow_has_amb_neg.setdefault(fid, set()).add(amb_id)

    checked_units = 0
    covered_units = 0
    for fl in req_doc.get("flows", []):
        if fl.get("kind") != "protocol":
            continue
        fid = str(fl.get("id", "<unnamed>"))
        unaligned_ids = {
            u.get("sentence_id")
            for u in (fl.get("unaligned") or [])
            if isinstance(u, dict) and u.get("status") in {"narrative", "subsumed", "not-modelled"}
        }
        flow_decls = {d for d in (fl.get("declarations") or []) if isinstance(d, str) and d}
        align_order_wits: dict[str, list[str]] = {}
        for al in fl.get("alignments") or []:
            if not isinstance(al, dict):
                continue
            sid = str(al.get("sentence_id", ""))
            ow = al.get("order_witness")
            if ow is None:
                continue
            specific_targets: set[str] = set()
            for k in ("lean_target", "in_decl"):
                v = al.get(k)
                if isinstance(v, str) and v:
                    specific_targets.add(v)
            al_targets = specific_targets if specific_targets else set(flow_decls)
            wits = [ow] if isinstance(ow, str) else list(ow) if isinstance(ow, list) else []
            for w in wits:
                if not isinstance(w, str) or w not in decls_by_name:
                    errors.append(
                        f"S5/R13 (InvalidOrderWitness): flow `{fid}` sentence `{sid}` references unknown `order_witness` `{w}`"
                    )
                elif decls_by_name[w].get("kind") != "thm":
                    errors.append(
                        f"S5/R13 (InvalidOrderWitness): flow `{fid}` sentence `{sid}` `order_witness` `{w}` must be a `theorem`"
                    )
                elif not _is_neg_witness_name(w):
                    errors.append(
                        f"S5/R13 (InvalidOrderWitness): flow `{fid}` sentence `{sid}` `order_witness` `{w}` "
                        "must be a negative witness (`neg_*` / `refute_*`)"
                    )
                else:
                    if al_targets:
                        w_reach = _decl_type_dep_closure(w, decls_by_name)
                        if not (w_reach & al_targets):
                            errors.append(
                                f"S5/R13 (UnrelatedOrderWitness): flow `{fid}` sentence `{sid}` `order_witness` `{w}` "
                                f"statement closure does not reference alignment targets ({sorted(al_targets)[:4]})"
                            )
                            continue
                    align_order_wits.setdefault(sid, []).append(w)

        for sid in fl.get("sentence_ids", []):
            sobj = sentences_by_id.get(sid)
            if sobj is None or sid in unaligned_ids:
                continue
            text = str(sobj.get("text", ""))
            ctx = str(sobj.get("context", ""))
            if _is_code_or_struct_unit(text):
                continue
            has_temporal = bool(TEMPORAL_FLOW_RE.search(text))
            if not has_temporal and ctx and "Note:" not in ctx:
                has_temporal = bool(TEMPORAL_FLOW_RE.search(ctx))
            if not has_temporal:
                continue
            checked_units += 1
            if sid in sent_has_neg_req or bool(align_order_wits.get(sid)):
                covered_units += 1
            else:
                snippet = text if len(text) <= 120 else text[:117] + "..."
                errors.append(
                    f"S5/R13 (UnguardedTemporalFlow): protocol flow `{fid}` contains temporal/causal "
                    f"ordering sentence `{sid}` ({snippet!r}) with no covering requirement `negative_witnesses` "
                    "and no alignment `order_witness`"
                )

    return errors, {
        "temporal_flow_sentences_checked": checked_units,
        "temporal_flow_sentences_covered": covered_units,
    }


def run_structural_audit(
    *,
    lean_root: Path = LEAN_VIRTIO_DIR,
    export_path: Path = DEFAULT_EXPORT,
    allowlist_path: Path = DEFAULT_ALLOWLIST,
    sentences_path: Path = DEFAULT_SENTENCES,
    requirements_path: Path = DEFAULT_REQUIREMENTS,
) -> tuple[list[str], dict[str, Any]]:
    errors: list[str] = []
    if not export_path.is_file():
        return [f"Missing export.json at {export_path} (run `lake exe trace_export`)"], {}
    if not allowlist_path.is_file():
        return [f"Missing allowlist.toml at {allowlist_path}"], {}
    if not sentences_path.is_file():
        return [f"Missing sentences.json at {sentences_path}"], {}

    export_data = json.loads(export_path.read_text(encoding="utf-8"))
    allowlist_doc = tomllib.loads(allowlist_path.read_text(encoding="utf-8"))
    sentences_doc = json.loads(sentences_path.read_text(encoding="utf-8"))
    req_doc = _load_requirements_merged(requirements_path)
    oracle_corpus = _load_oracle_corpus(lean_root)

    e1, s1 = check_field_liveness(export_data, allowlist_doc, oracle_corpus)
    e4, s4 = check_device_symmetry(lean_root, export_data)
    e5, s5 = check_temporal_flow_closure(sentences_doc, req_doc, export_data)

    errors.extend(e1)
    errors.extend(e4)
    errors.extend(e5)
    return errors, {"field_liveness": s1, "device_symmetry": s4, "temporal_closure": s5}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="LeanVirtio structural anti-hole audit (Rules S1-S5).")
    parser.add_argument("--lean-root", type=Path, default=LEAN_VIRTIO_DIR)
    parser.add_argument("--export", type=Path, default=DEFAULT_EXPORT)
    parser.add_argument("--allowlist", type=Path, default=DEFAULT_ALLOWLIST)
    parser.add_argument("--sentences", type=Path, default=DEFAULT_SENTENCES)
    parser.add_argument("--requirements", type=Path, default=DEFAULT_REQUIREMENTS)
    parser.add_argument("--json", action="store_true", help="Emit JSON summary to stdout.")
    args = parser.parse_args(argv)

    errors, summary = run_structural_audit(
        lean_root=args.lean_root,
        export_path=args.export,
        allowlist_path=args.allowlist,
        sentences_path=args.sentences,
        requirements_path=args.requirements,
    )
    if args.json:
        print(json.dumps({"ok": not errors, "errors": errors, "summary": summary}, indent=2))
    else:
        fl = summary.get("field_liveness", {})
        tc = summary.get("temporal_closure", {})
        ds = summary.get("device_symmetry", {}).get("devices", {})
        print(
            f"spec_structure: fields={fl.get('fields_exec_semantic', 0)}/{fl.get('fields_total', 0)} execSemantic "
            f"(allowlisted={fl.get('allowlist_entries', 0)}), "
            f"devices={sorted(ds.keys())}, "
            f"temporal_flow_sentences={tc.get('temporal_flow_sentences_covered', 0)}/{tc.get('temporal_flow_sentences_checked', 0)}"
        )
        if errors:
            print(f"FAIL ({len(errors)} structural audit error(s)):", file=sys.stderr)
            for err in errors:
                print(f"  - {err}", file=sys.stderr)
            return 1
        print("OK: all structural anti-hole rules (S1-S5) passed.")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
