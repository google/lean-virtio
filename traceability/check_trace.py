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

"""Fail-closed OASIS VIRTIO 1.4 <-> LeanVirtio traceability verifier (Rules R1-R13).

Validates:
  R1 (Pin)          : Pinned OASIS files in third_party/virtio-spec/ match build/sentences.json.
  R2 (Exhaustive)   : 100% of required sentences (`required == true`) are classified
                      in traceability/ledgers/ with zero orphan IDs or unmapped tags.
  R3 (Roles)        : Every `formalized` / `implied` requirement has `definition`,
                      `refinement`, and `witness` declarations; every `interpretation`
                      requirement has an `interpretation` declaration. Outside RC11, each
                      authored public theorem is an explicit helper or has one obligation
                      binding and references its model in the statement.
  R4 (Conditions)   : Every feature-gated requirement reaches the corresponding
                      `@[oasis_condition]` projection in its kernel dependency graph.
  R5 (Hygiene)      : Every exported Lean declaration uses only standard Lean axioms
                      (`propext`, `Classical.choice`, `Quot.sound`) with zero
                      `native_decide`, `partial`, `unsafe`, `extern`, or `implemented_by`.
  R6 (Resolution)   : Every `§x.y...` section citation across Lean files, docstrings,
                      README, and traceability/ledgers/ resolves in the OASIS section table.
  R7 (Ambiguities)  : Bidirectional consistency between `[[requirements]]` and
                      `[ambiguities]` (`AMB-01`..`AMB-03`, `AMB-07`, etc.).
  R8 (Alignment)    : Every `[[requirements.alignments]]` entry resolves: the sentence
                      belongs to the requirement, an optional `oasis_span` occurs exactly
                      once, and the Lean target is either a bound declaration, a field
                      projection of a bound structure, or (with `in_decl`) an
                      elaborator-recorded usage (`.ilean`) inside a bound definition: one
                      usage line (picked by `line_text` if there are several), optionally
                      extended down to `end_line_text`, or all `all_usages = N` usage sites.
  R9 (Display)      : Layout-preserving `display_html` for table/code units round-trips
                      to the pinned sentence text via `oasis_tex.plain_text`.
  R10 (Glossary)    : Every `[[glossary]]` entry names an exported Lean declaration and a
                      term that occurs in the pinned OASIS text.
  R11 (Flows)       : Every `[[flows]]` protocol/algorithm walkthrough resolves valid
                      `sentence_ids`, operational `declarations`, `theorems` / `witnesses` /
                      `defects`, `related_requirements`, and step-level `[[flows.alignments]]`
                      with explicit `perspective` tags and optional `status`,
                      `[[flows.unaligned]]` reasons, and `[[flows.state_map]]` OASIS-term <->
                      Lean-symbol pairs.
  R12 (Coverage)    : Every unit in a flow's `sentence_ids` is aligned, is a sentence of a
                      normative requirement, or carries a `[[flows.unaligned]]` reason.
  R13 (Temporal)    : Temporal/causal flow-ordering closure over sequential protocol steps
                      in `[[flows]]` (enforced via `spec_structure.check_temporal_flow_closure`).

Emits `build/trace.json` and optionally writes/checks deterministic Markdown
traceability tables (`--write-docs` / `--check-docs`).
"""

from __future__ import annotations

import argparse
import contextvars
import functools
import json
import re
import sys
import tomllib
from pathlib import Path
from typing import Any

TRACEABILITY_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TRACEABILITY_DIR.parent
TOOLS_LINT_DIR = LEAN_VIRTIO_DIR / "tools" / "lint"
for _p in (TRACEABILITY_DIR, TOOLS_LINT_DIR):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import oasis_tex  # noqa: E402
import spec_structure  # noqa: E402

BUILD_DIR = LEAN_VIRTIO_DIR / "build"
SPEC_DIR = LEAN_VIRTIO_DIR

DEFAULT_OASIS_DIR = LEAN_VIRTIO_DIR / "third_party" / "virtio-spec"
DEFAULT_SENTENCES = BUILD_DIR / "sentences.json"
DEFAULT_REQUIREMENTS = TRACEABILITY_DIR / "ledgers"
DEFAULT_EXPORT = BUILD_DIR / "export.json"
DEFAULT_TRACE_OUT = BUILD_DIR / "trace.json"


def _spec_src_root(lean_root: Path) -> Path:
    spec_dir = lean_root / "spec"
    return spec_dir if spec_dir.is_dir() else lean_root

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
DEFINITION_ROLES = frozenset({"definition", "decision", "interpretation", "ambiguity"})
THEOREM_ROLES = frozenset({"obligation", "refinement", "witness"})
VALID_ACTORS = frozenset({"driver", "device", "invariant"})
VALID_MODALITIES = frozenset({"must", "must_not", "should", "should_not", "may", "descriptive"})
VALID_DISPOSITIONS = frozenset({"formalized", "implied", "interpretation", "gap", "out-of-scope"})
IN_SCOPE_DISPOSITIONS = frozenset({"formalized", "implied", "interpretation"})
NORMATIVE_WITNESS_MODALITIES = frozenset({"must", "must_not"})
RECOMMENDED_WITNESS_MODALITIES = frozenset({"should", "should_not"})
SHARED_SENTENCE_DISP_ORDER = ("gap", "interpretation", "implied", "formalized", "out-of-scope")
WRITE_PROHIBITION_REQS = frozenset(
    {
        "split.desc.no_write_readable",
        "split.desc.no_write_desc_table",
        "packed.desc.no_write_readable",
    }
)
WRITE_FRAME_PRIMITIVES = frozenset({"LeanVirtio.writeByte", "LeanVirtio.Strong.writeBytes"})
GENERIC_CLOSURE_TYPES = frozenset(
    {
        # Virtqueue core containers
        "LeanVirtio.VqConfig",
        "LeanVirtio.VqFeatures",
        "LeanVirtio.RamLayout",
        "LeanVirtio.Addr",
        "LeanVirtio.GuestRange",
        # Transport layer containers & config/state structs
        "LeanVirtio.Transport.TransportKind",
        "LeanVirtio.Transport.LifecycleConfig",
        "LeanVirtio.Transport.LifecycleState",
        "LeanVirtio.Transport.ConfigSpaceState",
        "LeanVirtio.Transport.QueueSlotConfig",
        "LeanVirtio.Transport.ActiveQueueRuntime",
        "LeanVirtio.Transport.PciDeviceConfig",
        "LeanVirtio.Transport.PciState",
        "LeanVirtio.Transport.MmioDeviceConfig",
        "LeanVirtio.Transport.MmioState",
        "LeanVirtio.Transport.PciBridgedState",
        "LeanVirtio.Transport.MmioBridgedState",
        # Device layer containers & config/state structs (§5.3 Console, §5.4 Entropy)
        "LeanVirtio.Device.DeviceProfile",
        "LeanVirtio.Device.DeviceProtocol",
        "LeanVirtio.Device.ConsoleConfigSpace",
        "LeanVirtio.Device.ConsoleControlHeader",
        "LeanVirtio.Device.ConsoleControlEvent",
        "LeanVirtio.Device.ConsoleControlMsg",
        "LeanVirtio.Device.ConsolePolicy",
        "LeanVirtio.Device.ConsolePortState",
        "LeanVirtio.Device.ConsoleConfig",
        "LeanVirtio.Device.ConsoleState",
        "LeanVirtio.Device.ConsolePciState",
        "LeanVirtio.Device.ConsoleMmioState",
        "LeanVirtio.Device.EntropyReadablePolicy",
        "LeanVirtio.Device.EntropyZeroCapPolicy",
        "LeanVirtio.Device.EntropyPolicy",
        "LeanVirtio.Device.EntropyConfig",
        "LeanVirtio.Device.EntropyState",
        "LeanVirtio.Device.EntropyPciState",
        "LeanVirtio.Device.EntropyMmioState",
        "LeanVirtio.Device.EntropyRequestError",
        "LeanVirtio.Device.EntropyExplicitExecResult",
        "LeanVirtio.Device.EntropyExplicitFillOutcome",
    }
)
VIRTQUEUE_DOMAINS = ("split", "packed")
TRANSPORT_DOMAINS = ("lifecycle", "config", "bridge", "pci", "mmio")
DEVICE_DOMAINS = ("console", "entropy")
CANONICAL_DOMAINS = VIRTQUEUE_DOMAINS + TRANSPORT_DOMAINS + DEVICE_DOMAINS
DOMAIN_TO_LAYER: dict[str, str] = {
    **{d: "virtqueue" for d in VIRTQUEUE_DOMAINS},
    **{d: "transport" for d in TRANSPORT_DOMAINS},
    **{d: "device" for d in DEVICE_DOMAINS},
}
VALID_FLOW_PREFIXES = tuple(f"{d}.flow." for d in CANONICAL_DOMAINS)
WITNESS_NEG_TOKENS = (
    "Except.error",
    ".faultTriggered",
    "¬",
    ".rejected",
    ".featuresRejected",
    ".featuresOkRejected",
    ".blockedNotOperational",
    ".invalidQueueOrMode",
    ".invalidMagic",
    ".unsupportedVersion",
    ".placeholderAbortNoError",
    ".rejectedFeatureNotOffered",
    ".rejectedBadAccess",
)
WITNESS_NEG_BOOL_RE = re.compile(r"(?:Check|Valid|WF|WrittenOk)\b[^∧;]*(?<!:)=\s*false")
WITNESS_NEG_OPT_RE = re.compile(
    r"(?:readConfigU64Snapshot|readConfigSnapshotLoop|resolvePciNotifyTargetQueue)\b[^∧;]*(?<!:)=\s*none\b"
)
WITNESS_POS_TOKENS = (
    ".isOk = true",
    "Except.ok (some",
    "Except.ok (LeanVirtio.Transport.DecodedNotifyData.",
    "LifecycleOutcome.ok",
    "PciStepOutcome.ok",
    "MmioStepOutcome.ok",
    "StatusWriteResult.advanced",
    "MmioProbeOutcome.validDevice",
)
WITNESS_POS_BOOL_RE = re.compile(r"(?:Check|Valid|WF|WrittenOk)\b[^∧;]*(?<!:)=\s*true")
WITNESS_POS_OPT_RE = re.compile(
    r"(?:readConfigU64Snapshot|readConfigSnapshotLoop|resolvePciNotifyTargetQueue)\b[^∧;]*(?<!:)=\s*some\b"
)
ALL_ROLES = ("definition", "decision", "obligation", "refinement", "witness", "interpretation", "ambiguity")
SECTION_RE = re.compile(r"§\d+(?:\.\d+)*")


def _classify_domain_and_layer(item_id: str) -> tuple[str, str]:
    """Return `(domain, layer)` derived from a requirement or flow ID prefix (`<domain>.<slug>`)."""
    prefix, sep, _ = item_id.partition(".")
    if sep and prefix in DOMAIN_TO_LAYER:
        return prefix, DOMAIN_TO_LAYER[prefix]
    if sep and prefix:
        return prefix, "other"
    return "other", "other"


def _is_valid_oasis_section(
    sec_ref: str,
    valid_section_labels: set[str],
    full_valid_sections: set[str] | frozenset[str],
) -> bool:
    """Validate an OASIS section citation (`§2.7`/`§2.8` strictly against pinned Virtqueue labels;
    all other sections against the full OASIS section table)."""
    if sec_ref.startswith(("§2.7", "§2.8")):
        return sec_ref in valid_section_labels
    return sec_ref in full_valid_sections


def _check_readme_section_refs(
    readme_path: Path,
    valid_section_labels: set[str],
    full_valid_sections: set[str] | frozenset[str],
    errors: list[str],
) -> None:
    if not readme_path.is_file():
        return
    for lineno, line in enumerate(readme_path.read_text(encoding="utf-8").splitlines(), start=1):
        for sec_ref in SECTION_RE.findall(line):
            if not _is_valid_oasis_section(sec_ref, valid_section_labels, full_valid_sections):
                errors.append(
                    f"R6 (Section): README.md:{lineno} cites non-existent OASIS section `{sec_ref}`"
                )


def _check_witness_polarity(
    rid: str,
    pos_wit: list[str],
    neg_wit: list[str],
    by_name: dict[str, dict[str, Any]],
    errors: list[str],
) -> None:
    """Rule R3b witness polarity check across Virtqueue and Transport acceptance/rejection shapes."""
    for wname in pos_wit:
        w_pp = by_name[wname].get("ppType") or ""
        if (
            any(tok in w_pp for tok in WITNESS_NEG_TOKENS)
            or WITNESS_NEG_BOOL_RE.search(w_pp)
            or WITNESS_NEG_OPT_RE.search(w_pp)
        ):
            errors.append(
                f"R3 (WitnessPolarity): `{rid}` `positive_witnesses` `{wname}` contains negative/rejection assertion in statement"
            )
    for wname in neg_wit:
        w_pp = by_name[wname].get("ppType") or ""
        if (
            any(tok in w_pp for tok in WITNESS_POS_TOKENS)
            or WITNESS_POS_BOOL_RE.search(w_pp)
            or WITNESS_POS_OPT_RE.search(w_pp)
        ):
            errors.append(
                f"R3 (WitnessPolarity): `{rid}` `negative_witnesses` `{wname}` contains positive-acceptance assertion in statement"
            )


def _module_to_rel_path(module_name: str) -> str:
    return module_name.replace(".", "/") + ".lean"


def _is_transport_module(module_name: str) -> bool:
    return (
        module_name in {
            "LeanVirtio",
            "LeanVirtio.Spec",
            "LeanVirtio.Spec.Features",
            "LeanVirtio.Spec.Transport",
            "LeanVirtio.Proofs",
            "LeanVirtio.Proofs.Lifecycle",
            "LeanVirtio.Proofs.Transport",
            "LeanVirtio.Proofs.Witnesses.Transport",
            "LeanVirtio.Ambiguities",
            "LeanVirtio.Ambiguities.Transport",
            "LeanVirtio.Transport",
        }
        or module_name.startswith((
            "LeanVirtio.Spec.Lifecycle.",
            "LeanVirtio.Spec.Transport.",
            "LeanVirtio.Proofs.Transport.",
            "LeanVirtio.Transport.",
        ))
    )


def _is_transport_source(rel_path: str) -> bool:
    return (
        rel_path in {
            "LeanVirtio.lean",
            "LeanVirtio/Spec.lean",
            "LeanVirtio/Spec/Features.lean",
            "LeanVirtio/Spec/Transport.lean",
            "LeanVirtio/Proofs.lean",
            "LeanVirtio/Proofs/Lifecycle.lean",
            "LeanVirtio/Proofs/Transport.lean",
            "LeanVirtio/Proofs/Witnesses/Transport.lean",
            "LeanVirtio/Ambiguities.lean",
            "LeanVirtio/Ambiguities/Transport.lean",
            "LeanVirtio/Transport.lean",
        }
        or rel_path.startswith((
            "LeanVirtio/Spec/Lifecycle/",
            "LeanVirtio/Spec/Transport/",
            "LeanVirtio/Proofs/Transport/",
            "LeanVirtio/Oracle/Transport/",
            "LeanVirtio/Transport/",
            "Oracle/Transport/",
        ))
    )


def _is_device_module(module_name: str) -> bool:
    return (
        module_name in {
            "LeanVirtio.Spec.Device",
            "LeanVirtio.Proofs.Device",
            "LeanVirtio.Ambiguities.Console",
            "LeanVirtio.Ambiguities.Entropy",
            "LeanVirtio.Device",
        }
        or module_name.startswith((
            "LeanVirtio.Spec.Device.",
            "LeanVirtio.Proofs.Device.",
            "LeanVirtio.Proofs.Witnesses.Device.",
            "LeanVirtio.Device.",
        ))
    )


def _is_device_source(rel_path: str) -> bool:
    return (
        rel_path in {
            "LeanVirtio/Spec/Device.lean",
            "LeanVirtio/Proofs/Device.lean",
            "LeanVirtio/Ambiguities/Console.lean",
            "LeanVirtio/Ambiguities/Entropy.lean",
            "LeanVirtio/Device.lean",
        }
        or rel_path.startswith((
            "LeanVirtio/Spec/Device/",
            "LeanVirtio/Proofs/Device/",
            "LeanVirtio/Proofs/Witnesses/Device/",
            "LeanVirtio/Oracle/Device/",
            "LeanVirtio/Device/",
            "Oracle/Device/",
        ))
    )


SPEC_UMBRELLA_MODULES = frozenset({
    "LeanVirtio.Spec",
    "LeanVirtio.Spec.Virtqueue",
    "LeanVirtio.Spec.Transport",
    "LeanVirtio.Spec.Device",
})


def _is_spec_module(module_name: str) -> bool:
    """Return True for compiled specification leaf modules that must carry at least one
    `@[oasis]` or `@[oasis_condition]` tag (Rule R2 OASIS Purity)."""
    if module_name.startswith("LeanVirtio.Spec."):
        return module_name not in SPEC_UMBRELLA_MODULES
    parts = module_name.split(".")
    if len(parts) < 3 or parts[0] != "LeanVirtio":
        return False
    if module_name in {"LeanVirtio.Core.Attr", "LeanVirtio.Trace.Attr"}:
        return False
    if parts[1] in {"Proofs", "Ambiguities", "RC11", "Trace", "Oracle", "Tools"}:
        return False
    if module_name == "LeanVirtio.Memory.RC11" or module_name.startswith("LeanVirtio.Memory.RC11."):
        return False
    if any(p in {"Proofs", "Ambiguities"} for p in parts[2:]):
        return False
    return True


def load_requirements_doc(path: Path) -> dict[str, Any]:
    """Load requirements ledger from either a single `.toml` file or a directory of `*.toml` files."""
    if path.is_file():
        return tomllib.loads(path.read_text(encoding="utf-8"))
    if not path.is_dir():
        raise FileNotFoundError(f"missing requirements ledger: {path}")
    toml_files = sorted(
        tf for tf in path.rglob("*.toml") if tf.name != "spec_audit_allowlist.toml"
    )
    if not toml_files:
        raise FileNotFoundError(f"no requirements `.toml` files found under: {path}")
    merged: dict[str, Any] = {
        "schema_version": None,
        "requirements": [],
        "ambiguities": {},
        "glossary": [],
        "flows": [],
    }
    for tf in toml_files:
        doc = tomllib.loads(tf.read_text(encoding="utf-8"))
        sv = doc.get("schema_version")
        if sv != 1:
            raise ValueError(f"{tf}: schema_version must be 1, got {sv!r}")
        merged["schema_version"] = sv
        merged["requirements"].extend(doc.get("requirements") or [])
        merged["glossary"].extend(doc.get("glossary") or [])
        merged["flows"].extend(doc.get("flows") or [])
        for amb_id, amb_val in (doc.get("ambiguities") or {}).items():
            if amb_id in merged["ambiguities"]:
                raise ValueError(f"duplicate ambiguity `{amb_id}` across requirements files ({tf})")
            merged["ambiguities"][amb_id] = amb_val
    return merged


@functools.lru_cache(maxsize=128)
def _read_lines_cached(path_str: str, mtime_ns: int, size: int) -> tuple[str, ...]:
    del mtime_ns, size
    return tuple(Path(path_str).read_text(encoding="utf-8").splitlines())


_ACTIVE_FILE_LINES: contextvars.ContextVar[dict[Path, tuple[str, ...]] | None] = contextvars.ContextVar(
    "_ACTIVE_FILE_LINES", default=None
)
_ACTIVE_CLOSURE_CACHE: contextvars.ContextVar[
    tuple[dict[str, dict[str, Any]], dict[str, frozenset[str]]] | None
] = contextvars.ContextVar("_ACTIVE_CLOSURE_CACHE", default=None)


def _get_file_lines(fpath: Path) -> tuple[str, ...]:
    local_cache = _ACTIVE_FILE_LINES.get()
    if local_cache is not None:
        hit = local_cache.get(fpath)
        if hit is not None:
            return hit
    res: tuple[str, ...] = ()
    if fpath.is_file():
        st = fpath.stat()
        res = _read_lines_cached(str(fpath.resolve()), st.st_mtime_ns, st.st_size)
    if local_cache is not None:
        local_cache[fpath] = res
    return res


@functools.lru_cache(maxsize=16)
def _load_json_cached(path_str: str, mtime_ns: int, size: int) -> dict[str, Any]:
    del mtime_ns, size
    return json.loads(Path(path_str).read_text(encoding="utf-8"))


@functools.lru_cache(maxsize=16)
def _closure_cache_for_export(path_str: str, mtime_ns: int, size: int) -> dict[str, frozenset[str]]:
    """Per-export-snapshot single-root reachability cache (invalidated when path/mtime/size changes)."""
    del path_str, mtime_ns, size
    return {}


def _load_json_file(fpath: Path) -> dict[str, Any]:
    """Return a cached read-only parsed JSON dict keyed by `(path, mtime_ns, size)`."""
    st = fpath.stat()
    return _load_json_cached(str(fpath.resolve()), st.st_mtime_ns, st.st_size)


def _dir_files_sig(dpath: Path, glob_pat: str = "*") -> tuple[tuple[str, int, int], ...]:
    if not dpath.is_dir():
        return ()
    out: list[tuple[str, int, int]] = []
    for p in sorted(dpath.glob(glob_pat)):
        if p.is_file():
            st = p.stat()
            out.append((str(p.resolve()), st.st_mtime_ns, st.st_size))
    return tuple(out)


@functools.lru_cache(maxsize=8)
def _extract_sentences_cached(oasis_dir_str: str, sig: tuple[tuple[str, int, int], ...]) -> dict[str, Any]:
    del sig
    return oasis_tex.extract_sentences_payload(Path(oasis_dir_str))


_TEX_SECTION_CMD_RE = re.compile(
    r"\\(?:(chapter|section|subsection|subsubsection|paragraph|subparagraph)(\*?)\{"
    r"|(drivernormative|devicenormative|conformance)\{\\(section|subsection|subsubsection|paragraph|subparagraph)\}"
    r"|input\{([^}]+)\})"
)
_TEX_LEVELS = {
    "chapter": 0,
    "section": 1,
    "subsection": 2,
    "subsubsection": 3,
    "paragraph": 4,
    "subparagraph": 5,
}


@functools.lru_cache(maxsize=8)
def _extract_oasis_full_sections_cached(
    oasis_dir_str: str,
    sig: tuple[tuple[str, int, int], ...],
) -> frozenset[str]:
    del sig
    oasis_dir = Path(oasis_dir_str)
    if not (oasis_dir / "content.tex").is_file():
        return frozenset()
    has_intro = (oasis_dir / "introduction.tex").is_file()
    nums = [0, 0, 0, 0, 0, 0] if has_intro else [1, 0, 0, 0, 0, 0]
    labels: set[str] = set()
    visited: set[str] = set()

    def _walk(fname: str) -> None:
        rel = fname if fname.endswith(".tex") else f"{fname}.tex"
        if rel in visited:
            return
        visited.add(rel)
        p = oasis_dir / rel
        if not p.is_file():
            return
        txt = re.sub(r"(?<!\\)%.*", "", p.read_text(encoding="utf-8", errors="ignore"))
        for m in _TEX_SECTION_CMD_RE.finditer(txt):
            inp = m.group(5)
            if inp:
                _walk(inp.strip())
                continue
            if m.group(2) == "*":
                continue
            lvl_name = m.group(1) or m.group(4)
            lvl = _TEX_LEVELS[lvl_name]
            nums[lvl] += 1
            for k in range(lvl + 1, len(nums)):
                nums[k] = 0
            labels.add("§" + ".".join(str(nums[k]) for k in range(lvl + 1)))

    if has_intro:
        _walk("introduction.tex")
    _walk("content.tex")
    if (oasis_dir / "conformance.tex").is_file():
        _walk("conformance.tex")
    return frozenset(labels)


def _extract_oasis_full_sections(oasis_dir: Path) -> frozenset[str]:
    return _extract_oasis_full_sections_cached(str(oasis_dir.resolve()), _dir_files_sig(oasis_dir))


def _extract_sentences(oasis_dir: Path) -> dict[str, Any]:
    return _extract_sentences_cached(str(oasis_dir.resolve()), _dir_files_sig(oasis_dir))


@functools.lru_cache(maxsize=8)
def _extract_rich_display_cached(oasis_dir_str: str, sig: tuple[tuple[str, int, int], ...]) -> dict[str, str]:
    del sig
    return oasis_tex.extract_rich_display_map(Path(oasis_dir_str))


def _extract_rich_display(oasis_dir: Path) -> dict[str, str]:
    return dict(_extract_rich_display_cached(str(oasis_dir.resolve()), _dir_files_sig(oasis_dir)))


@functools.lru_cache(maxsize=4)
def _extract_list_ordinals_cached(oasis_dir_str: str, sig: tuple[tuple[str, int, int], ...]) -> dict[str, list[str]]:
    del sig
    return oasis_tex.extract_list_ordinals(Path(oasis_dir_str))


def _extract_list_ordinals(oasis_dir: Path) -> dict[str, list[str]]:
    return _extract_list_ordinals_cached(str(oasis_dir.resolve()), _dir_files_sig(oasis_dir))


@functools.lru_cache(maxsize=8)
def _scan_lean_source_section_refs_cached(
    lean_root_str: str,
    src_sig: tuple[tuple[str, int, int], ...],
) -> tuple[tuple[str, int, str], ...]:
    lean_root = Path(lean_root_str)
    src_root = _spec_src_root(lean_root)
    refs: list[tuple[str, int, str]] = []
    for path_str, _, _ in src_sig:
        p = Path(path_str)
        rel_p = p.relative_to(src_root).as_posix()
        for lineno, line in enumerate(_get_file_lines(p), start=1):
            for sec_ref in SECTION_RE.findall(line):
                refs.append((rel_p, lineno, sec_ref))
    return tuple(refs)


def _scan_lean_source_section_refs(lean_root: Path) -> tuple[tuple[str, int, str], ...]:
    src_root = _spec_src_root(lean_root)
    lean_sources: list[Path] = sorted(src_root.glob("*.lean"))
    for sub in ("LeanVirtio", "Oracle", "Tooling"):
        sub_dir = src_root / sub
        if sub_dir.is_dir():
            lean_sources.extend(sorted(sub_dir.rglob("*.lean")))
    src_sig = tuple((str(p.resolve()), st.st_mtime_ns, st.st_size) for p in lean_sources for st in (p.stat(),))
    return _scan_lean_source_section_refs_cached(str(lean_root.resolve()), src_sig)


def _extract_snippet(lean_root: Path, module_name: str, line_start: int | None, line_end: int | None) -> str:
    if line_start is None or line_end is None or line_start < 1 or line_end < line_start:
        return ""
    lines = _get_file_lines(_spec_src_root(lean_root) / _module_to_rel_path(module_name))
    if not lines:
        return ""
    start_idx = max(0, line_start - 1)
    end_idx = min(len(lines), line_end)
    return "\n".join(lines[start_idx:end_idx])


def _single_reachable_closure(
    root: str, by_name: dict[str, dict[str, Any]], cache: dict[str, frozenset[str]]
) -> frozenset[str]:
    hit = cache.get(root)
    if hit is not None:
        return hit
    if root not in by_name:
        return frozenset()
    visited: set[str] = set()
    stack = [root]
    while stack:
        nm = stack.pop()
        if nm in visited or nm not in by_name:
            continue
        sub = cache.get(nm)
        if sub is not None:
            visited.update(sub)
            continue
        visited.add(nm)
        d = by_name[nm]
        for dep in d.get("typeDeps", ()):
            if dep not in visited:
                stack.append(dep)
        if d.get("kind") != "thm":
            for dep in d.get("valueDeps", ()):
                if dep not in visited:
                    stack.append(dep)
    res = frozenset(visited)
    cache[root] = res
    return res


def _reachable_closure(roots: list[str], by_name: dict[str, dict[str, Any]]) -> set[str]:
    active = _ACTIVE_CLOSURE_CACHE.get()
    if active is not None and active[0] is by_name:
        cache = active[1]
        visited: set[str] = set()
        for r in roots:
            if r not in visited:
                visited.update(_single_reachable_closure(r, by_name, cache))
        return visited

    visited = set()
    stack = list(roots)
    while stack:
        nm = stack.pop()
        if nm in visited or nm not in by_name:
            continue
        visited.add(nm)
        d = by_name[nm]
        for dep in d.get("typeDeps", ()):
            if dep not in visited:
                stack.append(dep)
        if d.get("kind") != "thm":
            for dep in d.get("valueDeps", ()):
                if dep not in visited:
                    stack.append(dep)
    return visited


# ---------------------------------------------------------------------------
# Viewer enrichment helpers (schema_version 2): `.ilean` references, symbol
# index, sentence alignments (R8), rich display parity (R9), glossary (R10).
# ---------------------------------------------------------------------------

ILEAN_VERSION = 5
ENRICH_FIELDS = (
    ("ppTypeShort", "pp_type_short"),
    ("params", "params"),
    ("conclusion", "conclusion"),
    ("conclusionTokens", "conclusion_tokens"),
    ("conclusion_tokens", "conclusion_tokens"),
    ("shape", "shape"),
    ("shapeKind", "shape_kind"),
    ("shape_kind", "shape_kind"),
    ("iffHeads", "iff_heads"),
    ("ppTypeTokens", "pp_type_tokens"),
    ("literal", "literal"),
    ("literalFields", "literal_fields"),
    ("instances", "instances"),
    ("haveBindings", "have_bindings"),
    ("eqRows", "eq_rows"),
    ("traceSteps", "trace_steps"),
    ("traceRuns", "trace_runs"),
    ("trace_runs", "trace_runs"),
)
VALID_POLARITIES = frozenset({"direct", "violation-negated", "rejection-branch", "positive-guard"})
INVERTED_POLARITIES = frozenset({"violation-negated", "positive-guard"})
VALID_FLOW_ACTORS = frozenset({"driver", "device", "coupled"})
VALID_FLOW_KINDS = frozenset({"protocol", "algorithm"})
VALID_FLOW_PERSPECTIVES = frozenset(
    {
        "driver-step",
        "device-step",
        "coupled-step",
        "predicate",
        "data-layout",
    }
)
ALLOWED_FLOW_KEYS = frozenset(
    {
        "id",
        "title",
        "actor",
        "kind",
        "sentence_ids",
        "summary",
        "declarations",
        "theorems",
        "witnesses",
        "defects",
        "related_requirements",
        "related_flows",
        "alignments",
        "unaligned",
        "state_map",
    }
)
ALLOWED_ALIGNMENT_KEYS = frozenset(
    {
        "sentence_id",
        "oasis_span",
        "lean_target",
        "in_decl",
        "line_text",
        "end_line_text",
        "all_usages",
        "polarity",
        "perspective",
        "status",
        "note",
        "order_witness",
    }
)
# `[[flows.alignments]].status`: `direct` (default) or `abstracted` (the Lean model realises the
# step in a deliberately different shape; a `note` saying how is mandatory).
VALID_ALIGNMENT_STATUSES = frozenset({"direct", "abstracted"})
# `[[flows.unaligned]].status`: why a walkthrough unit has no Lean counterpart of its own.
VALID_UNALIGNED_STATUSES = frozenset({"not-modelled", "narrative", "subsumed"})
ALLOWED_UNALIGNED_KEYS = frozenset({"sentence_id", "status", "by", "note"})
ALLOWED_STATE_MAP_KEYS = frozenset({"oasis_term", "lean", "note"})
STRUCTURE_CHILD_KINDS = frozenset({"defn", "thm", "ctor"})
AUTO_CHILD_SUFFIXES = (".rec", ".recOn", ".casesOn", ".noConfusion", ".noConfusionType", ".below", ".brecOn", ".binductionOn", ".ibelow")


def _utf16_to_codepoint(line: str, col16: int) -> int:
    """Convert an LSP (UTF-16 code unit) column into a code-point column."""
    if line.isascii():
        return col16 if col16 <= len(line) else len(line)
    units = 0
    for i, ch in enumerate(line):
        if units >= col16:
            return i
        units += 2 if ord(ch) > 0xFFFF else 1
    return len(line)


@functools.lru_cache(maxsize=8)
def _load_ilean_refs_cached(
    lean_root_str: str,
    ilean_sig: tuple[tuple[str, int, int], ...],
    src_sig: tuple[tuple[str, int, int], ...],
    active_modules: frozenset[str] | None = None,
) -> tuple[list[str], dict[str, list[dict[str, Any]]]]:
    del src_sig
    lean_root = Path(lean_root_str)
    src_root = _spec_src_root(lean_root)
    errors: list[str] = []
    usages: dict[str, list[dict[str, Any]]] = {}
    for path_str, _, _ in ilean_sig:
        path = Path(path_str)
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except Exception as exc:  # noqa: BLE001
            errors.append(f"R8 (Alignment): cannot parse {path}: {exc}")
            continue
        if data.get("version") != ILEAN_VERSION:
            errors.append(
                f"R8 (Alignment): {path.name} has .ilean version {data.get('version')!r}, expected {ILEAN_VERSION}"
            )
            continue
        module = str(data.get("module", ""))
        if module.split(".")[0] != "LeanVirtio":
            continue
        if active_modules is not None and module not in active_modules:
            continue
        src_path = src_root / _module_to_rel_path(module)
        if not src_path.is_file():
            continue
        src_lines = _get_file_lines(src_path)
        for key, info in data.get("references", {}).items():
            const: str | None = None
            if key.startswith("{"):
                try:
                    kobj = json.loads(key)
                except Exception:  # noqa: BLE001
                    kobj = {}
                c = kobj.get("c") if isinstance(kobj, dict) else None
                if isinstance(c, dict):
                    const = c.get("n")
            elif key.startswith("c:"):
                const = key[2:]
            if not const:
                continue
            for u in info.get("usages", []):
                if not isinstance(u, list) or len(u) < 4:
                    continue
                l0, c0, l1, c1 = int(u[0]), int(u[1]), int(u[2]), int(u[3])
                parent = str(u[4]) if len(u) >= 5 else ""
                line_text = src_lines[l0] if 0 <= l0 < len(src_lines) else ""
                end_text = src_lines[l1] if 0 <= l1 < len(src_lines) else ""
                usages.setdefault(const, []).append(
                    {
                        "module": module,
                        "line": l0 + 1,
                        "col": _utf16_to_codepoint(line_text, c0),
                        "end_line": l1 + 1,
                        "end_col": _utf16_to_codepoint(end_text, c1),
                        "parent": parent,
                    }
                )
    for lst in usages.values():
        lst.sort(key=lambda u: (u["module"], u["line"], u["col"]))
    return errors, usages


def _load_ilean_refs(
    lean_root: Path,
    active_modules: frozenset[str] | None = None,
) -> tuple[list[str], dict[str, list[dict[str, Any]]]]:
    """Load `.ilean` reference tables written by `lake build`.

    Skips orphaned `.ilean` artifacts left behind under `.lake/build/lib/lean` after
    `.lean` modules are moved, renamed, or deleted (missing `.lean` source file, or
    outside `active_modules` when supplied).

    Returns (errors, usages) with usages[const] = [{module, line, col, end_line, end_col, parent}]
    where `line`/`end_line` are 1-based file lines and columns are 0-based code points.
    """
    ilean_root = lean_root / ".lake" / "build" / "lib" / "lean"
    src_root = _spec_src_root(lean_root)
    all_files = sorted(p for p in ilean_root.rglob("*.ilean")) if ilean_root.is_dir() else []
    files: list[Path] = []
    for p in all_files:
        rel_mod = p.relative_to(ilean_root).with_suffix("")
        mod_name = ".".join(rel_mod.parts)
        if active_modules is not None and mod_name not in active_modules:
            continue
        if not (src_root / f"{rel_mod}.lean").is_file():
            continue
        files.append(p)
    if not files:
        return [f"R8 (Alignment): no `.ilean` reference tables under {ilean_root} (run `lake build` first)"], {}
    ilean_sig = tuple((str(p.resolve()), st.st_mtime_ns, st.st_size) for p in files for st in (p.stat(),))
    src_files = sorted(
        p
        for sub in ("LeanVirtio.lean",)
        for p in ([src_root / sub] if (src_root / sub).is_file() else [])
    ) + sorted(
        p
        for d in ("LeanVirtio",)
        if (src_root / d).is_dir()
        for p in (src_root / d).rglob("*.lean")
    )
    src_sig = tuple((str(p.resolve()), st.st_mtime_ns, st.st_size) for p in src_files for st in (p.stat(),))
    errs, usages = _load_ilean_refs_cached(str(lean_root.resolve()), ilean_sig, src_sig, active_modules)
    return list(errs), usages


def _is_auto_child(name: str) -> bool:
    return any(name.endswith(suf) for suf in AUTO_CHILD_SUFFIXES)


def _symbol_index_members(
    bound: list[str], by_name: dict[str, dict[str, Any]]
) -> tuple[set[str], dict[str, str]]:
    """Non-internal reachable closure of the bound declarations plus the field
    projections / constructors of inductives inside it. Returns (members, child -> parent)."""
    closure = {n for n in _reachable_closure(bound, by_name) if not by_name[n].get("isInternal")}
    parents: dict[str, str] = {}
    inducts = {n for n in closure if by_name[n].get("kind") == "induct"}
    for nm, d in by_name.items():
        if d.get("isInternal") or d.get("kind") not in STRUCTURE_CHILD_KINDS or _is_auto_child(nm):
            continue
        parent, _, _ = nm.rpartition(".")
        if parent in inducts:
            p = by_name[parent]
            ps, pe, cs = p.get("lineStart"), p.get("lineEnd"), d.get("lineStart")
            if ps is not None and pe is not None and cs is not None and ps <= cs <= pe:
                parents[nm] = parent
    return closure | set(parents), parents


def _first_paragraph(doc: str | None) -> str:
    if not doc:
        return ""
    return doc.strip().split("\n\n", 1)[0].strip()


def _build_refs_by_parent(
    usages: dict[str, list[dict[str, Any]]],
    index_members: set[str],
    by_name: dict[str, dict[str, Any]] | None = None,
) -> dict[str, list[dict[str, Any]]]:
    # .ilean stores the kernel names for both ends of a private reference.
    aliases = {d["kernelName"]: name for name, d in (by_name or {}).items() if "kernelName" in d}
    by_parent: dict[str, list[dict[str, Any]]] = {}
    for const in index_members:
        key = by_name[const].get("kernelName", const) if by_name is not None else const
        for u in usages.get(key, ()):
            parent = aliases.get(u["parent"], u["parent"])
            if by_name is not None and parent in by_name:
                parent_mod = by_name[parent].get("module")
                if parent_mod and u["module"] != parent_mod:
                    continue
            by_parent.setdefault(parent, []).append(
                {"c": const, "line": u["line"], "col": u["col"], "end_line": u["end_line"], "end_col": u["end_col"]}
            )
    for lst in by_parent.values():
        lst.sort(key=lambda r: (r["line"], r["col"], r["c"]))
    return by_parent


def _decl_view(
    lean_root: Path,
    dobj: dict[str, Any],
    refs_by_parent: dict[str, list[dict[str, Any]]],
    *,
    with_refs: bool = True,
    lock_surface_by_name: dict[str, str] | None = None,
) -> dict[str, Any]:
    mod_nm = dobj["module"]
    ls = dobj.get("lineStart")
    le = dobj.get("lineEnd")
    raw_th = dobj.get("typeHash")
    user_nm = dobj["userName"]
    view: dict[str, Any] = {
        "name": dobj["name"],
        "user_name": user_nm,
        "module": mod_nm,
        "file_rel": _module_to_rel_path(mod_nm),
        "kind": dobj["kind"],
        "is_private": dobj.get("isPrivate", False),
        "is_helper": dobj.get("isHelper", False),
        "line_start": ls,
        "line_end": le,
        "pp_type": dobj.get("ppType"),
        "doc_string": dobj.get("docString"),
        "source_snippet": _extract_snippet(lean_root, mod_nm, ls, le),
        "lock_surface": lock_surface_by_name.get(user_nm) if lock_surface_by_name else None,
        "axioms": list(dobj.get("axioms") or []),
        "type_hash": raw_th[:8] if isinstance(raw_th, str) and raw_th else None,
    }
    for src_key, dst_key in ENRICH_FIELDS:
        if src_key in dobj and dst_key not in view:
            view[dst_key] = dobj[src_key]
    if with_refs:
        view["refs"] = list(refs_by_parent.get(dobj["name"], ()))
    return view


def _check_alignments(
    r: dict[str, Any],
    role_map: dict[str, list[str]],
    sentences_by_id: dict[str, dict[str, Any]],
    by_name: dict[str, dict[str, Any]],
    usages: dict[str, list[dict[str, Any]]],
    lean_root: Path,
    errors: list[str],
    *,
    rule_prefix: str = "R8 (Alignment)",
    owner_noun: str = "requirement",
    require_perspective: bool = False,
    allow_status: bool = False,
    reading_order: bool = False,
) -> list[dict[str, Any]]:
    """Rules R8 / R11 (Alignment Integrity). Returns resolved alignments for a requirement or flow.

    `toml_index` is the 1-based position in the requirements ledger (the number error messages
    use). With `reading_order` (walkthrough flows, which span dozens of units) the result is
    sorted by OASIS reading order (position of the sentence in the owner's `sentence_ids`, then
    position of `oasis_span` inside the sentence) and `marker` numbers 1..n follow that order,
    so marker ① is the first aligned phrase a reader meets. Otherwise `marker == toml_index`.
    """
    rid = r["id"]
    bound_any = {d for ds in role_map.values() for d in ds}
    parent_ok_roles = ("definition", "decision", "interpretation")
    bound_parent = {d for role in parent_ok_roles for d in role_map.get(role, [])}
    resolved: list[dict[str, Any]] = []
    for idx, a in enumerate(r.get("alignments", []) or [], start=1):
        where = f"{rule_prefix}: `{rid}` alignment #{idx}"
        if not isinstance(a, dict):
            errors.append(f"{where}: alignment entry must be a table")
            continue
        unknown_a = sorted(set(a) - ALLOWED_ALIGNMENT_KEYS)
        if unknown_a:
            errors.append(f"{where}: unknown alignment field(s) {unknown_a}")
            continue
        sid = a.get("sentence_id")
        target = a.get("lean_target")
        in_decl = a.get("in_decl")
        span = a.get("oasis_span")
        line_text = a.get("line_text")
        end_line_text = a.get("end_line_text")
        all_usages = a.get("all_usages")
        polarity = a.get("polarity")
        perspective = a.get("perspective")
        status = a.get("status")
        note = a.get("note")
        if sid not in r.get("sentence_ids", []):
            errors.append(f"{where}: sentence_id {sid!r} is not one of the {owner_noun}'s sentence_ids")
            continue
        if not isinstance(target, str) or target not in by_name:
            errors.append(f"{where}: lean_target {target!r} is not an exported declaration")
            continue
        text = sentences_by_id.get(sid, {}).get("text", "")
        if span is not None:
            if not isinstance(span, str) or text.count(span) != 1:
                errors.append(f"{where}: oasis_span {span!r} must occur exactly once in the sentence text")
                continue
        if polarity is not None:
            if not isinstance(polarity, str) or polarity not in VALID_POLARITIES:
                errors.append(f"{where}: polarity {polarity!r} must be one of {sorted(VALID_POLARITIES)}")
                continue
            if polarity in INVERTED_POLARITIES and not (isinstance(note, str) and note.strip()):
                errors.append(
                    f"{where}: polarity `{polarity}` requires a non-empty `note` explaining the polarity inversion"
                )
                continue
        if require_perspective and perspective is None:
            errors.append(
                f"{where}: missing required `perspective` (expected one of {sorted(VALID_FLOW_PERSPECTIVES)})"
            )
            continue
        if perspective is not None and perspective not in VALID_FLOW_PERSPECTIVES:
            errors.append(
                f"{where}: perspective {perspective!r} must be one of {sorted(VALID_FLOW_PERSPECTIVES)}"
            )
            continue
        if status is not None:
            if not allow_status:
                errors.append(f"{where}: `status` is only valid on `[[flows.alignments]]` entries")
                continue
            if not isinstance(status, str) or status not in VALID_ALIGNMENT_STATUSES:
                errors.append(f"{where}: status {status!r} must be one of {sorted(VALID_ALIGNMENT_STATUSES)}")
                continue
            if status == "abstracted" and not (isinstance(note, str) and note.strip()):
                errors.append(f"{where}: status `abstracted` requires a `note` saying how the Lean model differs")
                continue
        if end_line_text is not None and in_decl is None:
            errors.append(f"{where}: `end_line_text` requires `in_decl` (it extends a branch alignment to a line range)")
            continue
        if all_usages is not None:
            if type(all_usages) is not int or all_usages < 2:
                errors.append(f"{where}: `all_usages` must be the expected number of usage sites (an integer >= 2)")
                continue
            if in_decl is None or line_text is not None or end_line_text is not None:
                errors.append(
                    f"{where}: `all_usages` requires `in_decl` and excludes `line_text` / `end_line_text` "
                    f"(it claims every usage site of the target inside `in_decl`)"
                )
                continue
        tgt = by_name[target]
        entry: dict[str, Any] = {
            "sentence_id": sid,
            "oasis_span": span,
            "decl": target,
            "in_decl": in_decl,
            "polarity": polarity,
            "perspective": perspective,
            "note": note,
            "marker": idx,
            "toml_index": idx,
            "col_start": None,
            "col_end": None,
        }
        if allow_status:
            entry["status"] = status or "direct"
        if in_decl is None:
            # Projection / declaration mode: the target itself, or a field projection of a bound structure.
            if target in bound_any:
                entry["mode"] = "declaration"
            else:
                parent, _, _ = target.rpartition(".")
                if parent not in bound_parent:
                    errors.append(
                        f"{where}: projection target `{target}` requires its parent structure to be bound to `{rid}` "
                        f"with role definition/decision/interpretation (found none)"
                    )
                    continue
                if tgt.get("isInternal") or _is_auto_child(target):
                    errors.append(f"{where}: `{target}` is an internal/auto-generated declaration")
                    continue
                entry["mode"] = "projection"
            if tgt.get("lineStart") is None:
                errors.append(f"{where}: `{target}` has no source range")
                continue
            entry.update(
                {
                    "file_rel": _module_to_rel_path(tgt["module"]),
                    "line_start": tgt["lineStart"],
                    "line_end": tgt["lineEnd"],
                }
            )
        else:
            # Branch mode: a usage of `target` inside `in_decl` recorded by the elaborator (.ilean).
            if in_decl not in by_name:
                errors.append(f"{where}: in_decl {in_decl!r} is not an exported declaration")
                continue
            if in_decl not in bound_any:
                errors.append(f"{where}: in_decl `{in_decl}` is not bound to `{rid}`")
                continue
            if by_name[in_decl].get("kind") not in {"defn", "opaque"}:
                errors.append(f"{where}: in_decl `{in_decl}` must be a `def` (theorem bodies are proofs, not specification text)")
                continue
            in_decl_mod = by_name[in_decl].get("module")
            hits = [
                u for u in usages.get(target, [])
                if u["parent"] == in_decl and (not in_decl_mod or u["module"] == in_decl_mod)
            ]
            if not hits:
                errors.append(f"{where}: no usage of `{target}` inside `{in_decl}` in the .ilean reference table")
                continue
            if all_usages is not None:
                # Every elaborator-recorded usage of the target inside `in_decl` (for example the
                # same field set in each case of a pattern match). Located purely by `.ilean` data;
                # the stated count makes a usage added or removed later a build error instead of a
                # silently wider or narrower claim.
                segs = sorted({(u["line"], u["col"], u["end_line"], u["end_col"]) for u in hits})
                if len(segs) != all_usages:
                    errors.append(
                        f"{where}: `all_usages = {all_usages}` but `{target}` is used at {len(segs)} site(s) inside `{in_decl}`"
                    )
                    continue
                entry.update(
                    {
                        "mode": "branch",
                        "file_rel": _module_to_rel_path(hits[0]["module"]),
                        "line_start": segs[0][0],
                        "line_end": max(sg[2] for sg in segs),
                        "segments": [
                            {"line": ln, "col_start": c0, "end_line": eln, "col_end": c1} for ln, c0, eln, c1 in segs
                        ],
                    }
                )
                resolved.append(entry)
                continue
            if len(hits) > 1:
                if not isinstance(line_text, str) or not line_text.strip():
                    n_sites = len({(u["line"], u["col"], u["end_line"], u["end_col"]) for u in hits})
                    errors.append(
                        f"{where}: `{target}` is used at {n_sites} site(s) inside `{in_decl}`; add `line_text` (verbatim line) "
                        f"to pick one, or `all_usages = {n_sites}` to claim them all"
                    )
                    continue
                src_path = _spec_src_root(lean_root) / _module_to_rel_path(by_name[in_decl]["module"])
                src_lines = src_path.read_text(encoding="utf-8").splitlines() if src_path.is_file() else []
                hits = [
                    u for u in hits
                    if 0 < u["line"] <= len(src_lines) and src_lines[u["line"] - 1].strip() == line_text.strip()
                ]
                distinct_lines = sorted({u["line"] for u in hits})
                if len(distinct_lines) != 1:
                    errors.append(
                        f"{where}: line_text {line_text!r} matches {len(distinct_lines)} usage line(s) of `{target}` inside `{in_decl}` (need exactly 1)"
                    )
                    continue
            u = hits[0]
            entry.update(
                {
                    "mode": "branch",
                    "file_rel": _module_to_rel_path(u["module"]),
                    "line_start": u["line"],
                    "line_end": u["end_line"],
                    "col_start": u["col"],
                    "col_end": u["end_col"],
                }
            )
            if end_line_text is not None:
                # Range anchor: the claim covers whole lines from the usage line down to the single
                # line of `in_decl` whose text is `end_line_text` (verbatim, like `line_text`).
                if not isinstance(end_line_text, str) or not end_line_text.strip():
                    errors.append(f"{where}: `end_line_text` must be a non-empty verbatim source line")
                    continue
                d_start, d_end = by_name[in_decl].get("lineStart"), by_name[in_decl].get("lineEnd")
                src_lines = _get_file_lines(_spec_src_root(lean_root) / _module_to_rel_path(by_name[in_decl]["module"]))
                if not isinstance(d_start, int) or not isinstance(d_end, int) or not src_lines:
                    errors.append(f"{where}: `{in_decl}` has no source range for `end_line_text`")
                    continue
                end_hits = [
                    ln
                    for ln in range(d_start, min(d_end, len(src_lines)) + 1)
                    if src_lines[ln - 1].strip() == end_line_text.strip()
                ]
                if len(end_hits) != 1:
                    errors.append(
                        f"{where}: end_line_text {end_line_text!r} matches {len(end_hits)} line(s) of `{in_decl}` (need exactly 1)"
                    )
                    continue
                if end_hits[0] < u["line"]:
                    errors.append(
                        f"{where}: end_line_text {end_line_text!r} (line {end_hits[0]}) precedes the aligned usage of `{target}` (line {u['line']})"
                    )
                    continue
                entry.update({"line_end": end_hits[0], "col_start": None, "col_end": None, "range": True})
        resolved.append(entry)

    if reading_order:
        sid_order = {s: i for i, s in enumerate(r.get("sentence_ids", []) or [])}

        def _reading_order(e: dict[str, Any]) -> tuple[int, int]:
            sp = e.get("oasis_span")
            txt = sentences_by_id.get(e["sentence_id"], {}).get("text", "")
            return (sid_order[e["sentence_id"]], txt.find(sp) if sp else -1)

        resolved.sort(key=_reading_order)  # stable: ties keep their order in the requirements ledger
        for marker, e in enumerate(resolved, start=1):
            e["marker"] = marker
    return resolved


def _check_glossary(
    req_doc: dict[str, Any],
    by_name: dict[str, dict[str, Any]],
    sentences_list: list[dict[str, Any]],
    errors: list[str],
) -> list[dict[str, Any]]:
    """Rule R10 (Glossary Resolution)."""
    corpus = "\n".join(s.get("text", "") for s in sentences_list).lower()
    out: list[dict[str, Any]] = []
    for idx, g in enumerate(req_doc.get("glossary", []) or [], start=1):
        where = f"R10 (Glossary): entry #{idx}"
        term = g.get("term")
        lean = g.get("lean")
        if not isinstance(term, str) or not term.strip():
            errors.append(f"{where}: missing `term`")
            continue
        if not isinstance(lean, str) or lean not in by_name:
            errors.append(f"{where} ({term!r}): `lean` {lean!r} is not an exported declaration")
            continue
        aliases = [str(x) for x in (g.get("aliases") or [])]
        if not any(t.lower() in corpus for t in [term, *aliases]):
            errors.append(f"{where} ({term!r}): neither the term nor its aliases occur in the pinned OASIS text")
            continue
        out.append(
            {
                "term": term,
                "aliases": aliases,
                "kind": str(g.get("kind", "")),
                "lean": lean,
                "oasis_term": g.get("oasis_term"),
                "note": g.get("note"),
            }
        )
    return out


def _check_flows(
    raw_flows: Any,
    reqs_by_id: dict[str, dict[str, Any]],
    sentences_by_id: dict[str, dict[str, Any]],
    valid_section_labels: set[str],
    by_name: dict[str, dict[str, Any]],
    usages: dict[str, list[dict[str, Any]]],
    lean_root: Path,
    errors: list[str],
    *,
    full_valid_sections: set[str] | frozenset[str] | None = None,
) -> tuple[list[dict[str, Any]], set[str], set[str]]:
    """Rules R11 (Protocol & Algorithm Walkthrough Flows) and R12 (Walkthrough Unit Coverage)."""
    if raw_flows is None:
        return [], set(), set()
    if not isinstance(raw_flows, list):
        errors.append("R11 (Flows): `flows` must be a list of `[[flows]]` tables")
        return [], set(), set()
    all_valid_sections = valid_section_labels if full_valid_sections is None else full_valid_sections

    seen_ids: set[str] = set()
    flow_sentences: set[str] = set()
    flow_roots: set[str] = set()
    resolved_flows: list[dict[str, Any]] = []
    # Units already owned by a normative requirement (locked `sentence_ids`): R12 accepts them as covered.
    req_units: dict[str, list[str]] = {}
    for rq_id, rq in reqs_by_id.items():
        for rq_sid in rq.get("sentence_ids", []) or []:
            req_units.setdefault(rq_sid, []).append(rq_id)

    for idx, f in enumerate(raw_flows, start=1):
        if not isinstance(f, dict):
            errors.append(f"R11 (Flows): flow #{idx} must be a table")
            continue
        fid = f.get("id", "")
        where = f"R11 (Flows): `{fid or f'#{idx}'}`"
        if not isinstance(fid, str) or not any(
            fid.startswith(pfx) and len(fid) > len(pfx) for pfx in VALID_FLOW_PREFIXES
        ):
            allowed = ", ".join(f"`{pfx}`" for pfx in VALID_FLOW_PREFIXES)
            errors.append(f"{where}: flow `id` must start with one of {allowed}, got {fid!r}")
            continue
        if ".host." in fid:
            errors.append(f"{where}: flow `id` contains forbidden `.host.` namespace")
        if fid in seen_ids or fid in reqs_by_id:
            errors.append(f"{where}: duplicate flow/requirement id `{fid}`")
            continue
        seen_ids.add(fid)

        unknown_keys = sorted(set(f) - ALLOWED_FLOW_KEYS)
        if unknown_keys:
            errors.append(f"{where}: unknown flow field(s) {unknown_keys}")

        title = f.get("title")
        if not isinstance(title, str) or not title.strip():
            errors.append(f"{where}: missing non-empty `title`")
            title = ""
        actor = f.get("actor")
        if actor not in VALID_FLOW_ACTORS:
            errors.append(f"{where}: invalid `actor` {actor!r} (expected one of {sorted(VALID_FLOW_ACTORS)})")
        kind = f.get("kind")
        if kind not in VALID_FLOW_KINDS:
            errors.append(f"{where}: invalid `kind` {kind!r} (expected one of {sorted(VALID_FLOW_KINDS)})")
        summary = f.get("summary")
        if not isinstance(summary, str) or not summary.strip():
            errors.append(f"{where}: missing non-empty `summary`")
            summary = ""

        for field_nm, text_val in (("title", title), ("summary", summary)):
            for sec_ref in SECTION_RE.findall(text_val):
                if not _is_valid_oasis_section(sec_ref, valid_section_labels, all_valid_sections):
                    errors.append(f"R6 (Section): flow `{fid}`.{field_nm} cites non-existent OASIS section `{sec_ref}`")

        sids = f.get("sentence_ids")
        res_sentences: list[dict[str, Any]] = []
        if not isinstance(sids, list) or not sids or not all(isinstance(s, str) for s in sids):
            errors.append(f"{where}: must have non-empty string list `sentence_ids`")
        else:
            if len(set(sids)) != len(sids):
                errors.append(f"{where}: `sentence_ids` contains duplicate entries")
            for sid in sids:
                if sid not in sentences_by_id:
                    errors.append(f"{where}: references non-existent sentence_id `{sid}`")
                else:
                    res_sentences.append(sentences_by_id[sid])
                    flow_sentences.add(sid)

        def _check_decl_list(field_name: str, *, required: bool, want_thm: bool) -> list[str]:
            raw_val = f.get(field_name)
            if raw_val is None:
                if required:
                    errors.append(f"{where}: missing required `{field_name}`")
                return []
            if not isinstance(raw_val, list) or not all(isinstance(x, str) and x.strip() for x in raw_val):
                errors.append(f"{where}: `{field_name}` must be a list of declaration names")
                return []
            if required and not raw_val:
                errors.append(f"{where}: `{field_name}` must be non-empty")
                return []
            if len(set(raw_val)) != len(raw_val):
                errors.append(f"{where}: `{field_name}` contains duplicate entries")
            valid: list[str] = []
            for dnm in raw_val:
                if dnm not in by_name:
                    errors.append(f"{where}: `{field_name}` references unknown declaration `{dnm}`")
                    continue
                dobj = by_name[dnm]
                if dobj.get("isInternal") or _is_auto_child(dnm):
                    errors.append(f"{where}: `{field_name}` `{dnm}` cannot be internal/auto-generated")
                    continue
                dkind = dobj.get("kind")
                if want_thm and dkind != "thm":
                    errors.append(f"{where}: `{field_name}` `{dnm}` requires `kind == 'thm'`, got `{dkind}`")
                    continue
                if not want_thm and dkind in {"thm", "axiom"}:
                    errors.append(f"{where}: `{field_name}` `{dnm}` cannot target `{dkind}`")
                    continue
                valid.append(dnm)
            return valid

        valid_decls = _check_decl_list("declarations", required=True, want_thm=False)
        valid_thms = _check_decl_list("theorems", required=True, want_thm=True)
        valid_wits = _check_decl_list("witnesses", required=False, want_thm=True)
        valid_defs = _check_decl_list("defects", required=False, want_thm=True)

        decl_set = set(valid_decls)
        for tnm in valid_thms:
            t_reach = _reachable_closure(list(by_name[tnm].get("typeDeps", ())), by_name)
            if decl_set and not (t_reach & decl_set):
                errors.append(
                    f"{where}: theorem `{tnm}` statement does not reference any declaration in `declarations`"
                )
        for wnm in valid_wits:
            if not (by_name[wnm].get("traceSteps") or by_name[wnm].get("traceRuns") or by_name[wnm].get("trace_runs")):
                errors.append(
                    f"{where}: witness `{wnm}` must produce non-empty kernel-reduced `traceSteps`"
                )
        for dnm in valid_defs:
            if not (by_name[dnm].get("haveBindings") or by_name[dnm].get("eqRows")):
                errors.append(
                    f"{where}: defect `{dnm}` must produce non-empty kernel counterexample rows (`haveBindings` or `eqRows`)"
                )

        flow_roots.update(valid_decls)
        flow_roots.update(valid_thms)
        flow_roots.update(valid_wits)
        flow_roots.update(valid_defs)

        rel_reqs_raw = f.get("related_requirements")
        rel_reqs: list[str] = []
        if not isinstance(rel_reqs_raw, list) or not rel_reqs_raw or not all(isinstance(x, str) for x in rel_reqs_raw):
            errors.append(f"{where}: must declare non-empty `related_requirements`")
        else:
            if len(set(rel_reqs_raw)) != len(rel_reqs_raw):
                errors.append(f"{where}: `related_requirements` contains duplicate entries")
            for r_id in rel_reqs_raw:
                if r_id not in reqs_by_id:
                    errors.append(f"{where}: `related_requirements` references unknown requirement `{r_id}`")
                else:
                    rel_reqs.append(r_id)

        raw_aligns = f.get("alignments")
        if not isinstance(raw_aligns, list) or not raw_aligns:
            errors.append(f"{where}: must declare at least one `[[flows.alignments]]` entry")
        else:
            for a_idx, al in enumerate(raw_aligns, start=1):
                note_val = str((al or {}).get("note") or "") if isinstance(al, dict) else ""
                for sec_ref in SECTION_RE.findall(note_val):
                    if not _is_valid_oasis_section(sec_ref, valid_section_labels, all_valid_sections):
                        errors.append(
                            f"R6 (Section): flow `{fid}` alignment #{a_idx} note cites non-existent section `{sec_ref}`"
                        )

        flow_role_map = {
            "definition": valid_decls,
            "refinement": valid_thms,
            "witness": valid_wits,
            "ambiguity": valid_defs,
        }
        alignment = _check_alignments(
            f,
            flow_role_map,
            sentences_by_id,
            by_name,
            usages,
            lean_root,
            errors,
            rule_prefix="R11 (Flows)",
            owner_noun="flow",
            require_perspective=True,
            allow_status=True,
            reading_order=True,
        )
        aligned_sids = {a["sentence_id"] for a in alignment}
        flow_sid_list = [sobj["id"] for sobj in res_sentences]
        flow_sid_set = set(flow_sid_list)

        # --- `[[flows.unaligned]]`: explicit reason why a unit has no Lean counterpart of its own ---
        unaligned: dict[str, dict[str, Any]] = {}
        raw_unaligned = f.get("unaligned")
        if raw_unaligned is not None and not isinstance(raw_unaligned, list):
            errors.append(f"{where}: `unaligned` must be a list of `[[flows.unaligned]]` tables")
            raw_unaligned = []
        for u_idx, un in enumerate(raw_unaligned or [], start=1):
            u_where = f"{where} unaligned #{u_idx}"
            if not isinstance(un, dict):
                errors.append(f"{u_where}: entry must be a table")
                continue
            unknown_u = sorted(set(un) - ALLOWED_UNALIGNED_KEYS)
            if unknown_u:
                errors.append(f"{u_where}: unknown unaligned field(s) {unknown_u}")
                continue
            u_sid = un.get("sentence_id")
            u_status = un.get("status")
            u_by = un.get("by")
            u_note = un.get("note")
            if not isinstance(u_sid, str) or u_sid not in flow_sid_set:
                errors.append(f"{u_where}: sentence_id {u_sid!r} is not one of the flow's sentence_ids")
                continue
            if u_sid in aligned_sids:
                errors.append(f"{u_where}: `{u_sid}` already has a `[[flows.alignments]]` entry; a unit is either aligned or unaligned")
                continue
            if u_sid in unaligned:
                errors.append(f"{u_where}: duplicate unaligned entry for `{u_sid}`")
                continue
            if not isinstance(u_status, str) or u_status not in VALID_UNALIGNED_STATUSES:
                errors.append(f"{u_where}: status {u_status!r} must be one of {sorted(VALID_UNALIGNED_STATUSES)}")
                continue
            if u_note is not None and not (isinstance(u_note, str) and u_note.strip()):
                errors.append(f"{u_where}: `note` must be a non-empty string when present")
                continue
            if u_status != "narrative" and u_note is None:
                errors.append(f"{u_where}: status `{u_status}` requires a `note` giving the reason")
                continue
            if u_status == "subsumed":
                if not isinstance(u_by, str) or u_by not in aligned_sids:
                    errors.append(
                        f"{u_where}: status `subsumed` requires `by` to name an aligned sentence_id of this flow, got {u_by!r}"
                    )
                    continue
            elif u_by is not None:
                errors.append(f"{u_where}: `by` is only valid with status `subsumed`")
                continue
            for sec_ref in SECTION_RE.findall(u_note or ""):
                if not _is_valid_oasis_section(sec_ref, valid_section_labels, all_valid_sections):
                    errors.append(f"R6 (Section): flow `{fid}` unaligned #{u_idx} note cites non-existent section `{sec_ref}`")
            unaligned[u_sid] = {"status": u_status, "by": u_by, "note": u_note}

        # --- `[[flows.state_map]]`: OASIS term <-> exported Lean symbol of the flow's state model ---
        state_map: list[dict[str, Any]] = []
        raw_state_map = f.get("state_map")
        if raw_state_map is not None and not isinstance(raw_state_map, list):
            errors.append(f"{where}: `state_map` must be a list of `[[flows.state_map]]` tables")
            raw_state_map = []
        flow_text = "\n".join(sobj.get("text", "") for sobj in res_sentences)
        decl_reach = _reachable_closure(valid_decls, by_name) if raw_state_map else set()
        seen_state_pairs: set[tuple[str, str]] = set()
        for m_idx, sm in enumerate(raw_state_map or [], start=1):
            m_where = f"{where} state_map #{m_idx}"
            if not isinstance(sm, dict):
                errors.append(f"{m_where}: entry must be a table")
                continue
            unknown_m = sorted(set(sm) - ALLOWED_STATE_MAP_KEYS)
            if unknown_m:
                errors.append(f"{m_where}: unknown state_map field(s) {unknown_m}")
                continue
            term = sm.get("oasis_term")
            lean_nm = sm.get("lean")
            m_note = sm.get("note")
            if not isinstance(term, str) or not term.strip() or term not in flow_text:
                errors.append(f"{m_where}: oasis_term {term!r} must occur verbatim in a unit of this flow")
                continue
            if not isinstance(lean_nm, str) or lean_nm not in by_name:
                errors.append(f"{m_where}: lean {lean_nm!r} is not an exported declaration")
                continue
            if by_name[lean_nm].get("isInternal") or _is_auto_child(lean_nm):
                errors.append(f"{m_where}: `{lean_nm}` is an internal/auto-generated declaration")
                continue
            parent_nm = lean_nm.rpartition(".")[0]
            if lean_nm not in decl_reach and parent_nm not in decl_reach:
                errors.append(
                    f"{m_where}: `{lean_nm}` is neither one of the flow's `declarations`, a field of one, nor referenced by one"
                )
                continue
            if m_note is not None and not (isinstance(m_note, str) and m_note.strip()):
                errors.append(f"{m_where}: `note` must be a non-empty string when present")
                continue
            if (term, lean_nm) in seen_state_pairs:
                errors.append(f"{m_where}: duplicate state_map pair ({term!r}, `{lean_nm}`)")
                continue
            seen_state_pairs.add((term, lean_nm))
            flow_roots.add(lean_nm)
            state_map.append({"oasis_term": term, "lean": lean_nm, "note": m_note})

        # --- R12: every unit is aligned, owned by a normative requirement, or explicitly unaligned ---
        unit_status: dict[str, dict[str, Any]] = {}
        n_state = {"aligned": 0, "requirement": 0, "declared": 0}
        for u_sid in flow_sid_list:
            if u_sid in aligned_sids:
                state = "aligned"
            elif u_sid in unaligned:
                state = "declared"
            elif u_sid in req_units:
                state = "requirement"
            else:
                errors.append(
                    f"R12 (Coverage): flow `{fid}` unit `{u_sid}` has no `[[flows.alignments]]` entry, is not a sentence "
                    f"of any requirement, and has no `[[flows.unaligned]]` reason"
                )
                continue
            n_state[state] += 1
            entry_u: dict[str, Any] = {"state": state}
            if u_sid in req_units:
                entry_u["requirements"] = req_units[u_sid]
            if u_sid in unaligned:
                entry_u["unaligned"] = unaligned[u_sid]
            unit_status[u_sid] = entry_u

        seen_secs: list[str] = []
        for sobj in res_sentences:
            lbl = sobj["section_label"]
            if lbl not in seen_secs:
                seen_secs.append(lbl)
        primary_sec = seen_secs[0] if seen_secs else ""
        domain, layer = _classify_domain_and_layer(fid)

        resolved_flows.append(
            {
                "id": fid,
                "domain": domain,
                "layer": layer,
                "primary_section": primary_sec,
                "sections": seen_secs,
                "title": title,
                "actor": actor,
                "kind": kind,
                "summary": summary,
                "sentences": res_sentences,
                "_role_names": flow_role_map,
                "_raw_related_flows": f.get("related_flows"),
                "related_requirements": rel_reqs,
                "alignment": alignment,
                "unit_status": unit_status,
                "state_map": state_map,
                "coverage": {"units": len(flow_sid_list), **n_state},
            }
        )

    for fl in resolved_flows:
        fid = fl["id"]
        where = f"R11 (Flows): `{fid}`"
        raw_rel_flows = fl.pop("_raw_related_flows")
        valid_rel_flows: list[str] = []
        if raw_rel_flows is not None:
            if not isinstance(raw_rel_flows, list) or not all(
                isinstance(x, str) and x.strip() for x in raw_rel_flows
            ):
                errors.append(f"{where}: `related_flows` must be a list of flow IDs")
            else:
                if len(set(raw_rel_flows)) != len(raw_rel_flows):
                    errors.append(f"{where}: `related_flows` contains duplicate entries")
                for target_fid in raw_rel_flows:
                    if target_fid == fid:
                        errors.append(f"{where}: `related_flows` cannot reference itself (`{fid}`)")
                    elif target_fid not in seen_ids:
                        errors.append(f"{where}: `related_flows` references unknown flow `{target_fid}`")
                    else:
                        valid_rel_flows.append(target_fid)
        fl["related_flows"] = valid_rel_flows

    return resolved_flows, flow_sentences, flow_roots


def _check_rich_display(
    oasis_dir: Path, sentences_by_id: dict[str, dict[str, Any]], errors: list[str]
) -> dict[str, str]:
    """Rule R9 (Rich Display Parity): `plain_text(display_html) == text` for every rich unit."""
    try:
        display = _extract_rich_display(oasis_dir)
    except Exception as exc:  # noqa: BLE001
        errors.append(f"R9 (Display): failed to build rich display map: {exc}")
        return {}
    for sid, html_text in sorted(display.items()):
        unit = sentences_by_id.get(sid)
        if unit is None:
            errors.append(f"R9 (Display): rich unit `{sid}` is not in sentences.json")
            continue
        if unit.get("unit_kind") not in {"table", "code"}:
            errors.append(f"R9 (Display): `{sid}` is a {unit.get('unit_kind')} unit; only table/code may carry display_html")
            continue
        if oasis_tex.plain_text(html_text) != unit.get("text"):
            errors.append(f"R9 (Display): display_html of `{sid}` does not round-trip to the pinned sentence text")
    return display


def _requirement_evidence(
    role_map: dict[str, list[str]],
    by_name: dict[str, dict[str, Any]],
    cond_decls_reached: list[str],
) -> dict[str, Any]:
    defs = set(role_map.get("definition", [])) | set(role_map.get("interpretation", []))
    decs = set(role_map.get("decision", []))
    refinements: list[dict[str, Any]] = []
    for nm in role_map.get("refinement", []):
        td = set(by_name[nm].get("typeDeps", []))
        refs = "prop" if td & defs else ("decision_only" if td & decs else "none")
        ref_entry: dict[str, Any] = {
            "name": nm,
            "shape": by_name[nm].get("shape") or "non_iff",
            "references": refs,
        }
        sk = by_name[nm].get("shapeKind") or by_name[nm].get("shape_kind")
        if sk is not None:
            ref_entry["shape_kind"] = sk
        refinements.append(ref_entry)
    return {
        "refinements": refinements,
        "has_iff": any(x["shape"] == "iff" for x in refinements),
        "has_witness": bool(role_map.get("witness")),
        "has_decision": bool(decs),
        "feature_paths": cond_decls_reached,
    }


def _load_test_vectors(
    lean_root: Path, by_name: dict[str, dict[str, Any]], errors: list[str]
) -> dict[str, list[dict[str, Any]]]:
    """Executable-oracle test vectors (`tests/oracle/vectors/*.json`) keyed by the Lean declaration(s) they
    exercise (supporting both singular `lean_decl` and plural `lean_decls`, each checked to exist
    as an exported declaration; part of R8)."""
    out: dict[str, list[dict[str, Any]]] = {}
    vdir = lean_root / "tests" / "oracle" / "vectors"
    if not vdir.is_dir():
        vdir = lean_root / "vectors"
    for path in sorted(vdir.glob("*.json")) if vdir.is_dir() else []:
        try:
            doc = json.loads(path.read_text(encoding="utf-8"))
        except Exception as exc:  # noqa: BLE001
            errors.append(f"R8 (Vectors): cannot parse {path.name}: {exc}")
            continue
        if not isinstance(doc, dict):
            errors.append(f"R8 (Vectors): {path.name} root must be a JSON object")
            continue
        decls_list: list[str] = []
        raw_single = doc.get("lean_decl")
        raw_plural = doc.get("lean_decls")
        if raw_single is not None:
            if not isinstance(raw_single, str) or not raw_single.strip():
                errors.append(f"R8 (Vectors): {path.name} `lean_decl` must be a non-empty string")
                continue
            decls_list.append(raw_single)
        if raw_plural is not None:
            if (
                not isinstance(raw_plural, list)
                or not raw_plural
                or not all(isinstance(x, str) and x.strip() for x in raw_plural)
            ):
                errors.append(
                    f"R8 (Vectors): {path.name} `lean_decls` must be a non-empty list of declaration names"
                )
                continue
            for decl in raw_plural:
                if decl not in decls_list:
                    decls_list.append(decl)
        if not decls_list:
            continue
        suite_name = doc.get("suite", path.stem)
        spec_sec = doc.get("spec_section", "")
        vec_rows = doc.get("vectors", [])
        for decl in decls_list:
            if decl not in by_name:
                errors.append(f"R8 (Vectors): {path.name} names unknown Lean declaration `{decl}`")
                continue
            out.setdefault(decl, []).append(
                {"suite": suite_name, "spec_section": spec_sec, "vectors": vec_rows}
            )
    return out


def _policy_matrix(by_name: dict[str, dict[str, Any]]) -> dict[str, Any] | None:
    oasis = by_name.get("LeanVirtio.ChainPolicy.oasis")
    if not oasis:
        return None
    columns: list[dict[str, Any]] = []
    for inst in oasis.get("instances") or []:
        fields = {f["field"]: f["value"] for f in (inst.get("literal_fields") or [])}
        if fields:
            columns.append({"label": "ChainPolicy.oasis " + " ".join(inst.get("args", [])), "values": fields})
    if not columns:
        return None
    field_names: list[str] = []
    for col in columns:
        for k in col["values"]:
            if k not in field_names:
                field_names.append(k)
    return {"fields": field_names, "columns": columns}


def _check_modal_span_coverage(
    sentences_by_id: dict[str, dict[str, Any]],
    required_ids: set[str],
    reqs_by_id: dict[str, dict[str, Any]],
    errors: list[str],
) -> dict[str, Any]:
    """Fail-closed per-span modal ownership check (Rule R2 Modal).

    Uses existing `sentence_id` + `modality` + `actor` (no new required TOML fields):
    each in-scope `SHOULD` / `SHOULD NOT` / `RECOMMENDED` direction (explicit or inherited)
    needs one matching `should` / `should_not` owner with the normative section's actor;
    mixed sentences retain an in-scope `must` / `must_not` owner (not the opposite actor);
    modal `oasis_span` alignments must match the owning modality (keyword-free spans allowed).
    OOS-only sentences keep sentence fallback; mandatory-only groupings stay intact.
    """
    reqs_by_sid: dict[str, list[dict[str, Any]]] = {}
    for rid in sorted(reqs_by_id):
        req = reqs_by_id[rid]
        for sid in req.get("sentence_ids", []) or []:
            reqs_by_sid.setdefault(sid, []).append(req)

    by_dir_disp: dict[str, dict[str, int]] = {
        d: {disp: 0 for disp in sorted(VALID_DISPOSITIONS)}
        for d in ("must", "must_not", "should", "should_not", "may", "qualifying_may", "lowercase_should")
    }
    rec_units = {"total": 0, "in_scope": 0, "out_of_scope": 0}
    mixed_ids: list[str] = []
    qualifying_may_ids: list[str] = []
    lowercase_should_ids: list[str] = []
    gap_spans: list[dict[str, str]] = []
    shared_count = 0

    def _pick_disp(rows: list[dict[str, Any]]) -> str | None:
        return next(
            (d for d in SHARED_SENTENCE_DISP_ORDER if any(r.get("disposition") == d for r in rows)),
            None,
        )

    def _span_dirs(row: dict[str, Any], sid: str) -> list[tuple[str, list[str], set[str]]]:
        out: list[tuple[str, list[str], set[str]]] = []
        for a in row.get("alignments", []) or []:
            if not isinstance(a, dict) or a.get("sentence_id") != sid:
                continue
            sp_txt = a.get("oasis_span")
            if not isinstance(sp_txt, str) or not sp_txt:
                continue
            kws = oasis_tex.RFC2119_RE.findall(sp_txt)
            if kws:
                out.append((sp_txt, kws, {oasis_tex.RFC2119_DIRECTION[k] for k in kws}))
        return out

    for sid in sorted(required_ids):
        s_obj = sentences_by_id[sid]
        mapped = reqs_by_sid.get(sid, [])
        if not mapped:
            continue
        if len(mapped) > 1:
            shared_count += 1
        spans = oasis_tex.extract_sentence_modal_spans(s_obj)
        in_scope = [r for r in mapped if r.get("disposition") != "out-of-scope"]
        must_dirs = sorted({sp["direction"] for sp in spans if sp["strength"] == "must"})
        should_dirs = sorted({sp["direction"] for sp in spans if sp["strength"] == "should"})
        has_qual_may = any(sp["role"] == "qualifying_may" for sp in spans)
        has_perm_may = any(sp["role"] == "permission" for sp in spans)
        sec_kind = s_obj.get("section_kind")
        sec_label = s_obj.get("section_label", "")
        expected_actor = (
            "driver" if sec_kind == "driver_normative" else ("device" if sec_kind == "device_normative" else None)
        )
        opposite_actor = (
            "device" if expected_actor == "driver" else ("driver" if expected_actor == "device" else None)
        )
        cons_disp = _pick_disp(mapped)

        if should_dirs:
            rec_units["total"] += 1
            rec_units["in_scope" if in_scope else "out_of_scope"] += 1
        if must_dirs and should_dirs:
            mixed_ids.append(sid)

        is_lower = oasis_tex.is_lowercase_should_unit(s_obj)
        if cons_disp is not None:
            m_disp = _pick_disp([r for r in mapped if r.get("modality") in {"must", "must_not"}]) or cons_disp
            for mdir in must_dirs:
                by_dir_disp[mdir][m_disp] += 1
            for sdir in should_dirs:
                s_disp = _pick_disp([r for r in mapped if r.get("modality") == sdir]) or cons_disp
                by_dir_disp[sdir][s_disp] += 1
            if has_qual_may:
                by_dir_disp["qualifying_may"][cons_disp] += 1
            elif has_perm_may:
                by_dir_disp["may"][cons_disp] += 1
            if is_lower:
                by_dir_disp["lowercase_should"][cons_disp] += 1

        if has_qual_may:
            qualifying_may_ids.append(sid)
        if is_lower:
            lowercase_should_ids.append(sid)
        for r in mapped:
            if r.get("disposition") == "gap":
                gap_spans.append({"requirement_id": r["id"], "sentence_id": sid})

        if not in_scope:
            continue
        for r in in_scope:
            rmod = r.get("modality")
            if rmod in RECOMMENDED_WITNESS_MODALITIES and rmod not in should_dirs and not is_lower:
                errors.append(
                    f"R2 (Modal): `{r['id']}` (`{rmod}`) on `{sid}` does not match sentence "
                    f"recommendation direction(s) {should_dirs}"
                )
        if not should_dirs:
            if must_dirs and not any(r.get("modality") in NORMATIVE_WITNESS_MODALITIES for r in in_scope):
                found = [(r["id"], r.get("modality")) for r in in_scope]
                errors.append(
                    f"R2 (Modal): mandatory sentence `{sid}` ({sec_label}) has mandatory direction(s) "
                    f"{must_dirs} with no in-scope `must`/`must_not` owner (found {found})"
                )
            continue

        for sdir in should_dirs:
            owners = [r for r in in_scope if r.get("modality") == sdir]
            if not owners:
                found = [(r["id"], r.get("modality")) for r in in_scope]
                errors.append(
                    f"R2 (Modal): required sentence `{sid}` ({sec_label}) has {sdir.upper().replace('_', ' ')} "
                    f"span with no in-scope `{sdir}` owner (found {found})"
                )
            elif len(owners) > 1:
                errors.append(
                    f"R2 (Modal): required sentence `{sid}` ({sec_label}) has duplicate `{sdir}` "
                    f"owners: {[r['id'] for r in owners]}"
                )
            else:
                owner = owners[0]
                if expected_actor is not None and owner.get("actor") != expected_actor:
                    errors.append(
                        f"R2 (Modal): `{owner['id']}` owns `{sdir}` on `{sid}` ({sec_kind}) with "
                        f"actor `{owner.get('actor')}`, expected `{expected_actor}`"
                    )
                for sp_txt, _kws, al_dirs in _span_dirs(owner, sid):
                    if sdir not in al_dirs:
                        errors.append(
                            f"R2 (Modal): `{owner['id']}` (`{sdir}`) alignment oasis_span {sp_txt!r} "
                            f"on `{sid}` points to wrong modal direction(s) {sorted(al_dirs)}"
                        )

        if not must_dirs:
            for r in in_scope:
                rmod = r.get("modality")
                if rmod in {"must", "must_not"}:
                    errors.append(
                        f"R2 (Modal): recommendation-only sentence `{sid}` ({sec_label}) must not "
                        f"remain under mandatory row `{r['id']}` (`{rmod}`)"
                    )
        else:
            must_owners = [r for r in in_scope if r.get("modality") in {"must", "must_not"}]
            if not must_owners:
                errors.append(
                    f"R2 (Modal): mixed sentence `{sid}` ({sec_label}) has mandatory direction(s) "
                    f"{must_dirs} with no in-scope `must`/`must_not` owner"
                )
            for mr in must_owners:
                if opposite_actor is not None and mr.get("actor") == opposite_actor:
                    errors.append(
                        f"R2 (Modal): `{mr['id']}` owns mandatory span on mixed `{sid}` "
                        f"({sec_kind}) with wrong actor `{mr.get('actor')}`, conflicts with `{expected_actor}`"
                    )
                for sp_txt, kws, al_dirs in _span_dirs(mr, sid):
                    if not any(k in oasis_tex.MUST_RFC2119 for k in kws) and any(
                        k in oasis_tex.SHOULD_RFC2119 for k in kws
                    ):
                        errors.append(
                            f"R2 (Modal): mandatory row `{mr['id']}` alignment oasis_span "
                            f"{sp_txt!r} on mixed `{sid}` points only to recommendation span {sorted(al_dirs)}"
                        )

    return {
        "recommendation_units": rec_units,
        "by_direction_disposition": by_dir_disp,
        "mixed_sentence_ids": mixed_ids,
        "qualifying_may_sentence_ids": qualifying_may_ids,
        "lowercase_should_sentence_ids": lowercase_should_ids,
        "gap_spans": gap_spans,
        "shared_sentences_count": shared_count,
    }


def verify_all(
    *,
    lean_root: Path,
    oasis_dir: Path,
    sentences_path: Path,
    requirements_path: Path,
    export_path: Path,
    oasis_issues_dir: Path | None = None,
) -> tuple[list[str], dict[str, Any]]:
    file_tok = _ACTIVE_FILE_LINES.set({})
    closure_tokens: list[
        contextvars.Token[tuple[dict[str, dict[str, Any]], dict[str, frozenset[str]]] | None]
    ] = []
    try:
        return _verify_all_impl(
            lean_root=lean_root,
            oasis_dir=oasis_dir,
            sentences_path=sentences_path,
            requirements_path=requirements_path,
            export_path=export_path,
            oasis_issues_dir=oasis_issues_dir,
            closure_tokens=closure_tokens,
        )
    finally:
        for tok in reversed(closure_tokens):
            _ACTIVE_CLOSURE_CACHE.reset(tok)
        _ACTIVE_FILE_LINES.reset(file_tok)


def _verify_all_impl(
    *,
    lean_root: Path,
    oasis_dir: Path,
    sentences_path: Path,
    requirements_path: Path,
    export_path: Path,
    oasis_issues_dir: Path | None,
    closure_tokens: list[
        contextvars.Token[tuple[dict[str, dict[str, Any]], dict[str, frozenset[str]]] | None]
    ],
) -> tuple[list[str], dict[str, Any]]:
    errors: list[str] = []

    if oasis_issues_dir is None:
        default_issues = lean_root / "docs" / "oasis-issues"
        if default_issues.is_dir():
            oasis_issues_dir = default_issues
    elif not oasis_issues_dir.is_dir():
        errors.append(f"R6 (Issue): missing oasis-issues directory `{oasis_issues_dir}`")

    # --- Load inputs ---
    if not sentences_path.is_file():
        return [
            f"R1: missing sentences.json at {sentences_path} "
            "(run `python3 -B traceability/oasis_tex.py --write`)"
        ], {}
    if not (requirements_path.is_file() or requirements_path.is_dir()):
        return [f"R2: missing requirements ledger at {requirements_path}"], {}
    if not export_path.is_file():
        return [f"R5: missing export.json at {export_path} (run `lake exe trace_export`)"], {}

    sentences_disk = _load_json_file(sentences_path)
    try:
        sentences_fresh = _extract_sentences(oasis_dir)
    except Exception as exc:  # noqa: BLE001
        return [f"R1: failed to parse OASIS sources in {oasis_dir}: {exc}"], {}

    # --- R1: Pin check ---
    if sentences_disk != sentences_fresh:
        errors.append(
            "R1 (Pin): build/sentences.json is out of sync with third_party/virtio-spec/ sources "
            "(run `python3 -B traceability/oasis_tex.py --write`)"
        )

    sections = sentences_disk.get("sections", [])
    valid_section_labels = {sec["label"] for sec in sections}
    sentences_list = sentences_disk.get("sentences", [])
    sentences_by_id: dict[str, dict[str, Any]] = {s["id"]: s for s in sentences_list}
    required_ids = {s["id"] for s in sentences_list if s.get("required")}

    try:
        req_doc = load_requirements_doc(requirements_path)
    except Exception as exc:  # noqa: BLE001
        return errors + [f"R2: failed to parse {requirements_path}: {exc}"], {}

    if req_doc.get("schema_version") != 1:
        errors.append(f"R2: requirements ledger schema_version must be 1, got {req_doc.get('schema_version')!r}")

    raw_reqs = req_doc.get("requirements", [])
    raw_ambs: dict[str, dict[str, Any]] = req_doc.get("ambiguities", {})

    export_data = _load_json_file(export_path)
    decls = export_data.get("declarations", [])
    by_name: dict[str, dict[str, Any]] = {d["name"]: d for d in decls}
    export_st = export_path.stat()
    closure_cache = _closure_cache_for_export(
        str(export_path.resolve()), export_st.st_mtime_ns, export_st.st_size
    )
    closure_tokens.append(_ACTIVE_CLOSURE_CACHE.set((by_name, closure_cache)))
    oasis_tags = export_data.get("oasisTags", [])
    cond_tags = export_data.get("oasisConditionTags", [])

    # --- R5: Kernel Hygiene, Axiom Purity & Module Purity ---
    bad_model_mods: set[str] = set()
    for mod in export_data.get("modules", []):
        if isinstance(mod, str) and (mod == "LeanVirtio.Model" or mod.startswith("LeanVirtio.Model.")):
            bad_model_mods.add(mod)
            errors.append(
                f"R5 (OASIS Purity): export contains forbidden `LeanVirtio.Model.*` module `{mod}`"
            )
    for d in decls:
        nm = d["name"]
        dmod = str(d.get("module", ""))
        if (dmod == "LeanVirtio.Model" or dmod.startswith("LeanVirtio.Model.")) and dmod not in bad_model_mods:
            bad_model_mods.add(dmod)
            errors.append(
                f"R5 (OASIS Purity): declaration `{nm}` originates from forbidden module `{dmod}`"
            )
        bad_ax = [a for a in d.get("axioms", []) if a not in ALLOWED_AXIOMS]
        if bad_ax:
            errors.append(f"R5 (Hygiene): declaration `{nm}` depends on disallowed axioms {bad_ax}")
        if d.get("usesNativeDecide"):
            errors.append(
                f"R5 (Hygiene): declaration `{nm}` uses `native_decide` (`_native` / `Lean.trustCompiler` / `ofReduceBool`)"
            )
        if d.get("isPartial"):
            errors.append(f"R5 (Hygiene): declaration `{nm}` is `partial`")
        if d.get("isUnsafe"):
            errors.append(f"R5 (Hygiene): declaration `{nm}` is `unsafe`")
        if d.get("isExtern"):
            errors.append(f"R5 (Hygiene): declaration `{nm}` is `@[extern]`")
        if d.get("implementedBy") is not None:
            errors.append(
                f"R5 (Hygiene): declaration `{nm}` uses `@[implemented_by {d['implementedBy']}]`"
            )

    # Index @[oasis] tags by reqId -> role -> list[decl]
    tags_by_req: dict[str, dict[str, list[str]]] = {}
    for tag in oasis_tags:
        rid = tag["reqId"]
        role = tag["role"]
        decl_nm = tag["decl"]
        if decl_nm not in by_name:
            errors.append(f"R2: @[oasis] tag on `{decl_nm}` missing from declarations table")
            continue
        tags_by_req.setdefault(rid, {}).setdefault(role, []).append(decl_nm)

    cond_by_feature: dict[str, list[str]] = {}
    for c in cond_tags:
        cond_by_feature.setdefault(c["feature"], []).append(c["decl"])

    # Every compiled specification leaf module (excluding umbrellas, `Core.Attr`, `Proofs`,
    # and `Ambiguities`) must carry at least one `@[oasis]` or `@[oasis_condition]` tag.
    spec_modules = sorted(
        {
            str(m)
            for m in (
                list(export_data.get("modules", []))
                + [d.get("module", "") for d in decls]
            )
            if isinstance(m, str) and _is_spec_module(m)
        }
    )
    tagged_modules = {
        by_name[t["decl"]]["module"]
        for t in oasis_tags
        if t.get("decl") in by_name
    } | {
        by_name[c["decl"]]["module"]
        for c in cond_tags
        if c.get("decl") in by_name
    }
    for smod in spec_modules:
        if smod not in tagged_modules:
            errors.append(
                f"R2 (OASIS Purity): compiled module `{smod}` has zero @[oasis] / @[oasis_condition] tags"
            )

    # --- R2: Exhaustiveness & Schema Validation ---
    reqs_by_id: dict[str, dict[str, Any]] = {}
    covered_sentences: set[str] = set()

    for r in raw_reqs:
        rid = r.get("id", "")
        if not rid or not isinstance(rid, str):
            errors.append("R2: requirement entry missing string `id`")
            continue
        if ".host." in rid:
            errors.append(f"R2 (OASIS Purity): requirement id `{rid}` contains forbidden `.host.` namespace")
        if rid in reqs_by_id:
            errors.append(f"R2: duplicate requirement id `{rid}`")
            continue
        reqs_by_id[rid] = r

        actor = r.get("actor")
        modality = r.get("modality")
        disp = r.get("disposition")
        if actor not in VALID_ACTORS:
            errors.append(f"R2: `{rid}` has invalid actor {actor!r}")
        if modality not in VALID_MODALITIES:
            errors.append(f"R2: `{rid}` has invalid modality {modality!r}")
        if disp not in VALID_DISPOSITIONS:
            errors.append(f"R2: `{rid}` has invalid disposition {disp!r}")

        sids = r.get("sentence_ids", [])
        if not isinstance(sids, list) or not sids:
            errors.append(f"R2: `{rid}` must have non-empty `sentence_ids`")
        else:
            for sid in sids:
                if sid not in sentences_by_id:
                    errors.append(f"R2: `{rid}` references non-existent sentence_id `{sid}`")
                else:
                    covered_sentences.add(sid)

        if disp in {"formalized", "implied", "interpretation"}:
            if not str(r.get("summary", "")).strip():
                errors.append(f"R2: `{rid}` ({disp}) must provide a non-empty `summary`")
        elif disp in {"gap", "out-of-scope"}:
            if not str(r.get("rationale", "")).strip():
                errors.append(f"R2: `{rid}` ({disp}) must provide a non-empty `rationale`")
            if rid in tags_by_req:
                errors.append(
                    f"R2: `{rid}` has disposition `{disp}` yet carries @[oasis] Lean tags {tags_by_req[rid]}"
                )

    uncovered_required = sorted(required_ids - covered_sentences)
    for sid in uncovered_required:
        s_obj = sentences_by_id[sid]
        errors.append(
            f"R2 (Exhaustive): required sentence `{sid}` ({s_obj['section_label']}) is not mapped in requirements ledger: {s_obj['text']!r}"
        )

    for rid in sorted(tags_by_req):
        if rid not in reqs_by_id:
            errors.append(f"R2: Lean @[oasis \"{rid}\"] tag has no matching entry in requirements ledger")

    # Verify 1-to-1 parity between pinned Chapter 5 OASIS device specs, `DEVICE_DOMAINS`, and
    # the requirements ledger so a new device cannot be partially wired or silently omitted.
    pinned_device_slugs = {
        fname.split("/", 2)[1]
        for fname in oasis_tex.OASIS_PIN["files"]
        if fname.startswith("device-types/") and fname.endswith("/description.tex")
    }
    if pinned_device_slugs != set(DEVICE_DOMAINS):
        errors.append(
            f"R2 (DeviceParity): OASIS_PIN device specs {sorted(pinned_device_slugs)} "
            f"!= DEVICE_DOMAINS {sorted(DEVICE_DOMAINS)}"
        )
    req_domains = {_classify_domain_and_layer(rid)[0] for rid in reqs_by_id}
    for dev_dom in sorted(DEVICE_DOMAINS):
        if dev_dom not in req_domains:
            errors.append(
                f"R2 (DeviceParity): canonical device domain `{dev_dom}` has zero requirements in traceability/ledgers/"
            )

    # --- R3 (Role Completeness & Constant Kind Soundness) & R4 (Feature Condition Soundness) ---
    # A Prop structure's projections also have kind `thm`, but are not authored claims.
    obligations: dict[str, list[str]] = {}
    for t in oasis_tags:
        if t["role"] == "obligation":
            obligations.setdefault(t["decl"], []).append(t["reqId"])
    for d in decls:
        if d.get("isHelper") and (d["kind"] != "thm" or d.get("isPrivate")):
            errors.append(f"R3 (Roles): @[oasis_helper] requires a public theorem, got `{d['name']}`")
        if d["kind"] != "thm" or not d.get("lineStart") or d.get("isProjection"):
            continue
        if d.get("isInternal") or d.get("isPrivate"):
            continue
        mod = str(d.get("module", ""))
        is_rc11 = mod == "LeanVirtio.RC11" or mod.startswith("LeanVirtio.RC11.")
        bindings = obligations.get(d["name"], [])
        if d.get("isHelper") is True:
            if bindings:
                errors.append(f"R3 (Roles): helper `{d['name']}` cannot claim obligations {bindings}")
        elif len(bindings) > 1 or (not bindings and not is_rc11):
            errors.append(f"R3 (Roles): public theorem `{d['name']}` needs exactly one obligation or @[oasis_helper], got {bindings}")
    for t in oasis_tags:
        role = t.get("role")
        dname = t.get("decl")
        rid = t.get("reqId")
        if dname in by_name:
            dkind = by_name[dname].get("kind")
            if role in THEOREM_ROLES and dkind != "thm":
                errors.append(
                    f"R3 (Roles): `@[oasis \"{rid}\" {role}]` on `{dname}` requires a `theorem` (`kind == 'thm'`), got `{dkind}`"
                )
            elif role == "obligation" and (by_name[dname].get("isPrivate") or by_name[dname].get("isInternal")
                                           or by_name[dname].get("isProjection")):
                errors.append(f"R3 (Roles): obligation `{dname}` of `{rid}` must be public")
            elif role == "witness" and obligations.get(dname):
                errors.append(
                    f"R3 (Roles): witness `{dname}` of `{rid}` cannot also claim obligations {obligations[dname]}"
                )
            elif role in {"definition", "decision"} and dkind in {"thm", "axiom"}:
                errors.append(
                    f"R3 (Roles): `@[oasis \"{rid}\" {role}]` on `{dname}` cannot target a `{dkind}`"
                )
            elif dkind == "axiom":
                errors.append(
                    f"R3 (Roles): `@[oasis \"{rid}\" {role}]` on `{dname}` cannot target an `axiom`"
                )

    # A second row for the same sentence, actor, and modality can describe a
    # checker or an invariant. Do not duplicate its theorem, or claim the
    # behavior of an explicit gap for that same actor and modality.
    claimed_or_deferred = {
        (sid, row.get("actor"), row.get("modality"))
        for rid, row in reqs_by_id.items()
        if tags_by_req.get(rid, {}).get("obligation") or row.get("disposition") == "gap"
        for sid in row.get("sentence_ids", [])
    }
    for rid, r in sorted(reqs_by_id.items()):
        disp = r.get("disposition")
        role_map = tags_by_req.get(rid, {})
        if (disp in {"formalized", "implied"} and not role_map.get("obligation")
                and r.get("modality") in NORMATIVE_WITNESS_MODALITIES | RECOMMENDED_WITNESS_MODALITIES):
            # Chapter 7 conformance lists refer back to the individual device clauses.
            actor, modality = r.get("actor"), r.get("modality")
            unclaimed = [
                sid for sid in r.get("sentence_ids", [])
                if (sid, actor, modality) not in claimed_or_deferred
                and not sid.partition(":")[0].endswith("-conformance.tex")
            ]
            if unclaimed:
                errors.append(f"R3 (Roles): `{rid}` lacks a public obligation for {unclaimed}")

        defs_in_req = [d for d in role_map.get("definition", []) if d in by_name]
        decs_in_req = [dc for dc in role_map.get("decision", []) if dc in by_name]
        # Count references in the public statement, never dependencies of its proof.
        targets = set(defs_in_req + decs_in_req + role_map.get("interpretation", []))
        for name in role_map.get("obligation", []):
            if not targets.intersection(_reachable_closure(by_name[name].get("typeDeps", []), by_name)):
                errors.append(f"R3 (ObligationLink): `{name}` does not reference a model symbol of `{rid}`")
        refs_in_req = [rf for rf in role_map.get("refinement", []) if rf in by_name]
        ref_reaches = {
            rf: _reachable_closure(list(by_name[rf].get("typeDeps", ())), by_name)
            for rf in refs_in_req
        }
        union_ref_reach = set().union(*ref_reaches.values()) if ref_reaches else set()
        def_reach = _reachable_closure(defs_in_req, by_name) if defs_in_req else set()

        bridged_decs = {
            dc for dc in decs_in_req
            if dc in union_ref_reach or dc in def_reach
        }

        if disp in {"formalized", "implied"}:
            has_def = bool(role_map.get("definition"))
            has_ref = bool(role_map.get("refinement"))
            has_wit = bool(role_map.get("witness"))
            if not has_def:
                errors.append(f"R3 (Roles): `{rid}` ({disp}) is missing an `@[oasis \"{rid}\" definition]` declaration")
            if not has_ref:
                errors.append(f"R3 (Roles): `{rid}` ({disp}) is missing an `@[oasis \"{rid}\" refinement]` theorem")
            if not has_wit:
                errors.append(f"R3 (Roles): `{rid}` ({disp}) is missing an `@[oasis \"{rid}\" witness]` declaration")
            for i_sym in role_map.get("interpretation", []):
                errors.append(
                    f"R3 (Roles): `{rid}` ({disp}) must not carry `@[oasis \"{rid}\" interpretation]` (`{i_sym}`); "
                    "formalized/implied requirements must bridge all declarations via `definition`/`decision`/`refinement`"
                )
            dec_reach = _reachable_closure(decs_in_req, by_name) if decs_in_req else set()
            for d_sym in defs_in_req:
                if ref_reaches and d_sym not in union_ref_reach:
                    errors.append(
                        f"R3 (UnbridgedDef): `{rid}` `definition` `{d_sym}` is not referenced in the statement closure of any `refinement` theorem of `{rid}`"
                    )
                elif decs_in_req and d_sym not in dec_reach:
                    if not any(d_sym in rc and (rc & set(decs_in_req)) for rc in ref_reaches.values()):
                        errors.append(
                            f"R3 (RefinementLink): `{rid}` `definition` `{d_sym}` is not bridged to any `decision` symbol ({decs_in_req}) by a `refinement` theorem of `{rid}`"
                        )
            for dc_sym in decs_in_req:
                if ref_reaches and dc_sym not in bridged_decs:
                    errors.append(
                        f"R3 (UnbridgedDecision): `{rid}` `decision` `{dc_sym}` is not referenced in the statement closure of any `refinement` theorem or `definition` of `{rid}`"
                    )
            for rf, rc in ref_reaches.items():
                if (defs_in_req or decs_in_req) and not (rc & (set(defs_in_req) | set(decs_in_req))):
                    errors.append(
                        f"R3 (RefinementLink): `{rid}` `refinement` `{rf}` does not reference any `definition` or `decision` symbol of `{rid}`"
                    )
        elif disp == "interpretation":
            if not (role_map.get("interpretation") or role_map.get("definition")):
                errors.append(
                    f"R3 (Roles): `{rid}` (interpretation) is missing an `@[oasis \"{rid}\" interpretation]` declaration"
                )

        # --- R3b: Paired Positive / Minimal-Violation Negative Witnesses & Write-Confinement Obligations ---
        modality = r.get("modality")
        if disp in {"formalized", "implied"}:
            bound_roots = defs_in_req + (
                [dc for dc in decs_in_req if dc in bridged_decs] if ref_reaches else decs_in_req
            )
        else:
            bound_roots = (
                role_map.get("definition", [])
                + role_map.get("decision", [])
                + role_map.get("interpretation", [])
            )
        direct_targets: set[str] = set()
        for rt in bound_roots:
            if rt not in by_name:
                continue
            if by_name[rt].get("kind") != "thm":
                direct_targets.add(rt)
            else:
                for td in by_name[rt].get("typeDeps", ()):
                    if td.startswith("LeanVirtio.") and td not in GENERIC_CLOSURE_TYPES:
                        direct_targets.add(td)
        pos_wit_raw = r.get("positive_witnesses")
        neg_wit_raw = r.get("negative_witnesses")
        wc_obl_raw = r.get("write_confinement_obligation")
        wc_thms_raw = r.get("write_confinement_theorems")
        needs_paired_witnesses = disp in IN_SCOPE_DISPOSITIONS and (
            modality in NORMATIVE_WITNESS_MODALITIES
            or (disp in {"formalized", "implied"} and modality in RECOMMENDED_WITNESS_MODALITIES)
            or pos_wit_raw is not None
            or neg_wit_raw is not None
        )

        if disp in {"gap", "out-of-scope"}:
            for fld_nm, val in (
                ("positive_witnesses", pos_wit_raw),
                ("negative_witnesses", neg_wit_raw),
                ("write_confinement_obligation", wc_obl_raw),
                ("write_confinement_theorems", wc_thms_raw),
            ):
                if val:
                    errors.append(f"R3 (Witnesses): `{rid}` ({disp}) must not declare `{fld_nm}`")

        def _validate_witness_list(field_name: str, raw_val: Any, required: bool) -> list[str]:
            if raw_val is None:
                if required:
                    errors.append(
                        f"R3 (Witnesses): `{rid}` ({disp}, modality={modality}) must declare non-empty `{field_name}`"
                    )
                return []
            if not isinstance(raw_val, list) or not all(isinstance(x, str) and x.strip() for x in raw_val):
                errors.append(f"R3 (Witnesses): `{rid}` `{field_name}` must be a list of non-empty declaration names")
                return []
            if required and not raw_val:
                errors.append(
                    f"R3 (Witnesses): `{rid}` ({disp}, modality={modality}) must declare non-empty `{field_name}`"
                )
                return []
            if len(set(raw_val)) != len(raw_val):
                errors.append(f"R3 (Witnesses): `{rid}` `{field_name}` contains duplicate entries")
            valid_names: list[str] = []
            for wname in raw_val:
                if wname not in by_name:
                    errors.append(
                        f"R3 (Witnesses): `{rid}` `{field_name}` references unknown declaration `{wname}`"
                    )
                    continue
                wd = by_name[wname]
                if wd.get("isInternal") or _is_auto_child(wname):
                    errors.append(
                        f"R3 (Witnesses): `{rid}` `{field_name}` `{wname}` cannot be an internal/auto-generated declaration"
                    )
                    continue
                if wd.get("kind") != "thm":
                    errors.append(
                        f"R3 (Witnesses): `{rid}` `{field_name}` `{wname}` requires `kind == 'thm'`, got `{wd.get('kind')}`"
                    )
                    continue
                if field_name != "write_confinement_theorems" and obligations.get(wname):
                    errors.append(
                        f"R3 (Witnesses): `{rid}` `{field_name}` `{wname}` cannot also claim obligations {obligations[wname]}"
                    )
                w_reach = _reachable_closure(list(wd.get("typeDeps", ())), by_name)
                allowed_targets = (
                    direct_targets | WRITE_FRAME_PRIMITIVES | {"LeanVirtio.GuestRange.disjoint"}
                    if field_name == "write_confinement_theorems"
                    else direct_targets
                )
                if allowed_targets and not (w_reach & allowed_targets):
                    errors.append(
                        f"R3 (Witnesses): `{rid}` `{field_name}` `{wname}` statement does not reference any symbol bound to `{rid}` ({sorted(allowed_targets)})"
                    )
                    continue
                valid_names.append(wname)
            return valid_names

        pos_wit = _validate_witness_list("positive_witnesses", pos_wit_raw, needs_paired_witnesses)
        neg_wit = _validate_witness_list("negative_witnesses", neg_wit_raw, needs_paired_witnesses)
        overlap_wit = sorted(set(pos_wit) & set(neg_wit))
        if overlap_wit:
            errors.append(
                f"R3 (Witnesses): `{rid}` has overlapping `positive_witnesses` and `negative_witnesses`: {overlap_wit}"
            )
        _check_witness_polarity(rid, pos_wit, neg_wit, by_name, errors)

        is_write_prohibition = rid in WRITE_PROHIBITION_REQS
        wc_thms = _validate_witness_list("write_confinement_theorems", wc_thms_raw, is_write_prohibition)
        if is_write_prohibition:
            if not isinstance(wc_obl_raw, str) or wc_obl_raw.strip() != "device_writes_confined":
                errors.append(
                    f"R3 (WriteConfinement): `{rid}` must declare `write_confinement_obligation = \"device_writes_confined\"`"
                )
            wc_union: set[str] = set()
            for wname in wc_thms:
                wc_union |= _reachable_closure(list(by_name[wname].get("typeDeps", ())), by_name)
            if wc_thms and not (wc_union & WRITE_FRAME_PRIMITIVES):
                errors.append(
                    f"R3 (WriteConfinement): `{rid}` `write_confinement_theorems` must reference at least one write primitive in {sorted(WRITE_FRAME_PRIMITIVES)}"
                )
            if wc_thms and "LeanVirtio.GuestRange.disjoint" not in wc_union:
                errors.append(
                    f"R3 (WriteConfinement): `{rid}` `write_confinement_theorems` must reference `LeanVirtio.GuestRange.disjoint`"
                )

        feat_gate = str(r.get("feature_gate", "")).strip()
        if feat_gate and disp in {"formalized", "implied", "interpretation"}:
            feat_name = feat_gate.lstrip("!")
            cond_decls = cond_by_feature.get(feat_name, [])
            if not cond_decls:
                errors.append(
                    f"R4 (Conditions): `{rid}` specifies feature_gate={feat_gate!r} "
                    f"with no matching `@[oasis_condition \"{feat_name}\"]` in Lean"
                )
            else:
                # Only count `decision` roots that are bridged by a `refinement` theorem or
                # `definition` when `refinement` theorems exist, preventing unreferenced
                # `decision` tags from smuggling `feature_gate` reachability.
                if ref_reaches:
                    r4_bridged_decs = [
                        dc for dc in decs_in_req if dc in union_ref_reach or dc in def_reach
                    ]
                else:
                    r4_bridged_decs = role_map.get("decision", [])
                if disp in {"formalized", "implied"}:
                    roots = role_map.get("definition", []) + r4_bridged_decs
                else:
                    roots = (
                        role_map.get("definition", [])
                        + r4_bridged_decs
                        + role_map.get("interpretation", [])
                    )
                reach = _reachable_closure(roots, by_name)
                if not any(cd in reach for cd in cond_decls):
                    errors.append(
                        f"R4 (Conditions): `{rid}` specifies feature_gate={feat_gate!r}, "
                        f"yet none of {cond_decls} appear in the dependency closure of {roots}"
                    )

    # --- R6: Exact Section & Issue Slug Resolution ---
    oasis_full_sections = _extract_oasis_full_sections(oasis_dir)
    extended_valid_sections = valid_section_labels | oasis_full_sections

    for d in decls:
        doc = d.get("docString") or ""
        mod_str = str(d.get("module") or "")
        is_extended = _is_transport_module(mod_str) or _is_device_module(mod_str)
        for sec_ref in SECTION_RE.findall(doc):
            allowed = (
                valid_section_labels
                if (not is_extended or sec_ref.startswith(("§2.7", "§2.8")))
                else extended_valid_sections
            )
            if sec_ref not in allowed:
                errors.append(
                    f"R6 (Section): docstring of `{d['name']}` ({d['module']}) cites non-existent OASIS section `{sec_ref}`"
                )

    for rel_p, lineno, sec_ref in _scan_lean_source_section_refs(lean_root):
        is_extended = _is_transport_source(rel_p) or _is_device_source(rel_p)
        allowed = (
            valid_section_labels
            if (not is_extended or sec_ref.startswith(("§2.7", "§2.8")))
            else extended_valid_sections
        )
        if sec_ref not in allowed:
            errors.append(
                f"R6 (Section): {rel_p}:{lineno} cites non-existent OASIS section `{sec_ref}`"
            )

    _check_readme_section_refs(
        lean_root / "README.md",
        valid_section_labels,
        extended_valid_sections,
        errors,
    )

    for rid, r in sorted(reqs_by_id.items()):
        for field in ("title", "summary", "rationale"):
            val = str(r.get(field, ""))
            for sec_ref in SECTION_RE.findall(val):
                if not _is_valid_oasis_section(sec_ref, valid_section_labels, extended_valid_sections):
                    errors.append(
                        f"R6 (Section): requirement `{rid}`.{field} cites non-existent OASIS section `{sec_ref}`"
                    )
        slug = str(r.get("oasis_issue_slug", "")).strip()
        if r.get("disposition") == "implied" and not slug:
            errors.append(f"R6 (Issue): implied requirement `{rid}` must declare `oasis_issue_slug`")
        if slug and oasis_issues_dir is not None and oasis_issues_dir.is_dir():
            issue_file = oasis_issues_dir / f"{slug}.md"
            if not issue_file.is_file():
                errors.append(f"R6 (Issue): `{rid}` references missing OASIS issue `{issue_file}`")

    # --- R7: Bidirectional Ambiguity Tracking ---
    amb_decl_roots: set[str] = set()
    for amb_id, amb in sorted(raw_ambs.items()):
        for sec_ref in amb.get("sections", []):
            if not _is_valid_oasis_section(sec_ref, valid_section_labels, extended_valid_sections):
                errors.append(f"R6 (Section): ambiguity `{amb_id}` cites invalid section `{sec_ref}`")
        slug = str(amb.get("oasis_issue_slug", "")).strip()
        if slug and oasis_issues_dir is not None and oasis_issues_dir.is_dir():
            if not (oasis_issues_dir / f"{slug}.md").is_file():
                errors.append(f"R6 (Issue): ambiguity `{amb_id}` references missing `{slug}.md`")
        linked = amb.get("linked_requirements", [])
        if not linked:
            errors.append(f"R7 (Ambiguity): `{amb_id}` must link to at least one requirement")
        for rid in linked:
            if rid not in reqs_by_id:
                errors.append(f"R7 (Ambiguity): `{amb_id}` links to unknown requirement `{rid}`")
            elif amb_id not in reqs_by_id[rid].get("ambiguity_ids", []):
                errors.append(
                    f"R7 (Ambiguity): `{amb_id}` lists `{rid}` in linked_requirements, "
                    f"missing reciprocal `{amb_id}` in `{rid}.ambiguity_ids`"
                )
        raw_amb_decls = amb.get("declarations")
        if raw_amb_decls is not None:
            if not isinstance(raw_amb_decls, list) or not all(
                isinstance(x, str) and x.strip() for x in raw_amb_decls
            ):
                errors.append(
                    f"R7 (Ambiguity): `{amb_id}` `declarations` must be a list of declaration names"
                )
            else:
                if len(set(raw_amb_decls)) != len(raw_amb_decls):
                    errors.append(f"R7 (Ambiguity): `{amb_id}` `declarations` contains duplicate entries")
                for dnm in raw_amb_decls:
                    if dnm not in by_name:
                        errors.append(
                            f"R7 (Ambiguity): `{amb_id}` `declarations` references unknown declaration `{dnm}`"
                        )
                    elif by_name[dnm].get("isInternal") or _is_auto_child(dnm):
                        errors.append(
                            f"R7 (Ambiguity): `{amb_id}` `declarations` `{dnm}` cannot be internal/auto-generated"
                        )
                    else:
                        amb_decl_roots.add(dnm)

    for rid, r in sorted(reqs_by_id.items()):
        amb_ids = r.get("ambiguity_ids", [])
        if r.get("disposition") == "interpretation" and not amb_ids:
            errors.append(f"R7 (Ambiguity): interpretation requirement `{rid}` must link to `[ambiguities]`")
        for amb_id in amb_ids:
            if amb_id not in raw_ambs:
                errors.append(f"R7 (Ambiguity): `{rid}` references unknown ambiguity `{amb_id}`")
            elif rid not in raw_ambs[amb_id].get("linked_requirements", []):
                errors.append(
                    f"R7 (Ambiguity): `{rid}` lists `{amb_id}`, missing reciprocal `{rid}` in `{amb_id}.linked_requirements`"
                )

    # --- R8 / R9 / R10 / R11 inputs: .ilean references, symbol index, rich display, glossary, flows ---
    active_modules = frozenset(d["module"] for d in by_name.values() if d.get("module")) or None
    ilean_errors, usages = _load_ilean_refs(lean_root, active_modules=active_modules)
    errors.extend(ilean_errors)
    bound_decls = sorted({d for rm in tags_by_req.values() for ds in rm.values() for d in ds})
    resolved_flows, flow_covered_sentences, flow_roots = _check_flows(
        req_doc.get("flows"),
        reqs_by_id,
        sentences_by_id,
        valid_section_labels,
        by_name,
        usages,
        lean_root,
        errors,
        full_valid_sections=extended_valid_sections,
    )
    # --- R13: Temporal / Causal Flow-Ordering Closure ---
    r13_errors, _ = spec_structure.check_temporal_flow_closure(
        sentences_disk, req_doc, export_data
    )
    errors.extend(r13_errors)
    valid_flow_ids = {fl["id"] for fl in resolved_flows}
    for amb_id, amb in sorted(raw_ambs.items()):
        raw_linked_flows = amb.get("linked_flows")
        if raw_linked_flows is not None:
            if not isinstance(raw_linked_flows, list) or not all(
                isinstance(x, str) and x.strip() for x in raw_linked_flows
            ):
                errors.append(f"R7 (Ambiguity): `{amb_id}` `linked_flows` must be a list of flow IDs")
            else:
                if len(set(raw_linked_flows)) != len(raw_linked_flows):
                    errors.append(f"R7 (Ambiguity): `{amb_id}` `linked_flows` contains duplicate entries")
                for fid in raw_linked_flows:
                    if fid not in valid_flow_ids:
                        errors.append(
                            f"R7 (Ambiguity): `{amb_id}` `linked_flows` references unknown flow `{fid}`"
                        )

    r3b_roots: set[str] = set()
    for r in raw_reqs:
        for fld in ("positive_witnesses", "negative_witnesses", "write_confinement_theorems"):
            raw_list = r.get(fld)
            if isinstance(raw_list, list):
                for w in raw_list:
                    if isinstance(w, str) and w in by_name:
                        r3b_roots.add(w)

    spec_roots: list[str] = []
    thm_roots: list[str] = []
    for tag in oasis_tags:
        decl_name = tag["decl"]
        if decl_name not in by_name:
            continue
        if tag["role"] in DEFINITION_ROLES:
            spec_roots.append(decl_name)
        elif tag["role"] in THEOREM_ROLES:
            thm_roots.append(decl_name)
    for ctag in cond_tags:
        decl_name = ctag["decl"]
        if decl_name in by_name:
            spec_roots.append(decl_name)

    thm_stmt_deps: list[str] = []
    for tname in set(thm_roots) | r3b_roots:
        thm_stmt_deps.extend(by_name[tname].get("typeDeps", ()))

    full_closure = _reachable_closure(spec_roots + thm_stmt_deps, by_name)
    trust_surface_names = {by_name[nm]["userName"] for nm in full_closure}
    theorem_surface_names = {by_name[nm]["userName"] for nm in thm_roots}
    witness_surface_names = {by_name[nm]["userName"] for nm in r3b_roots}
    locked_decl_names = trust_surface_names | theorem_surface_names | witness_surface_names
    lock_surface_by_name: dict[str, str] = {}
    for nm_u in witness_surface_names:
        lock_surface_by_name[nm_u] = "witness"
    for nm_u in theorem_surface_names:
        lock_surface_by_name[nm_u] = "theorem"
    for nm_u in trust_surface_names:
        lock_surface_by_name[nm_u] = "trust"

    index_members, index_parents = _symbol_index_members(
        sorted(set(bound_decls) | flow_roots | r3b_roots | amb_decl_roots),
        by_name,
    )
    refs_by_parent = _build_refs_by_parent(usages, index_members, by_name=by_name)
    for fobj in resolved_flows:
        role_names = fobj.pop("_role_names")
        res_froles: dict[str, list[dict[str, Any]]] = {}
        for role_key, names_list in role_names.items():
            items = [
                _decl_view(
                    lean_root,
                    by_name[dnm],
                    refs_by_parent,
                    lock_surface_by_name=lock_surface_by_name,
                )
                for dnm in names_list
            ]
            if items:
                res_froles[role_key] = items
        fobj["roles"] = res_froles
        fobj["has_iff"] = any(d.get("shape") == "iff" for d in res_froles.get("refinement", []))
    sentences_display = _check_rich_display(oasis_dir, sentences_by_id, errors)
    try:
        sentences_ordinals = _extract_list_ordinals(oasis_dir)
    except Exception as exc:  # noqa: BLE001
        errors.append(f"R9 (Display): failed to derive enumerate ordinals: {exc}")
        sentences_ordinals = {}
    for ord_sid in sorted(set(sentences_ordinals) - set(sentences_by_id)):
        errors.append(f"R9 (Display): enumerate ordinal for `{ord_sid}` has no unit in sentences.json")
    glossary = _check_glossary(req_doc, by_name, sentences_list, errors)
    vectors_by_decl = _load_test_vectors(lean_root, by_name, errors)
    diagnostics: list[str] = []

    # --- Build rich resolved trace payload for viewer & docs ---
    disp_counts: dict[str, int] = {k: 0 for k in sorted(VALID_DISPOSITIONS)}
    req_sent_disps: dict[str, set[str]] = {}

    aligned_required: set[str] = set()
    resolved_reqs: list[dict[str, Any]] = []
    for r in raw_reqs:
        rid = r["id"]
        disp = r["disposition"]
        disp_counts[disp] = disp_counts.get(disp, 0) + 1

        res_sentences = []
        for sid in r.get("sentence_ids", []):
            if sid in sentences_by_id:
                sobj = sentences_by_id[sid]
                res_sentences.append(sobj)
                if sobj.get("required"):
                    req_sent_disps.setdefault(sid, set()).add(disp)

        role_map = tags_by_req.get(rid, {})
        res_roles: dict[str, list[dict[str, Any]]] = {}
        for role in ALL_ROLES:
            dnames = sorted(set(role_map.get(role, [])))
            items = [
                _decl_view(
                    lean_root,
                    by_name[dnm],
                    refs_by_parent,
                    lock_surface_by_name=lock_surface_by_name,
                )
                for dnm in dnames
            ]
            if items:
                res_roles[role] = items

        alignment = _check_alignments(r, role_map, sentences_by_id, by_name, usages, lean_root, errors)
        for a in alignment:
            if a["sentence_id"] in required_ids:
                aligned_required.add(a["sentence_id"])
        feat_gate = str(r.get("feature_gate", "")).strip()
        reached_conds: list[str] = []
        if feat_gate:
            roots = role_map.get("definition", []) + role_map.get("decision", []) + role_map.get("interpretation", [])
            reach = _reachable_closure(roots, by_name)
            reached_conds = sorted(cd for cd in cond_by_feature.get(feat_gate.lstrip("!"), []) if cd in reach)
        evidence = _requirement_evidence(role_map, by_name, reached_conds)
        for ref in evidence["refinements"]:
            if ref["references"] == "none":
                errors.append(
                    f"R3 (RefinementLink): refinement `{ref['name']}` of `{rid}` references neither its `Prop` nor its `decision`"
                )
        if disp in {"formalized", "implied"} and role_map.get("decision") and role_map.get("refinement"):
            ref_roots = [td for rnm in role_map.get("refinement", []) for td in by_name[rnm].get("typeDeps", ())]
            ref_reach = _reachable_closure(ref_roots, by_name)
            for def_nm in role_map.get("definition", []):
                if def_nm not in ref_reach:
                    errors.append(
                        f"R3 (UnbridgedDef): definition `{def_nm}` of `{rid}` is not referenced in the dependency closure of any `@[oasis \"{rid}\" refinement]` theorem"
                    )

        primary_sec = res_sentences[0]["section_label"] if res_sentences else ""
        domain, layer = _classify_domain_and_layer(rid)

        pos_wit_views = [
            _decl_view(
                lean_root,
                by_name[w],
                refs_by_parent,
                with_refs=True,
                lock_surface_by_name=lock_surface_by_name,
            )
            for w in (r.get("positive_witnesses") or [])
            if isinstance(w, str) and w in by_name
        ]
        neg_wit_views = [
            _decl_view(
                lean_root,
                by_name[w],
                refs_by_parent,
                with_refs=True,
                lock_surface_by_name=lock_surface_by_name,
            )
            for w in (r.get("negative_witnesses") or [])
            if isinstance(w, str) and w in by_name
        ]
        wc_thm_views = [
            _decl_view(
                lean_root,
                by_name[w],
                refs_by_parent,
                with_refs=True,
                lock_surface_by_name=lock_surface_by_name,
            )
            for w in (r.get("write_confinement_theorems") or [])
            if isinstance(w, str) and w in by_name
        ]

        resolved_reqs.append(
            {
                "id": rid,
                "domain": domain,
                "layer": layer,
                "primary_section": primary_sec,
                "title": r["title"],
                "actor": r["actor"],
                "modality": r["modality"],
                "disposition": disp,
                "feature_gate": r.get("feature_gate", ""),
                "ambiguity_ids": r.get("ambiguity_ids", []),
                "oasis_issue_slug": r.get("oasis_issue_slug", ""),
                "summary": r.get("summary", ""),
                "rationale": r.get("rationale", ""),
                "sentences": res_sentences,
                "roles": res_roles,
                "positive_witnesses": pos_wit_views,
                "negative_witnesses": neg_wit_views,
                "write_confinement_obligation": r.get("write_confinement_obligation", ""),
                "write_confinement_theorems": wc_thm_views,
                "alignment": alignment,
                "evidence": evidence,
            }
        )

    req_sent_by_disp: dict[str, set[str]] = {k: set() for k in sorted(VALID_DISPOSITIONS)}
    for sid, disps in req_sent_disps.items():
        chosen = next((d for d in SHARED_SENTENCE_DISP_ORDER if d in disps), None)
        if chosen is not None:
            req_sent_by_disp[chosen].add(sid)

    modal_coverage = _check_modal_span_coverage(sentences_by_id, required_ids, reqs_by_id, errors)

    # --- Symbol index (closure + structure children), docstring diagnostics ---
    bound_req_roles: dict[str, list[dict[str, str]]] = {}
    for rid_, rm in tags_by_req.items():
        for role, ds in rm.items():
            for d in ds:
                bound_req_roles.setdefault(d, []).append({"req": rid_, "role": role})
    symbol_index: dict[str, dict[str, Any]] = {}
    for nm in sorted(index_members):
        view = _decl_view(
            lean_root,
            by_name[nm],
            refs_by_parent,
            lock_surface_by_name=lock_surface_by_name,
        )
        view["bound_requirements"] = sorted(bound_req_roles.get(nm, []), key=lambda x: (x["req"], x["role"]))
        is_proj = nm in index_parents and by_name[nm].get("kind") != "ctor"
        parent_nm = index_parents.get(nm)
        view["is_projection"] = is_proj
        view["parent"] = parent_nm
        if (
            is_proj
            and parent_nm is not None
            and not view.get("refs")
            and isinstance(view.get("line_start"), int)
            and isinstance(view.get("line_end"), int)
        ):
            ls_p, le_p = view["line_start"], view["line_end"]
            view["refs"] = [
                r
                for r in refs_by_parent.get(parent_nm, ())
                if ls_p <= r["line"] and r["end_line"] <= le_p
            ]
        view["in_trust_surface"] = by_name[nm]["userName"] in trust_surface_names
        symbol_index[nm] = view
    missing_doc_bound = sorted(d for d in bound_decls if not (by_name[d].get("docString") or "").strip())
    missing_doc_index = sorted(d for d in index_members if not (by_name[d].get("docString") or "").strip())
    for d in missing_doc_bound:
        diagnostics.append(f"missing-docstring: bound declaration `{d}`")
    unique_ref = {d for rm in tags_by_req.values() for d in rm.get("refinement", [])}
    unique_ref_iff = {d for d in unique_ref if by_name[d].get("shape") == "iff"}
    paired_must_reqs = [
        rq
        for rq in resolved_reqs
        if rq["disposition"] in IN_SCOPE_DISPOSITIONS
        and rq["modality"] in NORMATIVE_WITNESS_MODALITIES
        and rq["positive_witnesses"]
        and rq["negative_witnesses"]
    ]
    paired_should_reqs = [
        rq
        for rq in resolved_reqs
        if rq["disposition"] in {"formalized", "implied"}
        and rq["modality"] in RECOMMENDED_WITNESS_MODALITIES
        and rq["positive_witnesses"]
        and rq["negative_witnesses"]
    ]
    wc_bound_reqs = [
        rq
        for rq in resolved_reqs
        if rq["write_confinement_obligation"] == "device_writes_confined"
        and rq["write_confinement_theorems"]
    ]
    req_by_domain: dict[str, int] = {}
    req_by_layer: dict[str, int] = {}
    for rq in resolved_reqs:
        req_by_domain[rq["domain"]] = req_by_domain.get(rq["domain"], 0) + 1
        req_by_layer[rq["layer"]] = req_by_layer.get(rq["layer"], 0) + 1
    flows_by_domain: dict[str, int] = {}
    flows_by_layer: dict[str, int] = {}
    for fl in resolved_flows:
        flows_by_domain[fl["domain"]] = flows_by_domain.get(fl["domain"], 0) + 1
        flows_by_layer[fl["layer"]] = flows_by_layer.get(fl["layer"], 0) + 1

    trace_payload = {
        "schema_version": 2,
        "oasis": sentences_disk["oasis"],
        "counts": {
            "oasis_total_units": sentences_disk["counts"]["total_units"],
            "oasis_required_total": len(required_ids),
            "oasis_required_normative": sentences_disk["counts"]["required_normative"],
            "oasis_required_descriptive": sentences_disk["counts"]["required_descriptive"],
            "oasis_required_covered": len(required_ids & covered_sentences),
            "requirements_total": len(resolved_reqs),
            "requirements_by_disposition": disp_counts,
            "requirements_by_domain": dict(sorted(req_by_domain.items())),
            "requirements_by_layer": dict(sorted(req_by_layer.items())),
            "required_sentences_by_disposition": {
                k: len(v) for k, v in sorted(req_sent_by_disp.items())
            },
            "exported_declarations_total": len(decls),
            "locked_declarations_total": len(locked_decl_names),
            "locked_trust_surface_total": len(trust_surface_names),
            "bound_declarations_total": len(bound_decls),
            "oasis_tag_bindings_total": len(oasis_tags),
            "alignment_required_aligned": len(aligned_required & required_ids),
            "alignment_required_total": len(required_ids),
            "alignment_coverage_pct": round(100.0 * len(aligned_required & required_ids) / max(1, len(required_ids)), 1),
            "symbol_index_total": len(symbol_index),
            "missing_docstring_bound": len(missing_doc_bound),
            "missing_docstring_index": len(missing_doc_index),
            "refinement_unique": len(unique_ref),
            "refinement_iff_unique": len(unique_ref_iff),
            "normative_must_paired_witness_reqs": len(paired_must_reqs),
            "recommended_paired_witness_reqs": len(paired_should_reqs),
            "write_confinement_bound_reqs": len(wc_bound_reqs),
            "flows_total": len(resolved_flows),
            "flows_by_domain": dict(sorted(flows_by_domain.items())),
            "flows_by_layer": dict(sorted(flows_by_layer.items())),
            "flow_sentences_covered": len(flow_covered_sentences),
            "oasis_any_linked_units": len(covered_sentences | flow_covered_sentences),
            "flow_units_total": sum(fl["coverage"]["units"] for fl in resolved_flows),
            "flow_units_aligned": sum(fl["coverage"]["aligned"] for fl in resolved_flows),
            "flow_units_by_requirement": sum(fl["coverage"]["requirement"] for fl in resolved_flows),
            "flow_units_declared_unaligned": sum(fl["coverage"]["declared"] for fl in resolved_flows),
        },
        "ambiguities": raw_ambs,
        "requirements": resolved_reqs,
        "flows": resolved_flows,
        "symbol_index": symbol_index,
        "sentences_display": sentences_display,
        "sentences_ordinals": sentences_ordinals,
        "glossary": glossary,
        "policy_matrix": _policy_matrix(by_name),
        "modal_coverage": modal_coverage,
        "vectors": vectors_by_decl,
        "diagnostics": sorted(diagnostics),
    }

    return errors, trace_payload


def render_clause_traceability_markdown(trace: dict[str, Any]) -> str:
    c = trace["counts"]
    oasis_meta = trace["oasis"]
    by_disp = c["requirements_by_disposition"]
    sent_disp = c["required_sentences_by_disposition"]
    reqs = trace.get("requirements", [])
    flows = trace.get("flows", [])
    vq_oasis_files = {"split-ring.tex", "packed-ring.tex", "virtio-queue.h"}
    has_non_vq_reqs = any(
        (r.get("domain") or _classify_domain_and_layer(r["id"])[0]) not in VIRTQUEUE_DOMAINS for r in reqs
    )
    has_non_vq_flows = any(
        (fl.get("domain") or _classify_domain_and_layer(fl["id"])[0]) not in VIRTQUEUE_DOMAINS for fl in flows
    )
    has_non_vq_files = any(fname not in vq_oasis_files for fname in oasis_meta.get("files", {}))
    multi_layer = has_non_vq_reqs or has_non_vq_flows or has_non_vq_files

    title_line = (
        "# OASIS VIRTIO 1.4 Virtqueue & Transport Clause Traceability Matrix"
        if multi_layer
        else "# OASIS VIRTIO 1.4 Virtqueue Clause Traceability Matrix"
    )
    lines: list[str] = [
        title_line,
        "",
        "> **Auto-generated — DO NOT HAND-EDIT.**",
        "> Generated deterministically by `python3 traceability/check_trace.py --write-docs <out.md>`",
        "> from `third_party/virtio-spec/` (`build/sentences.json`), `traceability/ledgers/`, and `lake exe trace_export`.",
        "",
        "## 1. Pinned OASIS Specification Baseline & Coverage Summary",
        "",
        f"- **OASIS Repository**: `{oasis_meta['repository']}` (`{oasis_meta['tag']}`, commit `{oasis_meta['commit']}`)",
        f"- **Pinned Source Digests**:",
    ]
    for fname, meta in sorted(oasis_meta["files"].items()):
        sec_val = str(meta["section"])
        sec_disp = sec_val if sec_val.startswith("§") else f"§{sec_val}"
        lines.append(f"  - `{fname}` ({sec_disp}): `{meta['sha256']}`")

    gap_detail = (
        (
            "none remaining across covered Virtqueue and Transport clauses)"
            if by_disp["gap"] == 0
            else "tracked follow-up clauses)"
        )
        if multi_layer
        else (
            "none remaining; multi-step, indirect, and `IN_ORDER` requirements formalized)"
            if by_disp["gap"] == 0
            else "tracked multi-step / indirect / `IN_ORDER` follow-up)"
        )
    )
    oos_detail = (
        "explicitly deferred / legacy / non-normative clauses; see Section 4"
        if multi_layer
        else "legacy §2.7.2-§2.7.3, §2.7.4.2 descriptor-count heuristic, walkthrough notes"
    )
    lines.extend(
        [
            f"- **Required OASIS Sentences Classified**: **{c['oasis_required_covered']} / {c['oasis_required_total']} (100%)** "
            f"({c['oasis_required_normative']} normative-section RFC 2119 sentences + "
            f"{c['oasis_required_descriptive']} descriptive-section binding sentences; "
            f"{c['oasis_total_units']} total extracted units)",
            f"- **Requirement Ledger Breakdown ({c['requirements_total']} requirements; shared sentences counted once: `gap` > `interpretation` > `implied` > `formalized` > `out-of-scope`)**:",
            f"  - `formalized`: **{by_disp['formalized']}** requirements ({sent_disp['formalized']} required sentences)",
            f"  - `implied`: **{by_disp['implied']}** requirements ({sent_disp['implied']} required sentences + foundational well-formedness)",
            f"  - `interpretation`: **{by_disp['interpretation']}** requirements ({sent_disp['interpretation']} required sentences)",
            f"  - `gap`: **{by_disp['gap']}** requirements ({sent_disp['gap']} required sentences — {gap_detail}",
            f"  - `out-of-scope`: **{by_disp['out-of-scope']}** requirements ({sent_disp['out-of-scope']} required sentences — {oos_detail})",
        ]
    )
    if multi_layer:
        dom_counts: dict[str, int] = {}
        for r in reqs:
            dom = r.get("domain") or _classify_domain_and_layer(r["id"])[0]
            dom_counts[dom] = dom_counts.get(dom, 0) + 1
        ordered_doms = [d for d in CANONICAL_DOMAINS if d in dom_counts] + sorted(
            d for d in dom_counts if d not in CANONICAL_DOMAINS
        )
        dom_summary = ", ".join(f"`{d}`: **{dom_counts[d]}**" for d in ordered_doms)
        lines.append(f"- **Domain Breakdown**: {dom_summary}")
    lines.extend(
        [
            f"- **Paired Normative Witness Coverage**: **{c['normative_must_paired_witness_reqs']}** in-scope `must` / `must_not` requirements with paired acceptance (`positive_witnesses`) and minimal single-violation (`negative_witnesses`) theorems (**{c['write_confinement_bound_reqs']}** device write-prohibition clauses bound to `device_writes_confined` frame & violation theorems)",
        ]
    )
    mc = trace.get("modal_coverage")
    if isinstance(mc, dict):
        ru = mc.get("recommendation_units") or {}
        by_dir = mc.get("by_direction_disposition") or {}
        sh_disp = {
            d: by_dir.get("should", {}).get(d, 0) + by_dir.get("should_not", {}).get(d, 0)
            for d in sorted(VALID_DISPOSITIONS)
        }
        sh_summary = ", ".join(f"`{d}`: **{sh_disp[d]}**" for d in sorted(VALID_DISPOSITIONS) if sh_disp[d])
        lines.append(
            f"- **Per-Span Modal Coverage** *(shared sentences counted once: **{mc.get('shared_sentences_count', 0)}**; disposition ≠ modality)*: "
            f"**{ru.get('total', 0)}** recommendation units (**{ru.get('in_scope', 0)}** in-scope, **{ru.get('out_of_scope', 0)}** OOS; {sh_summary or 'none'}), "
            f"**{c.get('recommended_paired_witness_reqs', 0)}** paired `should`/`should_not` witnesses, "
            f"**{len(mc.get('mixed_sentence_ids') or [])}** mixed, "
            f"**{len(mc.get('qualifying_may_sentence_ids') or [])}** qualifying `MAY`, "
            f"**{len(mc.get('lowercase_should_sentence_ids') or [])}** lowercase `should`, "
            f"**{len(mc.get('gap_spans') or [])}** gap spans."
        )
    lines.extend(
        [
            "",
            "---",
            "",
            "## 2. Formalized, Implied, and Interpretation Requirements",
            "",
            (
                "| Requirement ID | Domain | Section | Actor / Modality | Feature Gate | Disposition | Primary `Prop` / Interpretation | Public Obligations | Decisions & Refinements |"
                if multi_layer
                else "| Requirement ID | Section | Actor / Modality | Feature Gate | Disposition | Primary `Prop` / Interpretation | Public Obligations | Decisions & Refinements |"
            ),
            (
                "| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |"
                if multi_layer
                else "| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |"
            ),
        ]
    )

    for r in reqs:
        if r["disposition"] not in {"formalized", "implied", "interpretation"}:
            continue
        roles = r["roles"]
        defs = [f"`{x['user_name']}`" for x in roles.get("definition", []) + roles.get("interpretation", [])]
        decs = [f"`{x['user_name']}`" for x in roles.get("decision", [])]
        refs = [f"`{x['user_name']}`" for x in roles.get("refinement", [])]
        def_cell = "<br>".join(defs[:4]) + (f"<br>*(+{len(defs) - 4} more)*" if len(defs) > 4 else "")
        claims = "<br>".join(f"`{x['user_name']}`" for x in roles.get("obligation", [])) or "—"
        bridge_items = decs[:2] + refs[:3]
        bridge_cell = "<br>".join(bridge_items) if bridge_items else "—"
        fg = f"`{r['feature_gate']}`" if r["feature_gate"] else "—"
        if multi_layer:
            dom = r.get("domain") or _classify_domain_and_layer(r["id"])[0]
            lines.append(
                f"| `{r['id']}` | `{dom}` | {r['primary_section']} | `{r['actor']}` / `{r['modality']}` | {fg} | `{r['disposition']}` | {def_cell} | {claims} | {bridge_cell} |"
            )
        else:
            lines.append(
                f"| `{r['id']}` | {r['primary_section']} | `{r['actor']}` / `{r['modality']}` | {fg} | `{r['disposition']}` | {def_cell} | {claims} | {bridge_cell} |"
            )

    lines.extend(
        [
            "",
            "---",
            "",
            "## 3. Tracked Specification Gaps (`disposition = gap`)",
            "",
            "| Requirement ID | Section | Actor / Modality | Feature Gate | Sentences | Rationale |",
            "| :--- | :--- | :--- | :--- | :--- | :--- |",
        ]
    )
    for r in reqs:
        if r["disposition"] != "gap":
            continue
        fg = f"`{r['feature_gate']}`" if r["feature_gate"] else "—"
        s_cnt = len(r["sentences"])
        rat = r["rationale"].replace("|", "\\|")
        lines.append(
            f"| `{r['id']}` | {r['primary_section']} | `{r['actor']}` / `{r['modality']}` | {fg} | {s_cnt} | {rat} |"
        )

    lines.extend(
        [
            "",
            "---",
            "",
            "## 4. Explicit Out-of-Scope Clauses (`disposition = out-of-scope`)",
            "",
            "| Requirement ID | Section | Actor / Modality | Sentences | Rationale |",
            "| :--- | :--- | :--- | :--- | :--- |",
        ]
    )
    for r in reqs:
        if r["disposition"] != "out-of-scope":
            continue
        s_cnt = len(r["sentences"])
        rat = r["rationale"].replace("|", "\\|")
        lines.append(
            f"| `{r['id']}` | {r['primary_section']} | `{r['actor']}` / `{r['modality']}` | {s_cnt} | {rat} |"
        )

    lines.extend(
        [
            "",
            "---",
            "",
            "## 5. Formalized Specification Ambiguities (`[ambiguities]`)",
            "",
            "| Ambiguity ID | Sections | OASIS Issue | Linked Requirements | Summary |",
            "| :--- | :--- | :--- | :--- | :--- |",
        ]
    )
    for amb_id, amb in sorted(trace["ambiguities"].items()):
        secs = ", ".join(amb.get("sections", []))
        slug = amb.get("oasis_issue_slug", "")
        issue_cell = f"`docs/oasis-issues/{slug}.md`" if slug else "—"
        lreqs = "<br>".join(f"`{x}`" for x in amb.get("linked_requirements", []))
        summ = amb.get("summary", "").replace("|", "\\|")
        lines.append(f"| `{amb_id}` | {secs} | {issue_cell} | {lreqs} | {summ} |")

    if flows:
        lines.extend(
            [
                "",
                "---",
                "",
                "## 6. Protocol & Algorithm Walkthrough Flows (`[[flows]]`)",
                "",
                "Rule `R12` puts every unit of a walkthrough in exactly one class: *aligned* (at least one "
                "`[[flows.alignments]]` entry), *normative clause* (unaligned, but a sentence of a `[[requirements]]` "
                "entry), or *stated reason* (unaligned, with a `[[flows.unaligned]]` entry). "
                f"Totals: `{c.get('flow_units_aligned', 0)}` aligned, `{c.get('flow_units_by_requirement', 0)}` normative clause, "
                f"`{c.get('flow_units_declared_unaligned', 0)}` stated reason of `{c.get('flow_units_total', 0)}` units.",
                "",
                (
                    "| Flow ID | Domain | Sections | Actor / Kind | OASIS Units | Aligned / Normative Clause / Stated Reason | Operational Model | Round-Trip & Soundness Theorems |"
                    if multi_layer
                    else "| Flow ID | Sections | Actor / Kind | OASIS Units | Aligned / Normative Clause / Stated Reason | Operational Model | Round-Trip & Soundness Theorems |"
                ),
                (
                    "| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |"
                    if multi_layer
                    else "| :--- | :--- | :--- | :--- | :--- | :--- | :--- |"
                ),
            ]
        )
        for fl in flows:
            secs = ", ".join(fl.get("sections", [])[:4]) + ("…" if len(fl.get("sections", [])) > 4 else "")
            roles = fl.get("roles") or {}
            defs = [f"`{x['user_name']}`" for x in roles.get("definition", [])]
            thms = [f"`{x['user_name']}`" for x in roles.get("refinement", []) + roles.get("witness", []) + roles.get("ambiguity", [])]
            def_cell = "<br>".join(defs[:4]) + (f"<br>*(+{len(defs) - 4} more)*" if len(defs) > 4 else "")
            thm_cell = "<br>".join(thms[:4]) + (f"<br>*(+{len(thms) - 4} more)*" if len(thms) > 4 else "") if thms else "—"
            cov = fl.get("coverage") or {}
            cov_cell = f"{cov.get('aligned', 0)} / {cov.get('requirement', 0)} / {cov.get('declared', 0)}"
            if multi_layer:
                dom = fl.get("domain") or _classify_domain_and_layer(fl["id"])[0]
                lines.append(
                    f"| `{fl['id']}` | `{dom}` | {secs} | `{fl['actor']}` / `{fl['kind']}` | {len(fl['sentences'])} | {cov_cell} | {def_cell} | {thm_cell} |"
                )
            else:
                lines.append(
                    f"| `{fl['id']}` | {secs} | `{fl['actor']}` / `{fl['kind']}` | {len(fl['sentences'])} | {cov_cell} | {def_cell} | {thm_cell} |"
                )

    lines.append("")
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean-root", type=Path, default=LEAN_VIRTIO_DIR)
    p.add_argument("--oasis-dir", type=Path, default=DEFAULT_OASIS_DIR)
    p.add_argument("--sentences", type=Path, default=DEFAULT_SENTENCES)
    p.add_argument("--requirements", type=Path, default=DEFAULT_REQUIREMENTS)
    p.add_argument("--export", type=Path, default=DEFAULT_EXPORT)
    p.add_argument("--out", type=Path, default=DEFAULT_TRACE_OUT)
    p.add_argument("--oasis-issues-dir", type=Path, default=None)
    p.add_argument("--write-docs", type=Path, default=None)
    p.add_argument("--check-docs", type=Path, default=None)
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    issues_dir = args.oasis_issues_dir
    if issues_dir is None and (args.lean_root / "docs" / "oasis-issues").is_dir():
        issues_dir = args.lean_root / "docs" / "oasis-issues"
    if issues_dir is None and args.check_docs is not None:
        cand = args.check_docs.resolve().parent / "oasis-issues"
        if cand.is_dir():
            issues_dir = cand
    if issues_dir is None and args.write_docs is not None:
        cand = args.write_docs.resolve().parent / "oasis-issues"
        if cand.is_dir():
            issues_dir = cand

    errors, trace_payload = verify_all(
        lean_root=args.lean_root,
        oasis_dir=args.oasis_dir,
        sentences_path=args.sentences,
        requirements_path=args.requirements,
        export_path=args.export,
        oasis_issues_dir=issues_dir,
    )
    if errors:
        print(f"FAIL: {len(errors)} traceability error(s):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(
        json.dumps(trace_payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    md_text = render_clause_traceability_markdown(trace_payload)
    if args.write_docs is not None:
        args.write_docs.parent.mkdir(parents=True, exist_ok=True)
        args.write_docs.write_text(md_text, encoding="utf-8")

    if args.check_docs is not None:
        if not args.check_docs.is_file():
            print(f"FAIL: missing generated documentation file {args.check_docs}", file=sys.stderr)
            return 1
        actual_md = args.check_docs.read_text(encoding="utf-8")
        if actual_md != md_text:
            print(
                f"FAIL: {args.check_docs} is out of sync with trace metadata "
                "(re-run with `--write-docs`)",
                file=sys.stderr,
            )
            return 1

    c = trace_payload["counts"]
    print(
        f"OK: R1-R7 passed ({c['oasis_required_covered']}/{c['oasis_required_total']} required OASIS sentences covered, "
        f"{c['requirements_total']} requirements, {c['exported_declarations_total']} Lean declarations audited); "
        f"R8-R12 passed ({c['alignment_required_aligned']}/{c['alignment_required_total']} required sentences aligned, "
        f"{c['flows_total']} flows covering {c['flow_sentences_covered']} units "
        f"({c['flow_units_aligned']} aligned, {c['flow_units_by_requirement']} normative clause, "
        f"{c['flow_units_declared_unaligned']} stated reason), "
        f"{len(trace_payload['sentences_display'])} rich units, {len(trace_payload['glossary'])} glossary terms, "
        f"{c['symbol_index_total']} indexed symbols)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
