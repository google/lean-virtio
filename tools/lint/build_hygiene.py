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

"""Build Hygiene Linter (Rules B1-B4) and Lake Build Summary Reporter.

Enforces deterministic, runner-noise-free structural invariants that protect
Lean 4.35 clean and incremental build performance (Issue #49):

  B1 (Zero `import all`)           : No `import all` declarations anywhere under
                                     `LeanVirtio.lean` or `LeanVirtio/**/*.lean`.
                                     (`import all` pulls `.olean.private` across
                                     modules and breaks incremental isolation.)
  B2 (Import DAG Layer Boundaries) :
      - B2a: `LeanVirtio.Spec.*` must not transitively import `Proofs.*`,
             `Oracle.*`, or `Tools.*`.
      - B2b: `LeanVirtio` umbrella must not transitively import `Oracle.*`
             or `Tools.*`.
      - B2c: Only `LeanVirtio.Tools.*` may directly import full `Lean`
             (keeps `Trace.Attr` narrowed to `Lean.Attributes`).
      - B2d: `LeanVirtio.Proofs.Device.*` must not transitively import heavy
             `Proofs.Virtqueue.StateMachine.*` (except `Helpers`) or heavy
             `Proofs.Transport.{Pci,Mmio,Pci.RingReset,Pci.Suspend}` (only
             lightweight `*.Inv` / `Transport.Runtime.*` allowed).
      - B2e: `LeanVirtio.Proofs.Virtqueue.Consumer.*` must not transitively
             import `Proofs.Virtqueue.StateMachine.*` (except `Helpers`).
      - B2f: `LeanVirtio.Proofs.Virtqueue.StateMachine.Queue` must not
             transitively import `Proofs.Virtqueue.Split.NotificationConformance`.
  B3 (Import DAG Depth Budget)     : Unweighted longest internal import chain
                                     must stay within `--max-dag-depth`
                                     (warns above `--warn-dag-depth`).
  B4 (`.olean` Artifact Budget)    : When `.lake/build/lib/lean` is present,
                                     enforces deterministic per-module and total
                                     `.olean.private` size budgets.

When given `--lake-log <path>` (output of `lake --no-ansi build`), parses job
timings and cache unpacks and writes a Markdown build summary suitable for
`$GITHUB_STEP_SUMMARY` (`--summary-out`), plus optional machine-readable JSON
(`--json-out`).
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import re
import sys
from pathlib import Path
from typing import Any

TOOLS_LINT_DIR = Path(__file__).resolve().parent
DEFAULT_REPO_ROOT = TOOLS_LINT_DIR.parents[1]

ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(all\s+)?([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)\b"
)
BUILT_JOB_RE = re.compile(r"Built\s+(\S+)\s+\((\d+(?:\.\d+)?)(m?s)\)")
UNPACKED_JOB_RE = re.compile(r"Unpacked\s+(\S+)")

DEFAULT_WARN_DAG_DEPTH = 20
DEFAULT_MAX_DAG_DEPTH = 22
DEFAULT_MAX_MODULE_OLEAN_PRIVATE_MIB = 20.0
DEFAULT_MAX_TOTAL_OLEAN_PRIVATE_MIB = 350.0
DEFAULT_MIN_THEORETICAL_PARALLELISM = 5.0
DEFAULT_WARN_MODULE_SECONDS = 60.0

MIB = 1024 * 1024


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean `--` line comments, nested `/- ... -/` block comments, and
    string literals while preserving newline count for accurate line numbers."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        if in_string:
            if ch == "\\" and i + 1 < n:
                if text[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if ch == '"':
                in_string = False
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def discover_lean_files(repo_root: Path) -> list[Path]:
    """Return sorted `LeanVirtio.lean` and `LeanVirtio/**/*.lean` files."""
    files: list[Path] = []
    root_mod = repo_root / "LeanVirtio.lean"
    if root_mod.is_file():
        files.append(root_mod)
    lv_dir = repo_root / "LeanVirtio"
    if lv_dir.is_dir():
        files.extend(sorted(lv_dir.rglob("*.lean")))
    return files


def parse_import_graph(
    repo_root: Path,
) -> tuple[
    dict[str, set[str]],
    dict[str, set[str]],
    list[tuple[str, int, str]],
    dict[str, str],
]:
    """Parse all Lean files under `repo_root`.

    Returns `(internal_dag, external_imports, import_all_hits, mod_to_relpath)`:
      - `internal_dag[mod]`: set of imported `LeanVirtio*` modules
      - `external_imports[mod]`: set of imported non-`LeanVirtio` modules
      - `import_all_hits`: list of `(rel_path, line_no, target_module)`
      - `mod_to_relpath`: map from Lean module name to POSIX relative path
    """
    internal_dag: dict[str, set[str]] = {}
    external_imports: dict[str, set[str]] = {}
    import_all_hits: list[tuple[str, int, str]] = []
    mod_to_relpath: dict[str, str] = {}

    for path in discover_lean_files(repo_root):
        rel = path.relative_to(repo_root)
        mod = ".".join(rel.with_suffix("").parts)
        mod_to_relpath[mod] = rel.as_posix()
        internal_deps: set[str] = set()
        external_deps: set[str] = set()

        cleaned = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            m = IMPORT_RE.match(line)
            if not m:
                continue
            is_all = m.group(1) is not None
            target = m.group(2)
            if is_all:
                import_all_hits.append((rel.as_posix(), lineno, target))
            if target == "LeanVirtio" or target.startswith("LeanVirtio."):
                internal_deps.add(target)
            else:
                external_deps.add(target)

        internal_dag[mod] = internal_deps
        external_imports[mod] = external_deps

    return internal_dag, external_imports, import_all_hits, mod_to_relpath


def _find_shortest_path(
    dag: dict[str, set[str]],
    start: str,
    forbidden_pred: Any,
) -> list[str] | None:
    """BFS from `start` over `dag`, returning shortest `[start, ..., target]`
    where `forbidden_pred(target)` is true (excluding `start` itself)."""
    visited: set[str] = {start}
    queue: collections.deque[tuple[str, list[str]]] = collections.deque([(start, [start])])
    while queue:
        cur, path = queue.popleft()
        for dep in sorted(dag.get(cur, ())):
            if dep in visited:
                continue
            next_path = path + [dep]
            if forbidden_pred(dep):
                return next_path
            visited.add(dep)
            if dep in dag:
                queue.append((dep, next_path))
    return None


def compute_max_dag_depth(dag: dict[str, set[str]]) -> tuple[int, list[str], list[str] | None]:
    """Compute unweighted longest path in `dag`.

    Returns `(max_depth, deepest_chain_from_leaf_to_root, cycle_or_none)`.
    """
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
    memo: dict[str, tuple[int, list[str]]] = {}
    cycle_found: list[str] | None = None

    def dfs(mod: str, stack: list[str]) -> tuple[int, list[str]]:
        nonlocal cycle_found
        st = state.get(mod, 0)
        if st == 2:
            return memo[mod]
        if st == 1:
            idx = stack.index(mod) if mod in stack else 0
            cycle_found = stack[idx:] + [mod]
            return 0, []
        state[mod] = 1
        best_depth = 0
        best_chain: list[str] = []
        for dep in sorted(dag.get(mod, ())):
            if dep not in dag:
                continue
            d, chain = dfs(dep, stack + [mod])
            if d > best_depth or (d == best_depth and chain < best_chain):
                best_depth = d
                best_chain = chain
        state[mod] = 2
        res = (best_depth + 1, best_chain + [mod])
        memo[mod] = res
        return res

    overall_depth = 0
    overall_chain: list[str] = []
    for mod in sorted(dag):
        d, chain = dfs(mod, [])
        if d > overall_depth:
            overall_depth = d
            overall_chain = chain
    return overall_depth, overall_chain, cycle_found


def check_build_hygiene(
    repo_root: Path,
    *,
    warn_dag_depth: int = DEFAULT_WARN_DAG_DEPTH,
    max_dag_depth: int = DEFAULT_MAX_DAG_DEPTH,
) -> tuple[list[str], list[str], dict[str, Any]]:
    """Run static build hygiene rules B1, B2, and B3 over `repo_root`."""
    errors: list[str] = []
    warnings: list[str] = []
    dag, ext_imports, import_all_hits, mod_to_relpath = parse_import_graph(repo_root)

    if not dag:
        errors.append(f"B1/B2: no Lean files found under `{repo_root}`")
        return errors, warnings, {"module_count": 0}

    # B1: Zero `import all`
    for rel_path, lineno, target in import_all_hits:
        errors.append(
            f"B1 (ImportAllForbidden): `{rel_path}:{lineno}` uses `import all {target}` "
            "(promote shared helpers to `@[oasis_helper]` and use plain `import` / `public import`)"
        )

    # B2a: Spec.* must not reach Proofs.*, Oracle.*, or Tools.*
    def _is_non_spec_layer(mod: str) -> bool:
        return (
            mod == "LeanVirtio.Proofs"
            or mod.startswith("LeanVirtio.Proofs.")
            or mod == "LeanVirtio.Oracle"
            or mod.startswith("LeanVirtio.Oracle.")
            or mod == "LeanVirtio.Tools"
            or mod.startswith("LeanVirtio.Tools.")
        )

    for mod in sorted(dag):
        if mod == "LeanVirtio.Spec" or mod.startswith("LeanVirtio.Spec."):
            bad = _find_shortest_path(dag, mod, _is_non_spec_layer)
            if bad:
                errors.append(
                    f"B2a (SpecLayerLeak): `{' -> '.join(bad)}` "
                    "(Spec modules must not depend on Proofs, Oracle, or Tools)"
                )

    # B2b: LeanVirtio umbrella must not reach Oracle.* or Tools.*
    if "LeanVirtio" in dag:
        bad = _find_shortest_path(
            dag,
            "LeanVirtio",
            lambda m: m == "LeanVirtio.Oracle"
            or m.startswith("LeanVirtio.Oracle.")
            or m == "LeanVirtio.Tools"
            or m.startswith("LeanVirtio.Tools."),
        )
        if bad:
            errors.append(
                f"B2b (UmbrellaToolLeak): `{' -> '.join(bad)}` "
                "(`LeanVirtio.lean` must not depend on Oracle or Tools)"
            )

    # B2c: Only LeanVirtio.Tools.* may directly import full `Lean`
    for mod in sorted(ext_imports):
        if "Lean" in ext_imports[mod] and not mod.startswith("LeanVirtio.Tools."):
            rel = mod_to_relpath.get(mod, mod)
            errors.append(
                f"B2c (FullLeanImport): `{rel}` imports full `Lean` "
                "(import narrow submodules such as `Lean.Attributes` instead)"
            )

    # B2d: Proofs.Device.* must not depend on heavy Virtqueue.StateMachine.* or
    # heavy Transport.{Pci,Mmio,Pci.RingReset,Pci.Suspend}
    heavy_transport_proofs = frozenset(
        {
            "LeanVirtio.Proofs.Transport.Pci",
            "LeanVirtio.Proofs.Transport.Mmio",
            "LeanVirtio.Proofs.Transport.Pci.RingReset",
            "LeanVirtio.Proofs.Transport.Pci.Suspend",
        }
    )

    def _is_heavy_state_machine(mod: str) -> bool:
        return (
            mod == "LeanVirtio.Proofs.Virtqueue.StateMachine"
            or (
                mod.startswith("LeanVirtio.Proofs.Virtqueue.StateMachine.")
                and mod != "LeanVirtio.Proofs.Virtqueue.StateMachine.Helpers"
            )
        )

    for mod in sorted(dag):
        if mod.startswith("LeanVirtio.Proofs.Device."):
            bad_sm = _find_shortest_path(dag, mod, _is_heavy_state_machine)
            if bad_sm:
                errors.append(
                    f"B2d (DeviceStateMachineCoupling): `{' -> '.join(bad_sm)}` "
                    "(Device proofs must stay decoupled from heavy Virtqueue.StateMachine proofs; "
                    "extract shared lemmas to `StateMachine.Helpers`)"
                )
            bad_tr = _find_shortest_path(dag, mod, lambda m: m in heavy_transport_proofs)
            if bad_tr:
                errors.append(
                    f"B2d (DeviceTransportCoupling): `{' -> '.join(bad_tr)}` "
                    "(Device proofs should import lightweight `Transport.{Pci,Mmio}.Inv` or "
                    "`Transport.Runtime.*`, not full `Transport.{Pci,Mmio}`)"
                )

    # B2e: Proofs.Virtqueue.Consumer.* must not depend on heavy StateMachine.*
    for mod in sorted(dag):
        if mod == "LeanVirtio.Proofs.Virtqueue.Consumer" or mod.startswith(
            "LeanVirtio.Proofs.Virtqueue.Consumer."
        ):
            bad_sm = _find_shortest_path(dag, mod, _is_heavy_state_machine)
            if bad_sm:
                errors.append(
                    f"B2e (ConsumerStateMachineCoupling): `{' -> '.join(bad_sm)}` "
                    "(Consumer proofs must stay decoupled from heavy StateMachine proofs)"
                )

    # B2f: Proofs.Virtqueue.StateMachine.Queue must not depend on Split.NotificationConformance
    if "LeanVirtio.Proofs.Virtqueue.StateMachine.Queue" in dag:
        bad_nc = _find_shortest_path(
            dag,
            "LeanVirtio.Proofs.Virtqueue.StateMachine.Queue",
            lambda m: m == "LeanVirtio.Proofs.Virtqueue.Split.NotificationConformance",
        )
        if bad_nc:
            errors.append(
                f"B2f (QueueNotificationCoupling): `{' -> '.join(bad_nc)}` "
                "(`StateMachine.Queue` should import `Split.Indirect`, not the `Split` umbrella)"
            )

    # B3: Import DAG depth budget
    max_depth, deepest_chain, cycle = compute_max_dag_depth(dag)
    if cycle:
        errors.append(f"B3 (ImportCycle): cycle detected in import DAG: `{' -> '.join(cycle)}`")
    elif max_depth > max_dag_depth:
        errors.append(
            f"B3 (DagDepthExceeded): unweighted import DAG depth is {max_depth} "
            f"(hard limit {max_dag_depth}); deepest chain: `{' -> '.join(deepest_chain)}`"
        )
    elif max_depth > warn_dag_depth:
        warnings.append(
            f"B3 (DagDepthWarning): unweighted import DAG depth is {max_depth} "
            f"(soft threshold {warn_dag_depth}, hard limit {max_dag_depth})"
        )

    info = {
        "module_count": len(dag),
        "import_all_count": len(import_all_hits),
        "dag_max_depth": max_depth,
        "dag_deepest_chain": deepest_chain,
        "dag": dag,
    }
    return errors, warnings, info


def check_olean_sizes(
    build_lib_dir: Path,
    *,
    max_module_private_mib: float = DEFAULT_MAX_MODULE_OLEAN_PRIVATE_MIB,
    max_total_private_mib: float = DEFAULT_MAX_TOTAL_OLEAN_PRIVATE_MIB,
    require_olean: bool = False,
) -> tuple[list[str], dict[str, Any]]:
    """Measure deterministic `.olean` / `.olean.private` / `.olean.server` sizes
    under `build_lib_dir` and enforce Rule B4 budgets."""
    errors: list[str] = []
    if not build_lib_dir.is_dir():
        if require_olean:
            errors.append(
                f"B4 (MissingOleanDir): expected `.olean` build directory `{build_lib_dir}` does not exist"
            )
        return errors, {"present": False}

    pub_files = list(build_lib_dir.rglob("*.olean"))
    priv_files = list(build_lib_dir.rglob("*.olean.private"))
    srv_files = list(build_lib_dir.rglob("*.olean.server"))

    if not pub_files and not priv_files:
        if require_olean:
            errors.append(f"B4 (NoOleanFiles): no `.olean` artifacts found under `{build_lib_dir}`")
        return errors, {"present": False}

    pub_bytes = sum(p.stat().st_size for p in pub_files)
    priv_entries: list[tuple[int, str]] = []
    for p in priv_files:
        rel = p.relative_to(build_lib_dir).as_posix()
        mod = rel.removesuffix(".olean.private").replace("/", ".")
        priv_entries.append((p.stat().st_size, mod))
    priv_entries.sort(key=lambda item: (-item[0], item[1]))
    priv_bytes = sum(sz for sz, _ in priv_entries)
    srv_bytes = sum(p.stat().st_size for p in srv_files)

    total_priv_mib = priv_bytes / MIB
    if total_priv_mib > max_total_private_mib:
        errors.append(
            f"B4 (TotalOleanPrivateBudget): total `.olean.private` size is {total_priv_mib:.1f} MiB "
            f"(limit {max_total_private_mib:.1f} MiB)"
        )
    for sz, mod in priv_entries:
        mib = sz / MIB
        if mib > max_module_private_mib:
            errors.append(
                f"B4 (ModuleOleanPrivateBudget): `{mod}.olean.private` is {mib:.2f} MiB "
                f"(limit {max_module_private_mib:.1f} MiB; consider splitting or trimming proof terms)"
            )

    summary = {
        "present": True,
        "olean_count": len(pub_files),
        "olean_bytes": pub_bytes,
        "olean_mib": round(pub_bytes / MIB, 2),
        "olean_private_count": len(priv_entries),
        "olean_private_bytes": priv_bytes,
        "olean_private_mib": round(total_priv_mib, 2),
        "olean_server_bytes": srv_bytes,
        "olean_server_mib": round(srv_bytes / MIB, 2),
        "top_private": [
            {"module": mod, "bytes": sz, "mib": round(sz / MIB, 2)}
            for sz, mod in priv_entries[:10]
        ],
    }
    return errors, summary


def parse_lake_log(log_text: str) -> dict[str, Any]:
    """Parse `lake --no-ansi build` output into structured job timings and cache unpacks."""
    built_jobs: list[tuple[str, float]] = []
    unpacked_targets: list[str] = []
    for raw_line in log_text.splitlines():
        line = ANSI_RE.sub("", raw_line)
        m_built = BUILT_JOB_RE.search(line)
        if m_built:
            name, val, unit = m_built.group(1), float(m_built.group(2)), m_built.group(3)
            secs = val / 1000.0 if unit == "ms" else val
            built_jobs.append((name, secs))
            continue
        m_unpacked = UNPACKED_JOB_RE.search(line)
        if m_unpacked:
            unpacked_targets.append(m_unpacked.group(1))

    lean_mod_times: dict[str, float] = {}
    for name, secs in built_jobs:
        if ":" not in name and (name == "LeanVirtio" or name.startswith("LeanVirtio.")):
            lean_mod_times[name] = max(lean_mod_times.get(name, 0.0), secs)

    return {
        "built_jobs": built_jobs,
        "rebuilt_count": len(built_jobs),
        "unpacked_count": len(unpacked_targets),
        "total_rebuilt_s": round(sum(s for _, s in built_jobs), 3),
        "lean_mod_times": lean_mod_times,
    }


def compute_weighted_critical_path(
    dag: dict[str, set[str]],
    mod_times: dict[str, float],
) -> tuple[float, list[tuple[str, float]]]:
    """Compute time-weighted longest path over `dag` using `mod_times`."""
    memo: dict[str, tuple[float, list[tuple[str, float]]]] = {}
    visiting: set[str] = set()

    def dfs(mod: str) -> tuple[float, list[tuple[str, float]]]:
        if mod in memo:
            return memo[mod]
        if mod in visiting:
            return 0.0, []
        visiting.add(mod)
        best_t = 0.0
        best_path: list[tuple[str, float]] = []
        for dep in sorted(dag.get(mod, ())):
            if dep not in dag:
                continue
            dt, dp = dfs(dep)
            if dt > best_t:
                best_t = dt
                best_path = dp
        visiting.remove(mod)
        w = mod_times.get(mod, 0.0)
        res = (best_t + w, best_path + [(mod, w)])
        memo[mod] = res
        return res

    overall_t = 0.0
    overall_path: list[tuple[str, float]] = []
    for mod in sorted(dag):
        dt, dp = dfs(mod)
        if dt > overall_t:
            overall_t = dt
            overall_path = dp
    return overall_t, overall_path


def analyze_build_log(
    log_text: str,
    dag: dict[str, set[str]],
    *,
    wall_seconds: float | None = None,
    min_theoretical_parallelism: float = DEFAULT_MIN_THEORETICAL_PARALLELISM,
    warn_module_seconds: float = DEFAULT_WARN_MODULE_SECONDS,
) -> tuple[list[str], dict[str, Any]]:
    """Analyze parsed Lake build log and return `(advisory_warnings, metrics)`."""
    parsed = parse_lake_log(log_text)
    advisories: list[str] = []

    built_jobs: list[tuple[str, float]] = parsed["built_jobs"]
    lean_mod_times: dict[str, float] = parsed["lean_mod_times"]
    rebuilt_count: int = parsed["rebuilt_count"]
    unpacked_count: int = parsed["unpacked_count"]
    total_rebuilt_s: float = parsed["total_rebuilt_s"]

    # Detect whether this was effectively a clean Lean build (no cache unpacks
    # and majority of LeanVirtio modules compiled).
    is_clean_build = unpacked_count == 0 and len(lean_mod_times) >= max(1, len(dag) // 2)

    cp_s: float | None = None
    cp_chain: list[tuple[str, float]] = []
    theoretical_par: float | None = None
    effective_par: float | None = None

    if is_clean_build and dag:
        cp_s, cp_chain = compute_weighted_critical_path(dag, lean_mod_times)
        total_lean_s = sum(lean_mod_times.values())
        if cp_s > 0:
            theoretical_par = total_lean_s / cp_s
            if theoretical_par < min_theoretical_parallelism:
                advisories.append(
                    f"Theoretical parallelism dropped to {theoretical_par:.2f}x "
                    f"(recommended floor >= {min_theoretical_parallelism:.1f}x; "
                    f"total Lean job time {total_lean_s:.1f}s / critical path {cp_s:.1f}s)"
                )

    if wall_seconds is not None and wall_seconds > 0 and total_rebuilt_s > 0:
        effective_par = total_rebuilt_s / wall_seconds

    slow_mods = sorted(
        ((secs, mod) for mod, secs in lean_mod_times.items() if secs > warn_module_seconds),
        reverse=True,
    )
    for secs, mod in slow_mods:
        advisories.append(
            f"Slow module `{mod}` took {secs:.1f}s (> {warn_module_seconds:.0f}s advisory threshold)"
        )

    top_jobs = sorted(built_jobs, key=lambda x: (-x[1], x[0]))[:10]
    metrics = {
        "is_clean_build": is_clean_build,
        "rebuilt_jobs": rebuilt_count,
        "unpacked_jobs": unpacked_count,
        "total_rebuilt_s": total_rebuilt_s,
        "wall_s": round(wall_seconds, 2) if wall_seconds is not None else None,
        "critical_path_s": round(cp_s, 2) if cp_s is not None else None,
        "critical_path_modules": len(cp_chain) if cp_s is not None else None,
        "critical_path_chain": [
            {"module": m, "seconds": round(w, 2)} for m, w in cp_chain
        ]
        if cp_s is not None
        else [],
        "theoretical_parallelism": round(theoretical_par, 2) if theoretical_par is not None else None,
        "effective_parallelism": round(effective_par, 2) if effective_par is not None else None,
        "top_rebuilt_jobs": [{"job": n, "seconds": round(s, 2)} for n, s in top_jobs],
    }
    return advisories, metrics


def render_markdown_summary(
    *,
    errors: list[str],
    warnings: list[str],
    hygiene: dict[str, Any],
    olean: dict[str, Any],
    build_metrics: dict[str, Any] | None,
    max_dag_depth: int,
) -> str:
    """Render a concise GitHub Actions `$GITHUB_STEP_SUMMARY` Markdown report."""
    status = "FAIL" if errors else ("WARN" if warnings else "PASS")
    lines: list[str] = [
        f"## LeanVirtio Build Hygiene & Summary ({status})",
        "",
        "| Metric | Value |",
        "| :--- | :--- |",
        f"| `import all` declarations | `{hygiene.get('import_all_count', 0)}` (budget: `0`) |",
        f"| Import DAG max depth | `{hygiene.get('dag_max_depth', 0)}` modules (budget: `<= {max_dag_depth}`, `{hygiene.get('module_count', 0)}` modules) |",
    ]

    if olean.get("present"):
        lines.append(
            f"| Artifact size (`.olean` / `.olean.private`) | "
            f"`{olean['olean_mib']:.1f} MiB` / `{olean['olean_private_mib']:.1f} MiB` |"
        )

    if build_metrics is not None:
        kind_label = "Clean build" if build_metrics["is_clean_build"] else "Cached / incremental build"
        lines.append(
            f"| Build mode & jobs | {kind_label}: `{build_metrics['rebuilt_jobs']}` rebuilt, "
            f"`{build_metrics['unpacked_jobs']}` unpacked from cache |"
        )
        if build_metrics["wall_s"] is not None:
            lines.append(f"| Build wall time | `{build_metrics['wall_s']:.2f}s` |")
        lines.append(f"| Total rebuilt job time | `{build_metrics['total_rebuilt_s']:.2f}s` |")
        if build_metrics["critical_path_s"] is not None:
            lines.append(
                f"| Weighted critical path | `{build_metrics['critical_path_s']:.2f}s` "
                f"(`{build_metrics['critical_path_modules']}` modules) |"
            )
        if build_metrics["theoretical_parallelism"] is not None:
            lines.append(
                f"| Theoretical parallelism (`lean_job_s / critical_path_s`) | "
                f"`{build_metrics['theoretical_parallelism']:.2f}x` |"
            )
        if build_metrics["effective_parallelism"] is not None:
            lines.append(
                f"| Effective parallelism (`rebuilt_job_s / wall_s`) | "
                f"`{build_metrics['effective_parallelism']:.2f}x` |"
            )

    if errors:
        lines.extend(["", "### Hygiene Violations", ""])
        for err in errors:
            lines.append(f"- {err}")

    if warnings:
        lines.extend(["", "### Advisories", ""])
        for warn in warnings:
            lines.append(f"- {warn}")

    if build_metrics is not None and build_metrics["top_rebuilt_jobs"]:
        lines.extend(
            [
                "",
                "### Slowest Rebuilt Jobs (Top 10)",
                "",
                "| Job | Time |",
                "| :--- | ---: |",
            ]
        )
        for item in build_metrics["top_rebuilt_jobs"]:
            lines.append(f"| `{item['job']}` | `{item['seconds']:.2f}s` |")

    if build_metrics is not None and build_metrics["critical_path_chain"]:
        lines.extend(
            [
                "",
                "<details>",
                f"<summary>Weighted critical path ({build_metrics['critical_path_modules']} modules, "
                f"{build_metrics['critical_path_s']:.2f}s)</summary>",
                "",
                "| Module | Time |",
                "| :--- | ---: |",
            ]
        )
        for item in build_metrics["critical_path_chain"]:
            lines.append(f"| `{item['module']}` | `{item['seconds']:.2f}s` |")
        lines.extend(["", "</details>"])

    if olean.get("present") and olean.get("top_private"):
        lines.extend(
            [
                "",
                "### Largest `.olean.private` Artifacts (Top 5)",
                "",
                "| Module | Size |",
                "| :--- | ---: |",
            ]
        )
        for item in olean["top_private"][:5]:
            lines.append(f"| `{item['module']}` | `{item['mib']:.2f} MiB` |")

    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit LeanVirtio build hygiene (Rules B1-B4) and generate a Lake build summary."
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=DEFAULT_REPO_ROOT,
        help="Repository root containing LeanVirtio.lean and LeanVirtio/.",
    )
    parser.add_argument(
        "--build-lib-dir",
        type=Path,
        default=None,
        help="Path to `.lake/build/lib/lean` (defaults to `<repo-root>/.lake/build/lib/lean`).",
    )
    parser.add_argument(
        "--warn-dag-depth",
        type=int,
        default=DEFAULT_WARN_DAG_DEPTH,
        help=f"Soft warning threshold for unweighted import DAG depth (default: {DEFAULT_WARN_DAG_DEPTH}).",
    )
    parser.add_argument(
        "--max-dag-depth",
        type=int,
        default=DEFAULT_MAX_DAG_DEPTH,
        help=f"Hard failure limit for unweighted import DAG depth (default: {DEFAULT_MAX_DAG_DEPTH}).",
    )
    parser.add_argument(
        "--max-module-olean-private-mib",
        type=float,
        default=DEFAULT_MAX_MODULE_OLEAN_PRIVATE_MIB,
        help=f"Hard limit per module `.olean.private` in MiB (default: {DEFAULT_MAX_MODULE_OLEAN_PRIVATE_MIB}).",
    )
    parser.add_argument(
        "--max-total-olean-private-mib",
        type=float,
        default=DEFAULT_MAX_TOTAL_OLEAN_PRIVATE_MIB,
        help=f"Hard limit for total `.olean.private` size in MiB (default: {DEFAULT_MAX_TOTAL_OLEAN_PRIVATE_MIB}).",
    )
    parser.add_argument(
        "--require-olean",
        action="store_true",
        help="Fail if `.lake/build/lib/lean` does not exist or has no `.olean` files.",
    )
    parser.add_argument(
        "--lake-log",
        type=Path,
        default=None,
        help="Optional path to captured `lake --no-ansi build` log for timing/rebuild summary.",
    )
    parser.add_argument(
        "--wall-seconds",
        type=float,
        default=None,
        help="Optional measured wall-clock seconds for the `lake build` invocation.",
    )
    parser.add_argument(
        "--min-theoretical-parallelism",
        type=float,
        default=DEFAULT_MIN_THEORETICAL_PARALLELISM,
        help=f"Advisory floor for clean-build theoretical parallelism (default: {DEFAULT_MIN_THEORETICAL_PARALLELISM}).",
    )
    parser.add_argument(
        "--warn-module-seconds",
        type=float,
        default=DEFAULT_WARN_MODULE_SECONDS,
        help=f"Advisory threshold for a single built Lean module in seconds (default: {DEFAULT_WARN_MODULE_SECONDS}).",
    )
    parser.add_argument(
        "--summary-out",
        type=Path,
        default=None,
        help="Append Markdown summary to this path (e.g. $GITHUB_STEP_SUMMARY; use '-' for stdout).",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Write structured JSON metrics report to this path.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    build_lib_dir = (
        args.build_lib_dir.resolve()
        if args.build_lib_dir is not None
        else repo_root / ".lake" / "build" / "lib" / "lean"
    )

    errors, warnings, hygiene = check_build_hygiene(
        repo_root,
        warn_dag_depth=args.warn_dag_depth,
        max_dag_depth=args.max_dag_depth,
    )
    olean_errors, olean = check_olean_sizes(
        build_lib_dir,
        max_module_private_mib=args.max_module_olean_private_mib,
        max_total_private_mib=args.max_total_olean_private_mib,
        require_olean=args.require_olean,
    )
    errors.extend(olean_errors)

    build_metrics: dict[str, Any] | None = None
    if args.lake_log is not None:
        if not args.lake_log.is_file():
            warnings.append(f"Lake build log `{args.lake_log}` not found; skipping timing summary.")
        else:
            log_text = args.lake_log.read_text(encoding="utf-8", errors="replace")
            advisories, build_metrics = analyze_build_log(
                log_text,
                hygiene.get("dag", {}),
                wall_seconds=args.wall_seconds,
                min_theoretical_parallelism=args.min_theoretical_parallelism,
                warn_module_seconds=args.warn_module_seconds,
            )
            warnings.extend(advisories)

    summary_md = render_markdown_summary(
        errors=errors,
        warnings=warnings,
        hygiene=hygiene,
        olean=olean,
        build_metrics=build_metrics,
        max_dag_depth=args.max_dag_depth,
    )

    if args.summary_out is not None:
        if str(args.summary_out) == "-":
            sys.stdout.write(summary_md)
        else:
            args.summary_out.parent.mkdir(parents=True, exist_ok=True)
            with args.summary_out.open("a", encoding="utf-8") as fh:
                fh.write(summary_md)

    if args.json_out is not None:
        payload = {
            "schema_version": 1,
            "ok": not errors,
            "errors": errors,
            "warnings": warnings,
            "hygiene": {k: v for k, v in hygiene.items() if k != "dag"},
            "olean": olean,
            "build": build_metrics,
        }
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    is_gha = os.environ.get("GITHUB_ACTIONS") == "true"
    for warn in warnings:
        if is_gha:
            print(f"::warning::{warn}")
        else:
            print(f"WARN: {warn}", file=sys.stderr)

    if errors:
        for err in errors:
            if is_gha:
                print(f"::error::{err}")
            print(f"FAIL: {err}", file=sys.stderr)
        print(f"build_hygiene: FAILED with {len(errors)} error(s).", file=sys.stderr)
        return 1

    olean_str = (
        f", olean={olean['olean_mib']:.1f}MiB, olean_private={olean['olean_private_mib']:.1f}MiB"
        if olean.get("present")
        else ""
    )
    print(
        f"build_hygiene: modules={hygiene.get('module_count', 0)}, "
        f"import_all={hygiene.get('import_all_count', 0)}, "
        f"dag_depth={hygiene.get('dag_max_depth', 0)}/{args.max_dag_depth}{olean_str}"
    )
    print("OK: all build hygiene rules (B1-B4) passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
