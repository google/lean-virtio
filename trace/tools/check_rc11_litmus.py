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

"""Differential RC11 litmus checker: Lean (`rc11_litmus`) vs. `herd7` (`rc11.cat`) and `GenMC`.

Runs `lake exe rc11_litmus --json` inside `lean-virtio/` and compares its `Consistent`
(RC11) verdict across all 22 litmus tests against `herd7 -model rc11.cat` and
`genmc --rc11 --disable-estimation`. When `herd7` or `GenMC` is absent from PATH
and `~/.local/bin`, that external engine is skipped with a warning unless
`--require-external` is passed.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


LEAN_VIRTIO_DIR = Path(__file__).resolve().parents[2]


@dataclass(frozen=True)
class LitmusSpec:
    name: str
    locs: tuple[str, ...]
    threads: tuple[tuple[str, ...], ...]
    herd_exists: str
    genmc_assert_allowed_expr: str
    genmc_post_join_reads: tuple[str, ...] = ()


# Statement shorthand encoded uniformly for both herd7 `.litmus` and GenMC `.c`:
#   w:<loc>:<val>:<mo>   -> atomic_store_explicit(&loc, val, mo)
#   r:<reg>:<loc>:<mo>   -> int reg = atomic_load_explicit(&loc, mo)
#   f:<mo>               -> atomic_thread_fence(mo)
SPECS: tuple[LitmusSpec, ...] = (
    LitmusSpec(
        name="SB",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "r:r0:y:rlx"),
            ("w:y:1:rlx", "r:r1:x:rlx"),
        ),
        herd_exists="0:r0=0 /\\ 1:r1=0",
        genmc_assert_allowed_expr="r0 == 0 && r1 == 0",
    ),
    LitmusSpec(
        name="SB+sc-fences",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "f:sc", "r:r0:y:rlx"),
            ("w:y:1:rlx", "f:sc", "r:r1:x:rlx"),
        ),
        herd_exists="0:r0=0 /\\ 1:r1=0",
        genmc_assert_allowed_expr="r0 == 0 && r1 == 0",
    ),
    LitmusSpec(
        name="SB+sc-accesses",
        locs=("x", "y"),
        threads=(
            ("w:x:1:sc", "r:r0:y:sc"),
            ("w:y:1:sc", "r:r1:x:sc"),
        ),
        herd_exists="0:r0=0 /\\ 1:r1=0",
        genmc_assert_allowed_expr="r0 == 0 && r1 == 0",
    ),
    LitmusSpec(
        name="MP",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "w:y:1:rlx"),
            ("r:r0:y:rlx", "r:r1:x:rlx"),
        ),
        herd_exists="1:r0=1 /\\ 1:r1=0",
        genmc_assert_allowed_expr="r0 == 1 && r1 == 0",
    ),
    LitmusSpec(
        name="MP+rel/acq",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "w:y:1:rel"),
            ("r:r0:y:acq", "r:r1:x:rlx"),
        ),
        herd_exists="1:r0=1 /\\ 1:r1=0",
        genmc_assert_allowed_expr="r0 == 1 && r1 == 0",
    ),
    LitmusSpec(
        name="MP+rel/acq-fences",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "f:rel", "w:y:1:rlx"),
            ("r:r0:y:rlx", "f:acq", "r:r1:x:rlx"),
        ),
        herd_exists="1:r0=1 /\\ 1:r1=0",
        genmc_assert_allowed_expr="r0 == 1 && r1 == 0",
    ),
    LitmusSpec(
        name="LB",
        locs=("x", "y"),
        threads=(
            ("r:r0:x:rlx", "w:y:1:rlx"),
            ("r:r1:y:rlx", "w:x:1:rlx"),
        ),
        herd_exists="0:r0=1 /\\ 1:r1=1",
        genmc_assert_allowed_expr="r0 == 1 && r1 == 1",
    ),
    LitmusSpec(
        name="CoRR",
        locs=("x",),
        threads=(
            ("w:x:1:rlx", "w:x:2:rlx"),
            ("r:r0:x:rlx", "r:r1:x:rlx"),
        ),
        herd_exists="1:r0=2 /\\ 1:r1=1",
        genmc_assert_allowed_expr="r0 == 2 && r1 == 1",
    ),
    LitmusSpec(
        name="CoWR",
        locs=("x",),
        threads=(("w:x:1:rlx", "r:r0:x:rlx"),),
        herd_exists="0:r0=0",
        genmc_assert_allowed_expr="r0 == 0",
    ),
    LitmusSpec(
        name="CoRW1",
        locs=("x",),
        threads=(("r:r0:x:rlx", "w:x:1:rlx"),),
        herd_exists="0:r0=1",
        genmc_assert_allowed_expr="r0 == 1",
    ),
    LitmusSpec(
        name="CoRW2_allowed",
        locs=("x",),
        threads=(
            ("r:r0:x:rlx", "w:x:1:rlx"),
            ("w:x:2:rlx",),
        ),
        herd_exists="0:r0=2 /\\ x=1",
        genmc_assert_allowed_expr="r0 == 2 && fx == 1",
        genmc_post_join_reads=("fx:x",),
    ),
    LitmusSpec(
        name="CoRW2_forbidden",
        locs=("x",),
        threads=(
            ("r:r0:x:rlx", "w:x:1:rlx"),
            ("w:x:2:rlx",),
        ),
        herd_exists="0:r0=2 /\\ x=2",
        genmc_assert_allowed_expr="r0 == 2 && fx == 2",
        genmc_post_join_reads=("fx:x",),
    ),
    LitmusSpec(
        name="2+2W",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "w:y:2:rlx"),
            ("w:y:1:rlx", "w:x:2:rlx"),
        ),
        herd_exists="x=1 /\\ y=1",
        genmc_assert_allowed_expr="fx == 1 && fy == 1",
        genmc_post_join_reads=("fx:x", "fy:y"),
    ),
    LitmusSpec(
        name="2+2W+sc-fences",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "f:sc", "w:y:2:rlx"),
            ("w:y:1:rlx", "f:sc", "w:x:2:rlx"),
        ),
        herd_exists="x=1 /\\ y=1",
        genmc_assert_allowed_expr="fx == 1 && fy == 1",
        genmc_post_join_reads=("fx:x", "fy:y"),
    ),
    LitmusSpec(
        name="R",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "w:y:1:rlx"),
            ("w:y:2:rlx", "r:r0:x:rlx"),
        ),
        herd_exists="y=2 /\\ 1:r0=0",
        genmc_assert_allowed_expr="fy == 2 && r0 == 0",
        genmc_post_join_reads=("fy:y",),
    ),
    LitmusSpec(
        name="R+sc-fences",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "f:sc", "w:y:1:rlx"),
            ("w:y:2:rlx", "f:sc", "r:r0:x:rlx"),
        ),
        herd_exists="y=2 /\\ 1:r0=0",
        genmc_assert_allowed_expr="fy == 2 && r0 == 0",
        genmc_post_join_reads=("fy:y",),
    ),
    LitmusSpec(
        name="S",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "w:y:1:rlx"),
            ("r:r0:y:rlx", "w:x:2:rlx"),
        ),
        herd_exists="1:r0=1 /\\ x=1",
        genmc_assert_allowed_expr="r0 == 1 && fx == 1",
        genmc_post_join_reads=("fx:x",),
    ),
    LitmusSpec(
        name="S+rel/acq",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx", "w:y:1:rel"),
            ("r:r0:y:acq", "w:x:2:rlx"),
        ),
        herd_exists="1:r0=1 /\\ x=1",
        genmc_assert_allowed_expr="r0 == 1 && fx == 1",
        genmc_post_join_reads=("fx:x",),
    ),
    LitmusSpec(
        name="IRIW",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx",),
            ("w:y:1:rlx",),
            ("r:r0:x:rlx", "r:r1:y:rlx"),
            ("r:r2:y:rlx", "r:r3:x:rlx"),
        ),
        herd_exists="2:r0=1 /\\ 2:r1=0 /\\ 3:r2=1 /\\ 3:r3=0",
        genmc_assert_allowed_expr="r0 == 1 && r1 == 0 && r2 == 1 && r3 == 0",
    ),
    LitmusSpec(
        name="IRIW+rel/acq",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rel",),
            ("w:y:1:rel",),
            ("r:r0:x:acq", "r:r1:y:acq"),
            ("r:r2:y:acq", "r:r3:x:acq"),
        ),
        herd_exists="2:r0=1 /\\ 2:r1=0 /\\ 3:r2=1 /\\ 3:r3=0",
        genmc_assert_allowed_expr="r0 == 1 && r1 == 0 && r2 == 1 && r3 == 0",
    ),
    LitmusSpec(
        name="IRIW+sc-fences",
        locs=("x", "y"),
        threads=(
            ("w:x:1:rlx",),
            ("w:y:1:rlx",),
            ("r:r0:x:rlx", "f:sc", "r:r1:y:rlx"),
            ("r:r2:y:rlx", "f:sc", "r:r3:x:rlx"),
        ),
        herd_exists="2:r0=1 /\\ 2:r1=0 /\\ 3:r2=1 /\\ 3:r3=0",
        genmc_assert_allowed_expr="r0 == 1 && r1 == 0 && r2 == 1 && r3 == 0",
    ),
    LitmusSpec(
        name="IRIW+sc-accesses",
        locs=("x", "y"),
        threads=(
            ("w:x:1:sc",),
            ("w:y:1:sc",),
            ("r:r0:x:sc", "r:r1:y:sc"),
            ("r:r2:y:sc", "r:r3:x:sc"),
        ),
        herd_exists="2:r0=1 /\\ 2:r1=0 /\\ 3:r2=1 /\\ 3:r3=0",
        genmc_assert_allowed_expr="r0 == 1 && r1 == 0 && r2 == 1 && r3 == 0",
    ),
)

MO_MAP = {
    "rlx": "memory_order_relaxed",
    "acq": "memory_order_acquire",
    "rel": "memory_order_release",
    "acq_rel": "memory_order_acq_rel",
    "sc": "memory_order_seq_cst",
}


def _find_tool(name: str) -> str | None:
    found = shutil.which(name)
    if found:
        return found
    candidate = Path.home() / ".local" / "bin" / name
    if candidate.is_file() and os.access(candidate, os.X_OK):
        return str(candidate)
    return None


def _render_stmt_herd(stmt: str) -> str:
    parts = stmt.split(":")
    if parts[0] == "w":
        _, loc, val, mo = parts
        return f"  atomic_store_explicit({loc}, {val}, {MO_MAP[mo]});"
    if parts[0] == "r":
        _, reg, loc, mo = parts
        return f"  int {reg} = atomic_load_explicit({loc}, {MO_MAP[mo]});"
    if parts[0] == "f":
        _, mo = parts
        return f"  atomic_thread_fence({MO_MAP[mo]});"
    raise ValueError(f"unknown stmt {stmt!r}")


def _render_stmt_genmc(stmt: str) -> str:
    parts = stmt.split(":")
    if parts[0] == "w":
        _, loc, val, mo = parts
        return f"    atomic_store_explicit(&{loc}, {val}, {MO_MAP[mo]});"
    if parts[0] == "r":
        _, reg, loc, mo = parts
        return f"    {reg} = atomic_load_explicit(&{loc}, {MO_MAP[mo]});"
    if parts[0] == "f":
        _, mo = parts
        return f"    atomic_thread_fence({MO_MAP[mo]});"
    raise ValueError(f"unknown stmt {stmt!r}")


def render_herd_litmus(spec: LitmusSpec) -> str:
    safe_name = re.sub(r"[^A-Za-z0-9_+.-]", "_", spec.name)
    init_lines = "\n".join(f"  [{loc}] = 0;" for loc in spec.locs)
    params = ", ".join(f"atomic_int* {loc}" for loc in spec.locs)
    proc_blocks: list[str] = []
    for tidx, stmts in enumerate(spec.threads):
        body = "\n".join(_render_stmt_herd(s) for s in stmts)
        proc_blocks.append(f"P{tidx} ({params}) {{\n{body}\n}}")
    procs = "\n\n".join(proc_blocks)
    return (
        f"C {safe_name}\n"
        f"{{\n{init_lines}\n}}\n\n"
        f"{procs}\n\n"
        f"exists ({spec.herd_exists})\n"
    )


def render_genmc_c(spec: LitmusSpec) -> str:
    regs: list[str] = []
    for stmts in spec.threads:
        for s in stmts:
            parts = s.split(":")
            if parts[0] == "r":
                regs.append(parts[1])
    loc_decls = "\n".join(f"atomic_int {loc} = 0;" for loc in spec.locs)
    reg_decls = (
        "\n".join(f"int {reg} = 0;" for reg in regs)
        if regs
        else "/* no thread-local read registers */"
    )
    fn_blocks: list[str] = []
    for tidx, stmts in enumerate(spec.threads):
        body = "\n".join(_render_stmt_genmc(s) for s in stmts)
        fn_blocks.append(
            f"static void *t{tidx}(void *arg) {{\n"
            f"    (void)arg;\n"
            f"{body}\n"
            f"    return NULL;\n"
            f"}}"
        )
    tids = [f"th{i}" for i in range(len(spec.threads))]
    creates = "\n".join(
        f"    pthread_create(&th{i}, NULL, t{i}, NULL);"
        for i in range(len(spec.threads))
    )
    joins = "\n".join(
        f"    pthread_join(th{i}, NULL);" for i in range(len(spec.threads))
    )
    post_reads = "\n".join(
        f"    int {rname} = atomic_load_explicit(&{loc}, memory_order_relaxed);"
        for entry in spec.genmc_post_join_reads
        for rname, loc in (entry.split(":"),)
    )
    fns = "\n\n".join(fn_blocks)
    return (
        "#include <stdatomic.h>\n"
        "#include <pthread.h>\n"
        "#include <assert.h>\n\n"
        f"{loc_decls}\n"
        f"{reg_decls}\n\n"
        f"{fns}\n\n"
        "int main(void) {\n"
        f"    pthread_t {', '.join(tids)};\n"
        f"{creates}\n"
        f"{joins}\n"
        f"{post_reads}\n"
        f"    assert(!({spec.genmc_assert_allowed_expr}));\n"
        "    return 0;\n"
        "}\n"
    )


def run_lean_litmus(lean_root: Path) -> dict[str, dict]:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    bin_path = lean_root / ".lake" / "build" / "bin" / "rc11_litmus"
    if bin_path.is_file() and os.access(bin_path, os.X_OK):
        cmd = [str(bin_path), "--json"]
    else:
        cmd = ["lake", "exe", "rc11_litmus", "--json"]
    proc = subprocess.run(
        cmd, cwd=lean_root, env=env, capture_output=True, text=True, check=False
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"`{' '.join(cmd)}` failed (exit {proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    payload = json.loads(proc.stdout)
    if payload.get("schema") != "rc11_litmus_v1":
        raise RuntimeError(f"Unexpected schema: {payload.get('schema')!r}")
    if payload.get("passed") != payload.get("total"):
        raise RuntimeError(
            f"Lean enumeration checks reported failures: {payload.get('passed')}/{payload.get('total')}"
        )
    return {row["name"]: row for row in payload["results"]}


def run_herd7_case(herd7_bin: str, tmpdir: Path, spec: LitmusSpec) -> bool:
    slug = re.sub(r"[^A-Za-z0-9_.-]", "_", spec.name)
    litmus_path = tmpdir / f"{slug}.litmus"
    litmus_path.write_text(render_herd_litmus(spec), encoding="utf-8")
    proc = subprocess.run(
        [herd7_bin, "-model", "rc11.cat", str(litmus_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"herd7 failed on {spec.name} (exit {proc.returncode}):\n{proc.stderr}\n{proc.stdout}"
        )
    out = proc.stdout
    if re.search(r"Flag\s+Dr", out) or "Undef" in out:
        raise RuntimeError(f"herd7 reported data race / undef on {spec.name}:\n{out}")
    m = re.search(r"^Observation\s+\S+\s+(Sometimes|Always|Never)\b", out, re.MULTILINE)
    if not m:
        raise RuntimeError(f"Could not parse herd7 Observation for {spec.name}:\n{out}")
    return m.group(1) in {"Sometimes", "Always"}


def run_genmc_case(genmc_bin: str, tmpdir: Path, spec: LitmusSpec) -> bool:
    slug = re.sub(r"[^A-Za-z0-9_.-]", "_", spec.name)
    c_path = tmpdir / f"{slug}.c"
    c_path.write_text(render_genmc_c(spec), encoding="utf-8")
    proc = subprocess.run(
        [genmc_bin, "--rc11", "--disable-estimation", str(c_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    combined = f"{proc.stdout}\n{proc.stderr}"
    if proc.returncode == 0 and "No errors were detected." in combined:
        return False
    if proc.returncode == 42 and "Assertion violation:" in combined:
        return True
    raise RuntimeError(
        f"genmc returned unexpected outcome on {spec.name} (exit {proc.returncode}):\n{combined}"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--require-external",
        action="store_true",
        help="Fail instead of warning when herd7 or genmc is absent.",
    )
    args = parser.parse_args(argv)

    lean_results = run_lean_litmus(LEAN_VIRTIO_DIR)
    spec_names = {s.name for s in SPECS}
    lean_names = set(lean_results.keys())
    if spec_names != lean_names:
        missing_in_py = sorted(lean_names - spec_names)
        missing_in_lean = sorted(spec_names - lean_names)
        print(
            f"ERROR: Spec mismatch between check_rc11_litmus.py and rc11_litmus: "
            f"missing_in_py={missing_in_py}, missing_in_lean={missing_in_lean}",
            file=sys.stderr,
        )
        return 1

    # Explicitly assert the signature LB separation between ConsistentNoNTA and Consistent.
    lb = lean_results["LB"]
    if not (lb["observedNoNTA"] is True and lb["observedConsistent"] is False):
        print(
            f"ERROR: LB separation failed: expected NoNTA=true/Consistent=false, got {lb}",
            file=sys.stderr,
        )
        return 1

    herd7_bin = _find_tool("herd7")
    genmc_bin = _find_tool("genmc")

    if herd7_bin is None:
        msg = "WARNING: `herd7` not found on PATH or ~/.local/bin; skipping herd7 differential check."
        if args.require_external:
            print(f"ERROR: {msg}", file=sys.stderr)
            return 1
        print(msg, file=sys.stderr)
    if genmc_bin is None:
        msg = "WARNING: `genmc` not found on PATH or ~/.local/bin; skipping GenMC differential check."
        if args.require_external:
            print(f"ERROR: {msg}", file=sys.stderr)
            return 1
        print(msg, file=sys.stderr)

    mismatches: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:
        tmpdir = Path(tmp)
        print(
            f"{'Name':<20} | {'NoNTA':<5} | {'Lean':<5} | {'herd7':<5} | {'GenMC':<5} | Status"
        )
        print("-" * 68)
        for spec in SPECS:
            row = lean_results[spec.name]
            lean_rc11 = bool(row["observedConsistent"])
            lean_nonta = bool(row["observedNoNTA"])
            herd_str = "skip"
            genmc_str = "skip"
            ok = True

            if herd7_bin is not None:
                h_allowed = run_herd7_case(herd7_bin, tmpdir, spec)
                herd_str = "allow" if h_allowed else "forbd"
                if h_allowed != lean_rc11:
                    ok = False
                    mismatches.append(
                        f"{spec.name}: Lean RC11={lean_rc11} vs herd7={h_allowed}"
                    )

            if genmc_bin is not None:
                g_allowed = run_genmc_case(genmc_bin, tmpdir, spec)
                genmc_str = "allow" if g_allowed else "forbd"
                if g_allowed != lean_rc11:
                    ok = False
                    mismatches.append(
                        f"{spec.name}: Lean RC11={lean_rc11} vs GenMC={g_allowed}"
                    )

            nonta_str = "allow" if lean_nonta else "forbd"
            lean_str = "allow" if lean_rc11 else "forbd"
            status = "PASS" if ok else "FAIL"
            print(
                f"{spec.name:<20} | {nonta_str:<5} | {lean_str:<5} | {herd_str:<5} | {genmc_str:<5} | {status}"
            )

    if mismatches:
        print("\nERROR: Differential mismatches detected:", file=sys.stderr)
        for m in mismatches:
            print(f"  - {m}", file=sys.stderr)
        return 1

    ext_summary = []
    if herd7_bin is not None:
        ext_summary.append(f"herd7={herd7_bin}")
    if genmc_bin is not None:
        ext_summary.append(f"genmc={genmc_bin}")
    if not ext_summary:
        ext_summary.append("no external tools present (Lean self-check only)")
    print(
        f"\nOK: {len(SPECS)}/{len(SPECS)} RC11 litmus differential checks passed ({', '.join(ext_summary)})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
