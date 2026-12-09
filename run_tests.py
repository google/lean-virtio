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

"""Unified Python test runner for `lean-virtio`.

Discovers and runs:
  - Pure Lean-library suites under `tests/*/` (`tests/oracle`, `tests/reference`), and
  - Every component-local `**/tests/` directory (`traceability/tests`,
    `tools/{lint,mutation,viewer}/tests`, `conformance/auditor/{audit,explain,recorder}/tests`).

Usage::

    python3 -B run_tests.py [--oracle PATH] [--require-oracle]
                            [-s SUITE ...] [-v] [--list]
"""

from __future__ import annotations

import argparse
import os
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent
DEFAULT_ORACLE = REPO_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"
SKIP_DIRS = frozenset({".git", ".lake", ".beam", "__pycache__", "build", "dist", "third_party"})


def discover_suites() -> list[tuple[str, Path]]:
    """Return sorted `(suite_id, tests_dir)` pairs for every test directory in the repo."""
    suites: list[tuple[str, Path]] = []

    top_tests = REPO_ROOT / "tests"
    if top_tests.is_dir():
        for d in sorted(top_tests.iterdir()):
            if d.is_dir() and d.name not in SKIP_DIRS and any(d.glob("test_*.py")):
                suites.append((f"tests/{d.name}", d))

    for dirpath, dirnames, filenames in os.walk(REPO_ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        cur = Path(dirpath)
        rel = cur.relative_to(REPO_ROOT)
        if rel.parts and rel.parts[0] == "tests":
            dirnames[:] = []
            continue
        if cur.name == "tests" and cur != top_tests and any(
            fn.startswith("test_") and fn.endswith(".py") for fn in filenames
        ):
            suite_id = cur.parent.relative_to(REPO_ROOT).as_posix()
            suites.append((suite_id, cur))

    return sorted(suites, key=lambda item: item[0])


def resolve_oracle(cli_value: str | None) -> tuple[Path, bool]:
    """Return `(oracle_path, explicit)` from `--oracle`, `LEAN_VIRTIO_ORACLE`, or default."""
    if cli_value:
        return Path(cli_value).expanduser().resolve(), True
    env_value = os.environ.get("LEAN_VIRTIO_ORACLE")
    if env_value:
        return Path(env_value).expanduser().resolve(), True
    return DEFAULT_ORACLE, False


def _is_repo_module(mod: object) -> bool:
    mod_file = getattr(mod, "__file__", None)
    if not isinstance(mod_file, str):
        return False
    try:
        Path(mod_file).resolve().relative_to(REPO_ROOT)
        return True
    except ValueError:
        return False


def _select_suites(
    suites: list[tuple[str, Path]], selectors: list[str]
) -> tuple[list[tuple[str, Path]], list[str]]:
    """Select suites matching exact ID, directory prefix, or leaf component name."""
    if not selectors:
        return suites, []
    selected: list[tuple[str, Path]] = []
    seen: set[str] = set()
    unknown: list[str] = []
    for raw in selectors:
        sel = raw.strip("/")
        matches = [
            item
            for item in suites
            if item[0] == sel
            or item[0].startswith(f"{sel}/")
            or item[0].rsplit("/", 1)[-1] == sel
        ]
        if not matches:
            unknown.append(raw)
            continue
        for item in matches:
            if item[0] not in seen:
                seen.add(item[0])
                selected.append(item)
    return selected, unknown


def run_suite(tests_dir: Path, verbosity: int) -> unittest.TestResult:
    """Discover and run `test_*.py` inside `tests_dir` with isolated `sys.path`/`sys.modules`."""
    saved_path = list(sys.path)
    saved_modules = set(sys.modules)
    try:
        sys.path.insert(0, str(tests_dir))
        if tests_dir.name == "tests":
            sys.path.insert(0, str(tests_dir.parent))
        suite = unittest.defaultTestLoader.discover(
            start_dir=str(tests_dir),
            pattern="test_*.py",
            top_level_dir=str(tests_dir),
        )
        runner = unittest.TextTestRunner(verbosity=verbosity, stream=sys.stderr)
        return runner.run(suite)
    finally:
        sys.path[:] = saved_path
        for name in list(set(sys.modules) - saved_modules):
            mod = sys.modules.get(name)
            if mod is not None and _is_repo_module(mod):
                del sys.modules[name]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--oracle",
        help="path to lean_virtio_oracle (exported as LEAN_VIRTIO_ORACLE)",
    )
    parser.add_argument(
        "--require-oracle",
        action="store_true",
        help="fail instead of letting suites skip when the oracle is missing",
    )
    parser.add_argument(
        "-s",
        "--suite",
        action="append",
        default=[],
        help="run only matching suite(s), e.g. -s tests/oracle -s traceability -s conformance",
    )
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument("--list", action="store_true", help="list discovered suites and exit")
    args = parser.parse_args(argv)

    all_suites = discover_suites()
    if args.list:
        for suite_id, tests_dir in all_suites:
            rel = tests_dir.relative_to(REPO_ROOT).as_posix()
            print(f"{suite_id:<28} ({rel})")
        return 0

    suites, unknown = _select_suites(all_suites, args.suite)
    if unknown:
        print(f"run_tests: unknown suite(s): {', '.join(sorted(unknown))}", file=sys.stderr)
        return 2
    if not suites:
        print("run_tests: no test suites found", file=sys.stderr)
        return 1

    oracle, oracle_explicit = resolve_oracle(args.oracle)
    oracle_ok = oracle.is_file() and os.access(oracle, os.X_OK)
    if oracle_ok:
        os.environ["LEAN_VIRTIO_ORACLE"] = str(oracle)
    elif args.require_oracle or oracle_explicit:
        print(f"run_tests: oracle not found or not executable: {oracle}", file=sys.stderr)
        return 1
    else:
        print(
            f"run_tests: oracle not found at {oracle}; oracle-dependent tests may skip or fail",
            file=sys.stderr,
        )

    verbosity = 2 if args.verbose else 1
    summary: list[tuple[str, int, int, int, bool]] = []
    failed = False
    for suite_id, tests_dir in suites:
        print(f"\n=== {suite_id} ===", file=sys.stderr)
        res = run_suite(tests_dir, verbosity)
        executed = res.testsRun - len(res.skipped)
        ok = res.wasSuccessful() and executed > 0
        failed |= not ok
        summary.append(
            (
                suite_id,
                res.testsRun,
                len(res.failures) + len(res.errors),
                len(res.skipped),
                ok,
            )
        )

    print("\n=== test summary ===", file=sys.stderr)
    for suite_id, ran, bad, skipped, ok in summary:
        status = "PASS" if ok else "FAIL"
        print(f"{status}  {suite_id:<28} ran={ran} failed={bad} skipped={skipped}", file=sys.stderr)
    print(f"oracle: {oracle if oracle_ok else 'missing'}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
