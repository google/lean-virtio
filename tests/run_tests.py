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

"""Unified Python test runner for `lean-virtio/tests/`.

Discovers and runs `tests/<suite>/test_*.py` across `oracle`, `reference_sim`,
`mutation`, `trace`, and `viewer` suites.

Usage::

    python3 -B tests/run_tests.py [-s SUITE] [-v] [--list] [--with-conformance]
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = TESTS_DIR.parent


def discover_suites() -> list[Path]:
    """Return every `tests/<suite>` directory containing `test_*.py` modules."""
    suites: list[Path] = []
    for d in sorted(TESTS_DIR.iterdir()):
        if d.is_dir() and any(d.glob("test_*.py")):
            suites.append(d)
    return suites


def run_suite(suite_dir: Path, verbosity: int) -> unittest.TestResult:
    saved_path = list(sys.path)
    try:
        suite = unittest.defaultTestLoader.discover(
            start_dir=str(suite_dir),
            pattern="test_*.py",
            top_level_dir=str(suite_dir),
        )
        runner = unittest.TextTestRunner(verbosity=verbosity, stream=sys.stderr)
        return runner.run(suite)
    finally:
        sys.path[:] = saved_path


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "-s",
        "--suite",
        action="append",
        default=[],
        help="run only the named suite(s), e.g. -s oracle -s trace",
    )
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument("--list", action="store_true", help="list discovered suites and exit")
    parser.add_argument(
        "--with-conformance",
        action="store_true",
        help="also invoke `conformance/run_tests.py` after the core suites",
    )
    args = parser.parse_args(argv)

    suites = discover_suites()
    if args.suite:
        wanted = set(args.suite)
        unknown = wanted - {s.name for s in suites}
        if unknown:
            print(f"run_tests: unknown suite(s): {', '.join(sorted(unknown))}", file=sys.stderr)
            return 2
        suites = [s for s in suites if s.name in wanted]

    if args.list:
        for s in suites:
            print(s.name)
        return 0

    if not suites:
        print("run_tests: no tests/*/test_*.py suites found", file=sys.stderr)
        return 1

    verbosity = 2 if args.verbose else 1
    summary: list[tuple[str, int, int, int, bool]] = []
    failed = False
    for s in suites:
        print(f"\n=== tests/{s.name} ===", file=sys.stderr)
        res = run_suite(s, verbosity)
        executed = res.testsRun - len(res.skipped)
        ok = res.wasSuccessful() and executed > 0
        failed |= not ok
        summary.append((s.name, res.testsRun, len(res.failures) + len(res.errors), len(res.skipped), ok))

    if args.with_conformance:
        conf_runner = REPO_ROOT / "conformance" / "run_tests.py"
        print("\n=== conformance/run_tests.py ===", file=sys.stderr)
        rc = subprocess.run([sys.executable, "-B", str(conf_runner)], cwd=str(REPO_ROOT)).returncode
        failed |= rc != 0
        summary.append(("conformance", 1, 0 if rc == 0 else 1, 0, rc == 0))

    print("\n=== tests summary ===", file=sys.stderr)
    for name, ran, bad, skipped, ok in summary:
        status = "PASS" if ok else "FAIL"
        print(f"{status}  {name:<15} ran={ran} failed={bad} skipped={skipped}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
