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

"""Run every test suite of the LeanVirtio Conformance Suite.

Discovers ``conformance/*/tests/test_*.py`` and runs each component's suite
with ``unittest``. Exits 0 when every suite passes (skips are allowed, e.g.
when no C compiler or no default oracle binary is available, as long as at
least one test executes in every component) and 1 otherwise.

Usage::

    python3 -B conformance/run_tests.py [--oracle PATH] [--require-oracle]
                                        [-k COMPONENT] [-v] [--list]

``--oracle PATH`` is exported to every suite as ``LEAN_VIRTIO_ORACLE``; an
explicit ``--oracle`` or ``LEAN_VIRTIO_ORACLE`` environment variable that is
missing or not executable is an error (exit 1). If neither is set, the runner
falls back to ``<repo_root>/.lake/build/bin/lean_virtio_oracle``; when that
default is missing, oracle-dependent tests skip unless ``--require-oracle``
is given.
"""

from __future__ import annotations

import argparse
import os
import sys
import unittest
from pathlib import Path

CONFORMANCE_DIR = Path(__file__).resolve().parent
REPO_ROOT = CONFORMANCE_DIR.parent
DEFAULT_ORACLE = REPO_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"


def discover_components() -> list[Path]:
    """Returns every ``conformance/<component>/tests`` dir holding tests."""
    found = []
    for tests_dir in sorted(CONFORMANCE_DIR.glob("*/tests")):
        if tests_dir.is_dir() and any(tests_dir.glob("test_*.py")):
            found.append(tests_dir)
    return found


def resolve_oracle(cli_value: str | None) -> tuple[Path, bool]:
    """Returns ``(oracle_path, explicitly_configured)``."""
    if cli_value:
        return Path(cli_value).expanduser().resolve(), True
    env_value = os.environ.get("LEAN_VIRTIO_ORACLE")
    if env_value:
        return Path(env_value).expanduser().resolve(), True
    return DEFAULT_ORACLE, False


def _is_conformance_module(mod: object) -> bool:
    mod_file = getattr(mod, "__file__", None)
    if not isinstance(mod_file, str):
        return False
    try:
        Path(mod_file).resolve().relative_to(CONFORMANCE_DIR)
        return True
    except ValueError:
        return False


def run_component(tests_dir: Path, verbosity: int) -> unittest.TestResult:
    component = tests_dir.parent
    # Each component's tests are discovered with its own top-level dir so that
    # identically named helper modules in different components cannot clash.
    # Only evict modules originating under conformance/ so stdlib and C
    # extensions stay intact across components.
    saved_path = list(sys.path)
    saved_modules = set(sys.modules)
    try:
        sys.path.insert(0, str(tests_dir))
        sys.path.insert(0, str(component))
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
            if mod is not None and _is_conformance_module(mod):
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
        "-k",
        "--component",
        action="append",
        default=[],
        help="run only the named component(s), e.g. -k recorder -k audit",
    )
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument(
        "--list", action="store_true", help="list discovered components and exit"
    )
    args = parser.parse_args(argv)

    components = discover_components()
    if args.component:
        wanted = set(args.component)
        unknown = wanted - {c.parent.name for c in components}
        if unknown:
            print(
                f"run_tests: unknown component(s): {', '.join(sorted(unknown))}",
                file=sys.stderr,
            )
            return 2
        components = [c for c in components if c.parent.name in wanted]

    if args.list:
        for tests_dir in components:
            print(tests_dir.parent.name)
        return 0

    if not components:
        print("run_tests: no conformance/*/tests/test_*.py found", file=sys.stderr)
        return 1

    oracle, oracle_explicit = resolve_oracle(args.oracle)
    oracle_ok = oracle.is_file() and os.access(oracle, os.X_OK)
    if oracle_ok:
        os.environ["LEAN_VIRTIO_ORACLE"] = str(oracle)
    elif args.require_oracle or oracle_explicit:
        # An explicitly requested oracle (--oracle or LEAN_VIRTIO_ORACLE) that
        # is missing or non-executable is an error, never a silent skip.
        print(f"run_tests: oracle not found or not executable: {oracle}",
              file=sys.stderr)
        return 1
    else:
        print(
            f"run_tests: oracle not found at {oracle}; "
            "oracle-dependent tests will be skipped",
            file=sys.stderr,
        )

    verbosity = 2 if args.verbose else 1
    summary = []
    failed = False
    for tests_dir in components:
        name = tests_dir.parent.name
        print(f"\n=== conformance/{name} ===", file=sys.stderr)
        result = run_component(tests_dir, verbosity)
        executed = result.testsRun - len(result.skipped)
        ok = result.wasSuccessful() and executed > 0
        failed |= not ok
        summary.append(
            (
                name,
                result.testsRun,
                len(result.failures) + len(result.errors),
                len(result.skipped),
                ok,
            )
        )

    print("\n=== conformance summary ===", file=sys.stderr)
    for name, ran, bad, skipped, ok in summary:
        status = "PASS" if ok else "FAIL"
        print(
            f"{status}  {name:<10} ran={ran} failed={bad} skipped={skipped}",
            file=sys.stderr,
        )
    print(f"oracle: {oracle if oracle_ok else 'missing'}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
