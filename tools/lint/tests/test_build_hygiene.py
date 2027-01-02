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

"""Unit tests for `tools/lint/build_hygiene.py` (Rules B1-B4 and build summaries)."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
LINT_DIR = TESTS_DIR.parent
REPO_ROOT = LINT_DIR.parents[1]
if str(LINT_DIR) not in sys.path:
    sys.path.insert(0, str(LINT_DIR))

import build_hygiene as bh  # noqa: E402


def _write_tree(root: Path, files: dict[str, str]) -> None:
    for rel, content in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")


class TestBuildHygieneRules(unittest.TestCase):
    def test_b1_rejects_import_all_and_ignores_comments_and_strings(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_tree(
                root,
                {
                    "LeanVirtio.lean": (
                        "module\n"
                        "-- import all LeanVirtio.FakeComment\n"
                        "/- nested /- import all LeanVirtio.NestedComment -/ -/\n"
                        "public import LeanVirtio.Spec.Basic\n"
                        'def s := "import all LeanVirtio.InString"\n'
                    ),
                    "LeanVirtio/Spec/Basic.lean": "module\npublic def x := 1\n",
                },
            )
            errors, warnings, info = bh.check_build_hygiene(root)
            self.assertEqual(errors, [])
            self.assertEqual(warnings, [])
            self.assertEqual(info["import_all_count"], 0)

            # Inject a real `import all`.
            (root / "LeanVirtio.lean").write_text(
                "module\npublic import LeanVirtio.Spec.Basic\nimport all LeanVirtio.Spec.Basic\n",
                encoding="utf-8",
            )
            errors, _, info = bh.check_build_hygiene(root)
            self.assertEqual(info["import_all_count"], 1)
            self.assertTrue(any("B1 (ImportAllForbidden)" in e and ":3`" in e for e in errors), errors)

    def test_b2_layer_isolation_and_decoupling_rules(self) -> None:
        # Clean synthetic tree adhering to all B2a-B2f boundaries.
        base_files = {
            "LeanVirtio.lean": "module\npublic import LeanVirtio.Spec.Basic\npublic import LeanVirtio.Proofs.Device.Runtime\n",
            "LeanVirtio/Trace/Attr.lean": "module\npublic import Lean.Attributes\n",
            "LeanVirtio/Spec/Basic.lean": "module\npublic import LeanVirtio.Trace.Attr\n",
            "LeanVirtio/Proofs/Virtqueue/Split/NotificationConformance.lean": "module\npublic import LeanVirtio.Spec.Basic\n",
            "LeanVirtio/Proofs/Virtqueue/StateMachine/Helpers.lean": "module\npublic import LeanVirtio.Spec.Basic\n",
            "LeanVirtio/Proofs/Virtqueue/StateMachine/Queue.lean": "module\npublic import LeanVirtio.Proofs.Virtqueue.StateMachine.Helpers\n",
            "LeanVirtio/Proofs/Virtqueue/StateMachine/Split.lean": "module\npublic import LeanVirtio.Proofs.Virtqueue.StateMachine.Queue\n",
            "LeanVirtio/Proofs/Virtqueue/Consumer/Contracts.lean": "module\npublic import LeanVirtio.Proofs.Virtqueue.StateMachine.Helpers\n",
            "LeanVirtio/Proofs/Transport/Pci/Inv.lean": "module\npublic import LeanVirtio.Spec.Basic\n",
            "LeanVirtio/Proofs/Transport/Pci.lean": "module\npublic import LeanVirtio.Proofs.Transport.Pci.Inv\n",
            "LeanVirtio/Proofs/Device/Runtime.lean": (
                "module\n"
                "public import LeanVirtio.Proofs.Virtqueue.Consumer.Contracts\n"
                "public import LeanVirtio.Proofs.Transport.Pci.Inv\n"
            ),
            "LeanVirtio/Oracle/Main.lean": "module\npublic import LeanVirtio.Spec.Basic\n",
            "LeanVirtio/Tools/TraceExport/Main.lean": "module\npublic import Lean\npublic import LeanVirtio\n",
        }

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_tree(root, base_files)
            errors, _, _ = bh.check_build_hygiene(root)
            self.assertEqual(errors, [])

        # Each mutation should trip the corresponding B2 sub-rule.
        cases = [
            ("LeanVirtio/Spec/Basic.lean", "module\npublic import LeanVirtio.Proofs.Transport.Pci.Inv\n", "B2a (SpecLayerLeak)"),
            ("LeanVirtio.lean", "module\npublic import LeanVirtio.Oracle.Main\n", "B2b (UmbrellaToolLeak)"),
            ("LeanVirtio/Trace/Attr.lean", "module\npublic import Lean\n", "B2c (FullLeanImport)"),
            (
                "LeanVirtio/Proofs/Device/Runtime.lean",
                "module\npublic import LeanVirtio.Proofs.Virtqueue.StateMachine.Split\n",
                "B2d (DeviceStateMachineCoupling)",
            ),
            (
                "LeanVirtio/Proofs/Device/Runtime.lean",
                "module\npublic import LeanVirtio.Proofs.Transport.Pci\n",
                "B2d (DeviceTransportCoupling)",
            ),
            (
                "LeanVirtio/Proofs/Virtqueue/Consumer/Contracts.lean",
                "module\npublic import LeanVirtio.Proofs.Virtqueue.StateMachine.Split\n",
                "B2e (ConsumerStateMachineCoupling)",
            ),
            (
                "LeanVirtio/Proofs/Virtqueue/StateMachine/Queue.lean",
                "module\npublic import LeanVirtio.Proofs.Virtqueue.Split.NotificationConformance\n",
                "B2f (QueueNotificationCoupling)",
            ),
        ]
        for rel_path, mutated, expected_code in cases:
            with self.subTest(expected_code=expected_code):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    files = dict(base_files)
                    files[rel_path] = mutated
                    _write_tree(root, files)
                    errors, _, _ = bh.check_build_hygiene(root)
                    self.assertTrue(
                        any(expected_code in e for e in errors),
                        f"Expected {expected_code}, got: {errors}",
                    )

    def test_b3_dag_depth_warning_and_hard_limit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_tree(
                root,
                {
                    "LeanVirtio/Spec/A.lean": "module\n",
                    "LeanVirtio/Spec/B.lean": "module\npublic import LeanVirtio.Spec.A\n",
                    "LeanVirtio/Spec/C.lean": "module\npublic import LeanVirtio.Spec.B\n",
                    "LeanVirtio/Spec/D.lean": "module\npublic import LeanVirtio.Spec.C\n",
                },
            )
            errors, warnings, info = bh.check_build_hygiene(root, warn_dag_depth=4, max_dag_depth=5)
            self.assertEqual(errors, [])
            self.assertEqual(warnings, [])
            self.assertEqual(info["dag_max_depth"], 4)

            errors, warnings, _ = bh.check_build_hygiene(root, warn_dag_depth=3, max_dag_depth=5)
            self.assertEqual(errors, [])
            self.assertTrue(any("B3 (DagDepthWarning)" in w for w in warnings), warnings)

            errors, _, _ = bh.check_build_hygiene(root, warn_dag_depth=2, max_dag_depth=3)
            self.assertTrue(any("B3 (DagDepthExceeded)" in e for e in errors), errors)

    def test_b4_olean_size_budgets(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lib = Path(td) / "lean"
            (lib / "LeanVirtio" / "Proofs").mkdir(parents=True)
            (lib / "LeanVirtio" / "Proofs" / "Small.olean").write_bytes(b"a" * (1 * bh.MIB))
            (lib / "LeanVirtio" / "Proofs" / "Small.olean.private").write_bytes(b"b" * (2 * bh.MIB))
            (lib / "LeanVirtio" / "Proofs" / "Big.olean").write_bytes(b"c" * (1 * bh.MIB))
            (lib / "LeanVirtio" / "Proofs" / "Big.olean.private").write_bytes(b"d" * (6 * bh.MIB))

            errors, summary = bh.check_olean_sizes(
                lib, max_module_private_mib=10.0, max_total_private_mib=10.0
            )
            self.assertEqual(errors, [])
            self.assertTrue(summary["present"])
            self.assertAlmostEqual(summary["olean_mib"], 2.0, places=2)
            self.assertAlmostEqual(summary["olean_private_mib"], 8.0, places=2)
            self.assertEqual(summary["top_private"][0]["module"], "LeanVirtio.Proofs.Big")

            errors, _ = bh.check_olean_sizes(
                lib, max_module_private_mib=5.0, max_total_private_mib=7.0
            )
            self.assertTrue(any("B4 (TotalOleanPrivateBudget)" in e for e in errors), errors)
            self.assertTrue(any("B4 (ModuleOleanPrivateBudget)" in e for e in errors), errors)

    def test_lake_log_parsing_and_summary_rendering(self) -> None:
        dag = {
            "LeanVirtio.Spec.A": set(),
            "LeanVirtio.Proofs.B": {"LeanVirtio.Spec.A"},
            "LeanVirtio.Proofs.C": {"LeanVirtio.Spec.A"},
            "LeanVirtio": {"LeanVirtio.Proofs.B", "LeanVirtio.Proofs.C"},
        }
        clean_log = "\n".join(
            [
                "✔ [1/4] Built LeanVirtio.Spec.A (500ms)",
                "✔ [2/4] Built LeanVirtio.Proofs.B (35.0s)",
                "✔ [3/4] Built LeanVirtio.Proofs.C (5.0s)",
                "✔ [4/4] Built LeanVirtio (200ms)",
            ]
        )
        advisories, metrics = bh.analyze_build_log(
            clean_log,
            dag,
            wall_seconds=36.0,
            min_theoretical_parallelism=5.0,
            warn_module_seconds=30.0,
        )
        self.assertTrue(metrics["is_clean_build"])
        self.assertEqual(metrics["rebuilt_jobs"], 4)
        self.assertEqual(metrics["unpacked_jobs"], 0)
        self.assertAlmostEqual(metrics["critical_path_s"], 35.7, places=2)
        self.assertTrue(any("Theoretical parallelism dropped" in a for a in advisories), advisories)
        self.assertTrue(any("Slow module `LeanVirtio.Proofs.B`" in a for a in advisories), advisories)

        md = bh.render_markdown_summary(
            errors=[],
            warnings=advisories,
            hygiene={"import_all_count": 0, "dag_max_depth": 3, "module_count": 4},
            olean={"present": False},
            build_metrics=metrics,
            max_dag_depth=22,
        )
        self.assertIn("## LeanVirtio Build Hygiene & Summary (WARN)", md)
        self.assertIn("Weighted critical path", md)
        self.assertIn("Slowest Rebuilt Jobs", md)

        # Cached incremental build log
        incr_log = "\n".join(
            [
                "✔ [1/4] Unpacked LeanVirtio.Spec.A",
                "✔ [2/4] Unpacked LeanVirtio.Proofs.C",
                "✔ [3/4] Built LeanVirtio.Proofs.B (4.2s)",
                "✔ [4/4] Unpacked LeanVirtio",
            ]
        )
        advisories_i, metrics_i = bh.analyze_build_log(incr_log, dag, wall_seconds=4.5)
        self.assertFalse(metrics_i["is_clean_build"])
        self.assertEqual(metrics_i["rebuilt_jobs"], 1)
        self.assertEqual(metrics_i["unpacked_jobs"], 3)
        self.assertEqual(advisories_i, [])

    def test_cli_passes_on_live_repository(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            summary_path = Path(td) / "summary.md"
            json_path = Path(td) / "metrics.json"
            rc = bh.main(
                [
                    "--repo-root",
                    str(REPO_ROOT),
                    "--summary-out",
                    str(summary_path),
                    "--json-out",
                    str(json_path),
                ]
            )
            self.assertEqual(rc, 0)
            self.assertIn("## LeanVirtio Build Hygiene & Summary (PASS)", summary_path.read_text(encoding="utf-8"))
            doc = json.loads(json_path.read_text(encoding="utf-8"))
            self.assertTrue(doc["ok"])
            self.assertEqual(doc["hygiene"]["import_all_count"], 0)


if __name__ == "__main__":
    unittest.main()
