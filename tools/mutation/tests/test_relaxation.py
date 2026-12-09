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

"""Unit tests for the out-of-tree Lean specification-relaxation mutation runner."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

TESTS_DIR = Path(__file__).resolve().parent
MUTATION_DIR = TESTS_DIR.parent
LEAN_VIRTIO_DIR = MUTATION_DIR.parents[1]
for _p in (LEAN_VIRTIO_DIR / "traceability", MUTATION_DIR, LEAN_VIRTIO_DIR / "tools" / "lint"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import check_trace  # noqa: E402
import relaxation as srm  # noqa: E402


class TestLeanSpecRelaxationCatalog(unittest.TestCase):
    def test_all_mutant_anchors_apply_and_cover_ported_and_paired_families(self) -> None:
        count = srm.validate_all_mutants_apply()
        self.assertGreaterEqual(count, 115)
        cats = {m.category for m in srm.MUTANTS}
        self.assertEqual(cats, {"ported_ref", "conjunct_drop", "paired_clause"})
        ported = [m for m in srm.MUTANTS if m.category == "ported_ref"]
        self.assertEqual(len(ported), 52)

        req_doc = check_trace.load_requirements_doc(LEAN_VIRTIO_DIR / "traceability" / "ledgers")
        valid_req_ids = {r["id"] for r in req_doc["requirements"]}
        for m in srm.MUTANTS:
            self.assertIn(m.req_id, valid_req_ids, f"{m.mutant_id} cites unknown requirement {m.req_id}")
            for ed in m.edits:
                self.assertTrue(
                    ed.rel_path.startswith(("LeanVirtio/Spec/Basic.lean", "LeanVirtio/Spec/Features.lean", "LeanVirtio/Spec/Virtqueue/")),
                    f"unexpected mutant target path: {ed.rel_path}",
                )
                self.assertNotIn("/Proofs", ed.rel_path)
                self.assertNotIn("/Ambiguities", ed.rel_path)

    def test_live_out_of_tree_stateful_mutant_killed_by_strong_theorems_and_oracle(self) -> None:
        """Smoke-test live out-of-tree compilation on `M00_NOTIFY_ON_ZERO_USED` (which previously
        survived `LeanVirtio/Virtqueue/State/Proofs/QueueState.lean` prior to bidirectional strengthening)."""
        if not (srm.LEAN_VIRTIO_DIR / ".lake" / "build" / "bin" / "lean_virtio_oracle").is_file():
            self.skipTest("lean_virtio_oracle not built yet")
        report = srm.run_suite(
            mutant_ids=["M00_NOTIFY_ON_ZERO_USED", "P16_PAIR_CONSUMER_WRITE_DROP_PAYLOAD_LEN"],
            workers=2,
        )
        self.assertEqual(report["unexpected_strong_theorems_survivals"], [])
        self.assertEqual(report["oracle_build_failures"], [])
        self.assertEqual(report["scenario_survivals"], [])
        for row in report["results"]:
            self.assertTrue(row["lean_virtio_compiled"])
            self.assertTrue(row["killed_by_theorems"])
            self.assertGreater(row["scenario_kill_count"], 0)


if __name__ == "__main__":
    unittest.main()
