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

"""Tests for the Lean-free queue conformance suite (`conformance/queue/`).

Covers the Python runner and the C99 runner in both checking modes (full and
`--structural-only`), the built-in negative self-tests, the payload-mutated
synthetic reference (passes structural-only, fails full), structural mutants
of the synthetic reference that must fail in BOTH modes, and the optional
`lean_virtio_oracle` cross-check.

Run: python3 -B -m unittest discover -s conformance/queue/tests -v
"""

from __future__ import annotations

import base64
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

TESTS_DIR = Path(__file__).resolve().parent
QUEUE_DIR = TESTS_DIR.parent
REPO_ROOT = QUEUE_DIR.parents[1]
RUNNER_PY = TESTS_DIR / "run_conformance.py"
VECTORS_DIR = QUEUE_DIR / "vectors"
C_DIR = QUEUE_DIR / "c"
C_SRC = C_DIR / "conformance_runner.c"

EXPECTED_SUITES = 4
EXPECTED_VECTORS = 68
EXPECTED_STEPS = 85
C_FLAGS = ["-std=c99", "-O1", "-Wall", "-Wextra", "-Werror", "-pedantic"]
C_STRICT_FLAGS = ["-Wshadow", "-Wconversion"]
SANITIZER_FLAGS = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                   "-fno-omit-frame-pointer"]
# `vq_conf_run_opts.check_flags` bits (conformance_runner.h).
STRUCTURAL_ONLY = 1
CONTINUE_ON_ERROR = 2


def _load_runner_module():
    spec = importlib.util.spec_from_file_location("queue_run_conformance", RUNNER_PY)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


rc = _load_runner_module()


def _oracle_path() -> Path:
    return rc.resolve_oracle_path(None)


def _run(cmd: list[str], *, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    # Run from an unrelated working directory to prove cwd independence.
    with tempfile.TemporaryDirectory() as cwd:
        return subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=600,
        )


def _all_vectors() -> list[dict]:
    out: list[dict] = []
    for sf in sorted(VECTORS_DIR.glob("*.json")):
        out.extend(json.loads(sf.read_text(encoding="utf-8"))["vectors"])
    return out


# Vectors that publish indirect chains (and so need VIRTIO_F_INDIRECT_DESC).
EXPECTED_INDIRECT_VECTORS = 11
EXPECTED_INDIRECT_STEPS = 12
# Vectors with more than one completion (12 of them do not use indirect chains).
EXPECTED_MULTI_POP_VECTORS = 13
NO_INDIRECT_MASK = "0xd20000000"  # VERSION_1 | EVENT_IDX | RING_PACKED | IN_ORDER


def _multi_pop_ids() -> list[str]:
    return [
        v["id"] for v in _all_vectors() if v["projections"]["queue_api"]["expected_pops"] > 1
    ]


def _vectors_with_must_irq() -> int:
    return sum(
        any(s["notify_obligation"] == "MUST" for s in v["allowed_outcomes"]["oasis_strict"]["steps"])
        for v in _all_vectors()
    )


def _step_counts(vectors: list[dict]) -> tuple[int, int]:
    """(KickQueue steps, strict `MAY` steps) of `vectors`."""
    steps = may = 0
    for v in vectors:
        s_steps = v["allowed_outcomes"]["oasis_strict"]["steps"]
        steps += len(s_steps)
        may += sum(s["notify_obligation"] == "MAY" for s in s_steps)
    return steps, may


def _needs_indirect(vec: dict) -> bool:
    return bool(rc.vector_required_features(vec) & rc.VQ_F_INDIRECT_DESC)


# Negative self-test counts (`negative_selftests_passed`), per checking mode.
EXPECTED_NEG_FULL = 8
EXPECTED_NEG_STRUCTURAL = 7


def _parse_probe(stdout: str) -> dict[str, int]:
    line = next(ln for ln in stdout.splitlines() if ln.startswith("rc="))
    return {k: int(v) for k, v in (tok.split("=", 1) for tok in line.split())}

def _write_corrupted_vectors(dst: Path) -> None:
    """Copy the suites into `dst` with two vectors corrupted (2 failures expected)."""
    for sf in sorted(VECTORS_DIR.glob("*.json")):
        doc = json.loads(sf.read_text(encoding="utf-8"))
        for vec in doc["vectors"]:
            if vec["id"] == "vq_split_09_ring_slot_wrap_q4_s6":
                step = vec["allowed_outcomes"]["oasis_strict"]["steps"][3]
                step["expected_completions"][0]["id"] += 1
            elif vec["id"] == "vq_packed_12_batch_two_chains_one_kick":
                vec["projections"]["guest"]["final_used_idx"] += 1
        (dst / sf.name).write_text(json.dumps(doc), encoding="utf-8")


def _rewrite_setup_queue(vec: dict, fn) -> None:
    """Apply `fn(raw, payload_offset)` to every SetupQueue record of `vec`."""
    raw = bytearray(base64.b64decode(vec["vtrace_b64"]))
    pos = 16
    while pos + 4 <= len(raw):
        plen = int.from_bytes(raw[pos + 2 : pos + 4], "little")
        if raw[pos + 1] == 0x02:
            fn(raw, pos + 4)
        pos += 4 + plen
    vec["vtrace_b64"] = base64.b64encode(bytes(raw)).decode()
    vec["vtrace_sha256"] = hashlib.sha256(bytes(raw)).hexdigest()


def _write_ring_footprint_suites(dst: Path) -> None:
    """Two suites whose rings pass the 4-byte header checks but overrun RAM."""
    ram = 1048576
    split = json.loads((VECTORS_DIR / "split_conformance.json").read_text(encoding="utf-8"))
    sv = split["vectors"][0]
    # Split used ring at ram_size - 4: only flags/idx fit.
    _rewrite_setup_queue(sv, lambda r, p: r.__setitem__(slice(p + 20, p + 28),
                                                        (ram - 4).to_bytes(8, "little")))
    packed = json.loads((VECTORS_DIR / "packed_conformance.json").read_text(encoding="utf-8"))
    pv = packed["vectors"][0]

    def big_packed(r: bytearray, p: int) -> None:
        r[p + 2 : p + 4] = (2048).to_bytes(2, "little")
        r[p + 4 : p + 12] = (ram - 16).to_bytes(8, "little")

    _rewrite_setup_queue(pv, big_packed)
    for name, vec in (("a_split.json", sv), ("b_packed.json", pv)):
        doc = {"format_version": 2, "suite": name, "vector_count": 1, "vectors": [vec]}
        (dst / name).write_text(json.dumps(doc), encoding="utf-8")


class VectorInventoryTest(unittest.TestCase):
    def test_vector_inventory_is_the_screened_set(self) -> None:
        vecs = _all_vectors()
        self.assertEqual(len(vecs), EXPECTED_VECTORS)
        self.assertEqual(len({v["id"] for v in vecs}), EXPECTED_VECTORS)
        for v in vecs:
            self.assertEqual(v["device_kind"], "queue_only", v["id"])


class PythonRunnerCliTest(unittest.TestCase):
    def _py(self, *args: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
        return _run([sys.executable, "-B", str(RUNNER_PY), *args], env=env)

    def test_full_mode_passes_with_default_vectors(self) -> None:
        res = self._py()
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("[PASS]", res.stdout)
        self.assertIn("(full mode)", res.stdout)
        self.assertIn(f"{EXPECTED_SUITES} suites, {EXPECTED_VECTORS} vectors, "
                      f"{EXPECTED_STEPS} steps", res.stdout)
        self.assertIn("4 twin groups", res.stdout)
        self.assertIn("8 negative self-tests", res.stdout)

    def test_structural_only_mode_passes(self) -> None:
        res = self._py("--structural-only", str(VECTORS_DIR))
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("(structural-only mode)", res.stdout)
        self.assertIn(f"{EXPECTED_VECTORS} vectors", res.stdout)
        self.assertIn("twin-group digests skipped", res.stdout)
        self.assertIn("7 negative self-tests", res.stdout)

    def test_each_suite_file_passes_in_both_modes(self) -> None:
        for sf in sorted(VECTORS_DIR.glob("*.json")):
            for extra in ([], ["--structural-only"]):
                with self.subTest(suite=sf.name, mode=extra):
                    res = self._py(*extra, str(sf))
                    self.assertEqual(res.returncode, 0, res.stderr)

    def test_payload_mutant_passes_structural_and_fails_full(self) -> None:
        res = self._py("--structural-only", "--reference-mutation", "payload")
        self.assertEqual(res.returncode, 0, res.stderr)
        res = self._py("--reference-mutation", "payload")
        self.assertEqual(res.returncode, 1, res.stdout)
        self.assertIn("[FAIL] vector vq_consumer_01_split_exact_used_len_single: queue_api "
                      "canonical payload", res.stderr)
        # The vector's OASIS note is printed under the failure, and the run
        # suggests structural-only mode because every failure is a payload check.
        self.assertIn("    spec: OASIS §2.7.5.1", res.stderr)
        self.assertIn("[HINT] every failure is a synthetic canonical-payload check", res.stderr)
        self.assertIn("[FAIL] oasis-python-reference-payload-mutant (full mode): 1 vector(s) "
                      "failed, 0 passed, 0 skipped;", res.stderr)

    def test_no_indirect_skips_exactly_the_indirect_vectors(self) -> None:
        for args in (["--no-indirect"], ["--supported-features", NO_INDIRECT_MASK],
                     [f"--supported-features={NO_INDIRECT_MASK}", "--structural-only"]):
            with self.subTest(args=args):
                res = self._py(*args)
                self.assertEqual(res.returncode, 0, res.stderr)
                n_ok = EXPECTED_VECTORS - EXPECTED_INDIRECT_VECTORS
                n_steps = EXPECTED_STEPS - EXPECTED_INDIRECT_STEPS
                self.assertIn(f"{EXPECTED_SUITES} suites, {n_ok} vectors, {n_steps} steps",
                              res.stdout)
                self.assertIn(f"[SKIP] {EXPECTED_INDIRECT_VECTORS} vectors skipped", res.stdout)
                self.assertEqual(res.stderr.count("[SKIP] vector "), EXPECTED_INDIRECT_VECTORS)

    def test_feature_mask_validation_and_skip_everything(self) -> None:
        self.assertEqual(self._py("--supported-features", "zz").returncode, 2)
        # Every consumer vector needs EVENT_IDX, so this mask skips the whole suite.
        res = self._py("--supported-features", "0x100000000",
                       str(VECTORS_DIR / "consumer_conformance.json"))
        self.assertEqual(res.returncode, 1)
        self.assertIn("No vectors were checked (10 skipped by the feature filter)", res.stderr)

    def test_continue_on_error_reports_every_payload_failure(self) -> None:
        res = self._py("--continue-on-error", "--reference-mutation", "payload")
        self.assertEqual(res.returncode, 1)
        self.assertIn(f"{EXPECTED_VECTORS} vector(s) failed, 0 passed, 0 skipped", res.stderr)
        for vid in _multi_pop_ids():
            self.assertIn(f"{vid}: queue_api canonical payload projection mismatch: response "
                          "FNV-1a", res.stderr)
        # Default fail-fast mode still stops at the first failing vector.
        res = self._py("--reference-mutation", "payload")
        self.assertEqual(res.returncode, 1)
        self.assertEqual(res.stderr.count("canonical payload"), 1, res.stderr)

    def test_continue_on_error_on_corrupted_suite_names_step_and_values(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            _write_corrupted_vectors(Path(tmp))
            res = self._py("--continue-on-error", tmp)
            self.assertEqual(res.returncode, 1)
            self.assertIn(f"2 vector(s) failed, {EXPECTED_VECTORS - 2} passed, 0 skipped",
                          res.stderr)
            self.assertIn("vq_split_09_ring_slot_wrap_q4_s6: step 3 [oasis_strict]: completion id "
                          "mismatch at [0]: expected=", res.stderr)
            self.assertIn("vq_packed_12_batch_two_chains_one_kick: guest projection mismatch: "
                          "final_used_idx expected=", res.stderr)

    def test_ring_footprints_outside_ram_fail_cleanly_in_python(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            _write_ring_footprint_suites(Path(tmp))
            res = self._py("--continue-on-error", tmp)
            self.assertEqual(res.returncode, 1, res.stdout)
            self.assertIn("SetupQueue: split used ring does not fit in guest RAM", res.stderr)
            self.assertIn("SetupQueue: packed descriptor ring does not fit in guest RAM",
                          res.stderr)
            self.assertEqual(res.stderr.count("[FAIL] vector "), 2, res.stderr)
            self.assertNotIn("Traceback", res.stderr)

    def test_truncated_publish_packed_chain_handled_cleanly_in_python(self) -> None:
        doc = json.loads((VECTORS_DIR / "packed_conformance.json").read_text(encoding="utf-8"))
        vec = copy.deepcopy(doc["vectors"][0])
        # Build a VTR1 trace with a truncated PublishPackedChain (claims desc_count=5 in 12 bytes).
        raw = bytearray(base64.b64decode(vec["vtrace_b64"]))
        bad_payload = bytes([0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0])
        bad_rec = bytes([0, 0x0B]) + len(bad_payload).to_bytes(2, "little") + bad_payload
        # Keep header + SetupQueue/Negotiate/Activate up to first PublishPackedChain, then inject.
        new_raw = bytes(raw[:16]) + bad_rec
        vec["vtrace_b64"] = base64.b64encode(new_raw).decode()
        vec["vtrace_sha256"] = hashlib.sha256(new_raw).hexdigest()
        suite = {"format_version": 2, "suite": "trunc_packed", "vector_count": 1, "vectors": [vec]}
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "trunc.json"
            p.write_text(json.dumps(suite), encoding="utf-8")
            res = self._py(str(p))
            self.assertEqual(res.returncode, 1, res.stdout)
            self.assertNotIn("Traceback", res.stderr)
            self.assertIn("[FAIL]", res.stderr)

    def test_missing_oracle_is_reported(self) -> None:
        env = dict(os.environ, LEAN_VIRTIO_ORACLE="/nonexistent/lean_virtio_oracle")
        res = self._py("--verify-with-lean-oracle", env=env)
        self.assertEqual(res.returncode, 1)
        self.assertIn("Lean oracle binary not found", res.stderr)
        res = self._py("--oracle", "/nonexistent/lean_virtio_oracle")
        self.assertEqual(res.returncode, 1)
        self.assertIn("/nonexistent/lean_virtio_oracle", res.stderr)


class PythonCheckSemanticsTest(unittest.TestCase):
    """In-process checks of what each mode does and does not enforce."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.vecs = {v["id"]: v for v in _all_vectors()}

    def _exec(self, vid: str, **kw):
        vec = self.vecs[vid]
        hdr, records = rc.decode_and_validate_vtr1(base64.b64decode(vec["vtrace_b64"]))
        return vec, rc.execute_vtr1_reference(hdr, records, **kw)

    def _strict_step(self, vec: dict, idx: int = 0) -> dict:
        return vec["allowed_outcomes"]["oasis_strict"]["steps"][idx]

    def test_all_vectors_pass_in_both_modes(self) -> None:
        for vid, vec in self.vecs.items():
            for so in (False, True):
                with self.subTest(vector=vid, structural_only=so):
                    rc.validate_vector_schema_and_execute(vec, None, structural_only=so)

    def test_payload_mutation_is_payload_only(self) -> None:
        for vid, vec in self.vecs.items():
            with self.subTest(vector=vid):
                rc.validate_vector_schema_and_execute(
                    vec, None, structural_only=True, reference_mutation="payload"
                )

    def test_payload_mutation_detected_in_full_mode(self) -> None:
        rejected = 0
        for vec in self.vecs.values():
            try:
                rc.validate_vector_schema_and_execute(vec, None, reference_mutation="payload")
            except ValueError:
                rejected += 1
        # Every vector writes at least one response byte, so every digest changes.
        self.assertEqual(rejected, EXPECTED_VECTORS)

    def test_payload_digest_checked_on_multi_pop_vectors(self) -> None:
        multi = _multi_pop_ids()
        self.assertEqual(len(multi), EXPECTED_MULTI_POP_VECTORS)
        for vid in multi:
            with self.subTest(vector=vid):
                with self.assertRaisesRegex(ValueError, "response FNV-1a"):
                    rc.validate_vector_schema_and_execute(
                        self.vecs[vid], None, reference_mutation="payload"
                    )
                rc.validate_vector_schema_and_execute(
                    self.vecs[vid], None, structural_only=True, reference_mutation="payload"
                )

    def test_required_features_and_filter(self) -> None:
        indirect = {vid for vid, v in self.vecs.items()
                    if rc.vector_required_features(v) & rc.VQ_F_INDIRECT_DESC}
        self.assertEqual(len(indirect), EXPECTED_INDIRECT_VECTORS)
        self.assertTrue(all("indirect" in vid for vid in indirect), indirect)
        for v in self.vecs.values():
            self.assertEqual(rc.vector_required_features(v) & rc.VQ_F_VERSION_1, 0)
            self.assertEqual(rc.unsupported_features(v, 0), 0)
        mask = rc.resolve_supported_features(0, True)
        self.assertEqual(mask, int(NO_INDIRECT_MASK, 16))
        self.assertEqual(rc.resolve_supported_features(0, False), 0)
        self.assertEqual(rc.resolve_supported_features(0x130000000, True), 0x120000000)
        skipped = {vid for vid, v in self.vecs.items() if rc.unsupported_features(v, mask)}
        self.assertEqual(skipped, indirect)

    def test_step_failures_name_step_policy_and_values(self) -> None:
        vec = copy.deepcopy(self.vecs["vq_split_09_ring_slot_wrap_q4_s6"])
        exp = vec["allowed_outcomes"]["amb01_permissive"]["steps"][4]["expected_completions"][0]
        exp["id"] += 1
        with self.assertRaisesRegex(
            ValueError,
            r"vq_split_09_ring_slot_wrap_q4_s6: step 4 \[amb01_permissive\]: completion id "
            rf"mismatch at \[0\]: expected={exp['id']} got={exp['id'] - 1}",
        ):
            rc.validate_vector_schema_and_execute(vec, None)

    def test_negative_selftests_pass_in_both_modes(self) -> None:
        sample = next(iter(self.vecs.values()))
        self.assertEqual(rc.run_negative_selftests(sample), 8)
        self.assertEqual(rc.run_negative_selftests(sample, structural_only=True), 7)

    def test_structural_mode_still_rejects_canary_overwrite(self) -> None:
        vec, res = self._exec("vq_split_01_wo_q8", corrupt_ro_canary=True)
        with self.assertRaises(ValueError):
            rc.validate_step_against_policy_spec(self._strict_step(vec), res.steps[0])
        with self.assertRaisesRegex(ValueError, "write_confinement"):
            rc.validate_step_against_policy_spec(
                self._strict_step(vec), res.steps[0], structural_only=True
            )

    def test_structural_mode_still_rejects_used_len_over_capacity(self) -> None:
        vec, res = self._exec("vq_split_01_wo_q8", inflate_used_len=True)
        with self.assertRaisesRegex(ValueError, "max_writable_len"):
            rc.validate_step_against_policy_spec(
                self._strict_step(vec), res.steps[0], structural_only=True
            )

    def test_structural_mode_accepts_shorter_used_len(self) -> None:
        vec, res = self._exec("vq_split_05_rw_two_desc_sg")
        obs = res.steps[0]
        obs.completions = [(cid, clen // 2) for cid, clen in obs.completions]
        rc.validate_step_against_policy_spec(self._strict_step(vec), obs, structural_only=True)
        with self.assertRaisesRegex(ValueError, "canonical_used_len"):
            rc.validate_step_against_policy_spec(self._strict_step(vec), obs)

    def test_out_of_order_completion_allowed_without_in_order(self) -> None:
        # OASIS lets a device use buffers in any order unless VIRTIO_F_IN_ORDER
        # is negotiated: reversed completions pass both modes.
        for vid in ("vq_split_10_batch_three_chains_one_kick",
                    "vq_split_15_batch_cross_used_event_mid_batch",
                    "vq_packed_12_batch_two_chains_one_kick"):
            vec, res = self._exec(vid)
            obs = res.steps[0]
            self.assertFalse(obs.features & rc.VQ_F_IN_ORDER, vid)
            self.assertGreaterEqual(len(obs.completions), 2)
            obs.completions.reverse()
            for so in (False, True):
                with self.subTest(vector=vid, structural_only=so):
                    for pol in ("oasis_strict", "amb01_permissive"):
                        step = vec["allowed_outcomes"][pol]["steps"][0]
                        rc.validate_step_against_policy_spec(step, obs, structural_only=so)
            # A wrong id is still rejected, naming the outstanding ids.
            obs.completions[0] = (99, obs.completions[0][1])
            with self.assertRaisesRegex(ValueError, r"completion id mismatch at \[0\]: "
                                        r"expected=one of \[.*\] got=99"):
                rc.validate_step_against_policy_spec(
                    self._strict_step(vec), obs, structural_only=True
                )

    def test_in_order_still_requires_fifo_completion(self) -> None:
        for vid in ("vq_split_20_in_order_multi_chain_batch",
                    "vq_packed_18_in_order_two_chain_batch"):
            vec, res = self._exec(vid)
            obs = res.steps[0]
            self.assertTrue(obs.features & rc.VQ_F_IN_ORDER, vid)
            obs.completions.reverse()
            for so in (False, True):
                with self.subTest(vector=vid, structural_only=so):
                    with self.assertRaisesRegex(ValueError, "VIRTIO_F_IN_ORDER: FIFO order"):
                        rc.validate_step_against_policy_spec(
                            self._strict_step(vec), obs, structural_only=so
                        )

    def test_used_projection_is_order_insensitive_without_in_order(self) -> None:
        vec = copy.deepcopy(self.vecs["vq_split_10_batch_three_chains_one_kick"])
        vec["projections"]["guest"]["used_elements"].reverse()
        vec["projections"]["queue_api"]["canonical_used_elems"].reverse()
        for so in (False, True):
            rc.validate_vector_schema_and_execute(vec, None, structural_only=so)
        vec = copy.deepcopy(self.vecs["vq_split_20_in_order_multi_chain_batch"])
        vec["projections"]["guest"]["used_elements"].reverse()
        with self.assertRaisesRegex(ValueError, "used id projection"):
            rc.validate_vector_schema_and_execute(vec, None, structural_only=True)

    def test_structural_mode_still_rejects_missing_completion(self) -> None:
        vec, res = self._exec("vq_split_01_wo_q8")
        obs = res.steps[0]
        obs.completions = []
        with self.assertRaisesRegex(ValueError, "completion count"):
            rc.validate_step_against_policy_spec(
                self._strict_step(vec), obs, structural_only=True
            )

    def test_structural_mode_still_enforces_irq_obligations(self) -> None:
        vec, res = self._exec("vq_split_14_no_event_idx_default_must_irq")
        step = self._strict_step(vec)
        self.assertEqual(step["notify_obligation"], "MUST")
        obs = res.steps[0]
        obs.irq_fired = False
        with self.assertRaisesRegex(ValueError, "irq_fired"):
            rc.validate_step_against_policy_spec(step, obs, structural_only=True)

    def test_structural_mode_still_checks_used_id_projection(self) -> None:
        vec = copy.deepcopy(self.vecs["vq_split_01_wo_q8"])
        vec["projections"]["guest"]["used_elements"][0][0] += 1
        with self.assertRaisesRegex(ValueError, "used id projection"):
            rc.validate_vector_schema_and_execute(vec, None, structural_only=True)

    # --- Check precedence: root cause before the downstream interrupt --------

    def test_zero_completions_reports_completion_count_not_irq(self) -> None:
        # A device that rejects the chain completes nothing and fires no
        # interrupt: the primary diagnostic must be the completion count.
        vec, res = self._exec("vq_split_14_no_event_idx_default_must_irq")
        step = self._strict_step(vec)
        self.assertEqual(step["notify_obligation"], "MUST")
        self.assertEqual(len(step["expected_completions"]), 1)
        obs = res.steps[0]
        obs.completions = []
        obs.irq_fired = False
        for so in (False, True):
            with self.subTest(structural_only=so):
                with self.assertRaisesRegex(
                    ValueError, r"^completion count mismatch: expected=1 got=0$"
                ):
                    rc.validate_step_against_policy_spec(step, obs, structural_only=so)

    def test_needs_reset_and_confinement_precede_irq(self) -> None:
        vec, res = self._exec("vq_split_14_no_event_idx_default_must_irq")
        step = self._strict_step(vec)
        obs = res.steps[0]
        obs.needs_reset = True
        obs.completions = []
        obs.irq_fired = False
        with self.assertRaisesRegex(ValueError, r"^needs_reset mismatch"):
            rc.validate_step_against_policy_spec(step, obs, structural_only=True)
        vec, res = self._exec("vq_split_14_no_event_idx_default_must_irq", corrupt_ro_canary=True)
        obs = res.steps[0]
        obs.irq_fired = False
        for so in (False, True):
            with self.subTest(structural_only=so):
                with self.assertRaisesRegex(ValueError, r"^unauthorized guest-RAM modification"):
                    rc.validate_step_against_policy_spec(step, obs, structural_only=so)
        # Over-capacity used.len is reported before a missing interrupt too.
        vec, res = self._exec("vq_split_14_no_event_idx_default_must_irq", inflate_used_len=True)
        obs = res.steps[0]
        obs.irq_fired = False
        with self.assertRaisesRegex(ValueError, r"exceeds max_writable_len"):
            rc.validate_step_against_policy_spec(step, obs, structural_only=True)

    def test_python_cli_failure_summary_counts_passing_vectors_only(self) -> None:
        res = _run([sys.executable, "-B", str(RUNNER_PY), "--continue-on-error",
                    "--reference-mutation=payload", str(VECTORS_DIR)])
        self.assertEqual(res.returncode, 1)
        self.assertIn(f"{EXPECTED_VECTORS} vector(s) failed, 0 passed, 0 skipped; 0 steps of "
                      f"passing vectors checked, {EXPECTED_NEG_FULL} negative self-tests "
                      "passed.", res.stderr)

    def test_negative_write_confinement_rejected_in_python(self) -> None:
        vec = copy.deepcopy(self.vecs["vq_split_01_wo_q8"])
        vec["allowed_outcomes"]["oasis_strict"]["steps"][0]["write_confinement"] = [[0, -1]]
        with self.assertRaisesRegex(ValueError, "write_confinement"):
            rc.validate_vector_schema_and_execute(vec, None, structural_only=True)

    def test_large_packed_queue_size_2048_passes_in_python(self) -> None:
        vec = copy.deepcopy(self.vecs["vq_packed_01_single_wo_enable_q8"])
        vec["queue_size"] = 2048
        vec["ring_layout"]["desc_gpa"] = 0x80000

        def set_q2048(raw: bytearray, p: int) -> None:
            raw[p + 2 : p + 4] = (2048).to_bytes(2, "little")
            raw[p + 4 : p + 12] = (0x80000).to_bytes(8, "little")

        _rewrite_setup_queue(vec, set_q2048)
        rc.validate_vector_schema_and_execute(vec, None, structural_only=False)
        rc.validate_vector_schema_and_execute(vec, None, structural_only=True)

    def test_oracle_path_resolution_order(self) -> None:
        saved = os.environ.pop(rc.ORACLE_ENV_VAR, None)
        try:
            self.assertEqual(rc.resolve_oracle_path(None), rc.DEFAULT_ORACLE)
            self.assertEqual(
                rc.DEFAULT_ORACLE, REPO_ROOT / ".lake" / "build" / "bin" / "lean_virtio_oracle"
            )
            os.environ[rc.ORACLE_ENV_VAR] = "/env/oracle"
            self.assertEqual(rc.resolve_oracle_path(None), Path("/env/oracle"))
            self.assertEqual(rc.resolve_oracle_path(Path("/cli/oracle")), Path("/cli/oracle"))
        finally:
            os.environ.pop(rc.ORACLE_ENV_VAR, None)
            if saved is not None:
                os.environ[rc.ORACLE_ENV_VAR] = saved


_C_HARNESS = r"""
/* Test harness: structural mutants of the built-in synthetic reference. */
#include "conformance_runner.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { M_NONE, M_SWAP_ORDER, M_DROP_IRQ, M_RO_WRITE, M_LEN_OVER_CAP, M_WRONG_ID };

typedef struct wrap { void *inner; int mode; } wrap;

static const vq_conf_sut_ops *ref(void) { return vq_conf_reference_sut_ops(); }

static int w_create(void *ctx, uint32_t ram, void **out) {
    wrap *w = (wrap *)calloc(1u, sizeof(*w));
    if (w == NULL) return -1;
    w->mode = *(const int *)ctx;
    if (ref()->create(NULL, ram, &w->inner) != 0) { free(w); return -1; }
    *out = w;
    return 0;
}
static int w_init(void *h, const vq_conf_queue_cfg *c) { return ref()->init_queue(((wrap *)h)->inner, c); }
static int w_reset(void *h) { return ref()->reset_device(((wrap *)h)->inner); }
static int w_write(void *h, uint64_t g, const uint8_t *s, size_t n) {
    return ref()->write_guest_ram(((wrap *)h)->inner, g, s, n);
}
static int w_read(void *h, uint64_t g, uint8_t *d, size_t n) {
    return ref()->read_guest_ram(((wrap *)h)->inner, g, d, n);
}
static int w_kick(void *h, uint32_t off, vq_conf_kick_result *r) {
    wrap *w = (wrap *)h;
    uint32_t i;
    int rc = ref()->kick_and_quiesce(w->inner, off, r);
    if (rc != 0) return rc;
    switch (w->mode) {
        case M_SWAP_ORDER:
            if (r->num_completions >= 2u) {
                vq_conf_used_elem t = r->completions[0];
                r->completions[0] = r->completions[1];
                r->completions[1] = t;
            }
            break;
        case M_DROP_IRQ:
            r->irq_fired = 0u;
            break;
        case M_RO_WRITE: {
            uint8_t b = 0u;
            if (ref()->read_guest_ram(w->inner, 0x8F00u, &b, 1u) != 0) return -1;
            b = (uint8_t)(b ^ 0xFFu);
            if (ref()->write_guest_ram(w->inner, 0x8F00u, &b, 1u) != 0) return -1;
            break;
        }
        case M_LEN_OVER_CAP:
            for (i = 0u; i < r->num_completions; ++i) r->completions[i].len += 1u;
            break;
        case M_WRONG_ID:
            for (i = 0u; i < r->num_completions; ++i) r->completions[i].id += 1u;
            break;
        default:
            break;
    }
    return 0;
}
static void w_destroy(void *h) {
    wrap *w = (wrap *)h;
    if (w != NULL) { ref()->destroy(w->inner); free(w); }
}

static const vq_conf_sut_ops WRAP_OPS = {
    "structural-mutant", w_create, w_init, w_reset, w_write, w_read, w_kick, w_destroy
};

typedef struct tcase { const char *name; int mode; uint32_t flags; int expect_ok; } tcase;

int main(int argc, char **argv) {
    static const tcase cases[] = {
        {"wrapped reference, full", M_NONE, VQ_CONF_CHECK_FULL, 1},
        {"wrapped reference, structural", M_NONE, VQ_CONF_CHECK_STRUCTURAL_ONLY, 1},
        /* Reported order disagrees with the used ring the device wrote. */
        {"reported order != used ring, full", M_SWAP_ORDER, VQ_CONF_CHECK_FULL, 0},
        {"reported order != used ring, structural", M_SWAP_ORDER, VQ_CONF_CHECK_STRUCTURAL_ONLY, 0},
        {"dropped irq, full", M_DROP_IRQ, VQ_CONF_CHECK_FULL, 0},
        {"dropped irq, structural", M_DROP_IRQ, VQ_CONF_CHECK_STRUCTURAL_ONLY, 0},
        {"read-only write, full", M_RO_WRITE, VQ_CONF_CHECK_FULL, 0},
        {"read-only write, structural", M_RO_WRITE, VQ_CONF_CHECK_STRUCTURAL_ONLY, 0},
        {"used.len over capacity, full", M_LEN_OVER_CAP, VQ_CONF_CHECK_FULL, 0},
        {"used.len over capacity, structural", M_LEN_OVER_CAP, VQ_CONF_CHECK_STRUCTURAL_ONLY, 0},
        {"wrong used id, full", M_WRONG_ID, VQ_CONF_CHECK_FULL, 0},
        {"wrong used id, structural", M_WRONG_ID, VQ_CONF_CHECK_STRUCTURAL_ONLY, 0},
    };
    size_t i;
    int bad = 0;
    if (argc != 2) return 2;
    for (i = 0u; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        vq_conf_run_opts opts = VQ_CONF_RUN_OPTS_INIT;
        vq_conf_summary sum;
        int ok;
        opts.check_flags = cases[i].flags;
        memset(&sum, 0, sizeof(sum));
        ok = (vq_conf_run_directory(&WRAP_OPS, (void *)&cases[i].mode, argv[1], &opts, &sum) == 0);
        if (ok && (sum.vectors_checked != 68u || sum.check_flags != cases[i].flags)) ok = 0;
        printf("%s %s\n", (ok == cases[i].expect_ok) ? "CASE-OK" : "CASE-BAD", cases[i].name);
        if (ok != cases[i].expect_ok) bad = 1;
    }
    {
        vq_conf_summary s1, s2;
        vq_conf_run_opts so = VQ_CONF_RUN_OPTS_INIT;
        so.check_flags = VQ_CONF_CHECK_STRUCTURAL_ONLY;
        if (vq_conf_run_directory(vq_conf_reference_payload_mutant_sut_ops(), NULL, argv[1], NULL, &s1) == 0) {
            printf("CASE-BAD payload mutant accepted by default (NULL opts = full) run\n");
            bad = 1;
        }
        if (vq_conf_run_directory(vq_conf_reference_payload_mutant_sut_ops(), NULL, argv[1], &so, &s2) != 0) {
            printf("CASE-BAD payload mutant rejected by structural-only entry point\n");
            bad = 1;
        }
    }
    return bad;
}
"""


_C_PROBE = r"""
/*
 * Probe: one `vq_conf_run_directory` run against a mutated synthetic
 * reference, printing the summary counters.
 *   probe VECTORS MODE FLAGS SUPPORTED_HEX
 * MODE: none | random_payload | no_indirect | drop_irq | ro_write | len_over_cap |
 *       half_len | wrong_id | zero_completions | ro_write_drop_irq | lying |
 *       ooo | ooo_always | payload_mutant | abi (ABI layout checks) |
 *       hostile1..hostile4 (hostile descriptors straight into the reference)
 */
#include "conformance_runner.h"

#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { P_NONE, P_RANDOM_PAYLOAD, P_NO_INDIRECT, P_DROP_IRQ, P_RO_WRITE, P_LEN_OVER_CAP,
       P_HALF_LEN, P_WRONG_ID, P_ZERO_COMPLETIONS, P_RO_WRITE_DROP_IRQ, P_LYING, P_OOO,
       P_OOO_ALWAYS, P_PACKED_CLEAR_WRITE, P_PACKED_ZERO_RESERVED_LEN,
       P_PACKED_ZERO_WRITE_NONZERO, P_PACKED_EXTRA_USED, P_SPLIT_AVAIL_EVENT_NO_FEAT };

typedef struct probe {
    void             *inner;
    int               mode;
    vq_conf_queue_cfg cfg;
    uint32_t          ram;
    uint8_t          *before;
    uint8_t          *after;
    uint32_t          rng;
    uint16_t          used_idx;   /* device's used position after the last kick */
    uint8_t           used_wrap;
} probe;

static const vq_conf_sut_ops *ref(void) { return vq_conf_reference_sut_ops(); }

static int p_create(void *ctx, uint32_t ram, void **out) {
    probe *p = (probe *)calloc(1u, sizeof(*p));
    if (p == NULL) return -1;
    p->mode = *(const int *)ctx;
    p->ram = ram;
    p->rng = 0x9E3779B9u;
    p->before = (uint8_t *)malloc(ram);
    p->after = (uint8_t *)malloc(ram);
    if (p->before == NULL || p->after == NULL || ref()->create(NULL, ram, &p->inner) != 0) {
        free(p->before);
        free(p->after);
        free(p);
        return -1;
    }
    *out = p;
    return 0;
}
static int p_init(void *h, const vq_conf_queue_cfg *c) {
    probe *p = (probe *)h;
    /* An implementation without the optional indirect-descriptor feature. */
    if (p->mode == P_NO_INDIRECT && (c->features & VQ_CONF_F_INDIRECT_DESC) != 0u) return -38;
    p->cfg = *c;
    p->used_idx = 0u;
    p->used_wrap = 1u;
    return ref()->init_queue(p->inner, c);
}
static int p_reset(void *h) { return ref()->reset_device(((probe *)h)->inner); }
static int p_write(void *h, uint64_t g, const uint8_t *s, size_t n) {
    return ref()->write_guest_ram(((probe *)h)->inner, g, s, n);
}
static int p_read(void *h, uint64_t g, uint8_t *d, size_t n) {
    return ref()->read_guest_ram(((probe *)h)->inner, g, d, n);
}
static int in_device_ring(const vq_conf_queue_cfg *q, uint64_t g) {
    if (q->is_packed) {
        return (g >= q->desc_gpa && g < q->desc_gpa + (uint64_t)q->queue_size * 16u) ||
               (g >= q->device_gpa && g < q->device_gpa + 4u);
    }
    return g >= q->device_gpa &&
           g < q->device_gpa + (((q->features & VQ_CONF_F_EVENT_IDX) != 0u) ? 6u : 4u) +
               (uint64_t)q->queue_size * 8u;
}
static uint8_t next_rand(probe *p) {
    p->rng ^= p->rng << 13;
    p->rng ^= p->rng >> 17;
    p->rng ^= p->rng << 5;
    return (uint8_t)(p->rng & 0xFFu);
}
static void put16(uint8_t *b, uint32_t v) { b[0] = (uint8_t)v; b[1] = (uint8_t)(v >> 8); }
static void put32(uint8_t *b, uint32_t v) {
    put16(b, v & 0xFFFFu);
    put16(b + 2, v >> 16);
}
/*
 * Rewrites the report AND the guest-visible used ring consistently, as a real
 * device would publish them: `reverse` reverses the completion order (legal
 * out-of-order completion), `halve` halves every used.len (legal shorter
 * response). Split used->ring[] entries are rewritten in place; Packed used
 * descriptors are re-laid from the device's used position, each buffer
 * skipping its own descriptor count taken from the pre-kick driver
 * descriptors in `before`.
 */
static int relay_completions(probe *p, vq_conf_kick_result *r, int reverse, int halve) {
    const vq_conf_queue_cfg *q = &p->cfg;
    uint32_t n = r->num_completions, i;
    uint32_t slots[256];
    uint32_t idx, wrap;
    if (n == 0u) return 0;
    memset(slots, 0, sizeof(slots));
    if (q->is_packed) {
        idx = p->used_idx;
        for (i = 0u; i < n; ++i) {       /* forward order */
            uint32_t cnt = 0u;
            uint32_t fl;
            do {
                const uint8_t *d = p->before + q->desc_gpa + (uint64_t)idx * 16u;
                fl = (uint32_t)d[14] | ((uint32_t)d[15] << 8);
                cnt++;
                idx = (idx + 1u) % q->queue_size;
            } while ((fl & 1u) != 0u && (fl & 4u) == 0u);
            slots[i] = cnt;
        }
    }
    for (i = 0u; reverse && i < n / 2u; ++i) {
        vq_conf_used_elem t = r->completions[i];
        uint32_t ts = slots[i];
        r->completions[i] = r->completions[n - 1u - i];
        r->completions[n - 1u - i] = t;
        slots[i] = slots[n - 1u - i];
        slots[n - 1u - i] = ts;
    }
    for (i = 0u; halve && i < n; ++i) r->completions[i].len /= 2u;
    idx = p->used_idx;
    wrap = p->used_wrap;
    for (i = 0u; i < n; ++i) {
        uint8_t e[16];
        memset(e, 0, sizeof(e));
        if (!q->is_packed) {
            put32(e, r->completions[i].id);
            put32(e + 4, r->completions[i].len);
            if (ref()->write_guest_ram(p->inner, q->device_gpa + 4u +
                                       (uint64_t)((idx + i) % q->queue_size) * 8u, e, 8u) != 0) {
                return -1;
            }
        } else {
            uint32_t fl = wrap ? 0x8080u : 0u;
            if (r->completions[i].len > 0u) fl |= 2u;
            put32(e + 8, r->completions[i].len);
            put16(e + 12, r->completions[i].id);
            put16(e + 14, fl);
            if (ref()->write_guest_ram(p->inner, q->desc_gpa + (uint64_t)idx * 16u, e, 16u) != 0) {
                return -1;
            }
            idx += slots[i];
            if (idx >= q->queue_size) {
                idx -= q->queue_size;
                wrap ^= 1u;
            }
        }
    }
    return 0;
}
static int p_kick(void *h, uint32_t off, vq_conf_kick_result *r) {
    probe *p = (probe *)h;
    const vq_conf_queue_cfg *q = &p->cfg;
    uint32_t i;
    int rc;
    if (p->mode == P_RANDOM_PAYLOAD || p->mode == P_LYING || p->mode == P_OOO ||
        p->mode == P_OOO_ALWAYS || p->mode == P_HALF_LEN ||
        p->mode == P_PACKED_ZERO_RESERVED_LEN || p->mode == P_PACKED_ZERO_WRITE_NONZERO) {
        if (ref()->read_guest_ram(p->inner, 0u, p->before, p->ram) != 0) return -1;
    }
    rc = ref()->kick_and_quiesce(p->inner, off, r);
    if (rc != 0) return rc;
    switch (p->mode) {
        case P_RANDOM_PAYLOAD:
            /* Device-defined (random) response bytes in exactly the buffers the
             * canonical consumer wrote; structure and used.len stay canonical. */
            if (ref()->read_guest_ram(p->inner, 0u, p->after, p->ram) != 0) return -1;
            for (i = 0u; i < p->ram; ++i) {
                if (p->after[i] != p->before[i] && !in_device_ring(q, (uint64_t)i)) {
                    uint8_t b = next_rand(p);
                    if (b == p->after[i]) b = (uint8_t)(b ^ 0x5Au);
                    if (ref()->write_guest_ram(p->inner, (uint64_t)i, &b, 1u) != 0) return -1;
                }
            }
            break;
        case P_LYING: {
            /* Reports the right completions but reverts every used-ring (Split)
             * or descriptor-ring (Packed) write-back: the driver sees nothing. */
            uint64_t base = q->is_packed ? q->desc_gpa : q->device_gpa;
            size_t len = q->is_packed ? (size_t)q->queue_size * 16u
                                      : 6u + (size_t)q->queue_size * 8u;
            if (ref()->write_guest_ram(p->inner, base, p->before + base, len) != 0) return -1;
            break;
        }
        case P_OOO:
        case P_OOO_ALWAYS:
            if (p->mode == P_OOO_ALWAYS || (q->features & VQ_CONF_F_IN_ORDER) == 0u) {
                if (relay_completions(p, r, 1, 0) != 0) return -1;
            }
            break;
        case P_DROP_IRQ:
            r->irq_fired = 0u;
            break;
        case P_ZERO_COMPLETIONS:
            /* A device that rejects every chain: no completion, so no interrupt. */
            r->num_completions = 0u;
            r->irq_fired = 0u;
            break;
        case P_RO_WRITE:
        case P_RO_WRITE_DROP_IRQ: {
            uint8_t b = 0u;
            if (ref()->read_guest_ram(p->inner, 0x8F00u, &b, 1u) != 0) return -1;
            b = (uint8_t)(b ^ 0xFFu);
            if (ref()->write_guest_ram(p->inner, 0x8F00u, &b, 1u) != 0) return -1;
            if (p->mode == P_RO_WRITE_DROP_IRQ) r->irq_fired = 0u;
            break;
        }
        case P_LEN_OVER_CAP:
            for (i = 0u; i < r->num_completions; ++i) r->completions[i].len += 1u;
            break;
        case P_HALF_LEN:
            /* A device that writes (and reports) only half of each buffer. */
            if (relay_completions(p, r, 0, 1) != 0) return -1;
            break;
        case P_WRONG_ID:
            for (i = 0u; i < r->num_completions; ++i) r->completions[i].id += 1u;
            break;
        case P_PACKED_CLEAR_WRITE:
            /* C-04 false-pass regression: clears VIRTQ_DESC_F_WRITE despite len > 0. */
            if (q->is_packed && r->num_completions > 0u) {
                uint8_t d[16];
                uint64_t slot_gpa = q->desc_gpa + (uint64_t)p->used_idx * 16u;
                if (ref()->read_guest_ram(p->inner, slot_gpa, d, 16u) != 0) return -1;
                d[14] = (uint8_t)(d[14] & ~0x02u);
                if (ref()->write_guest_ram(p->inner, slot_gpa, d, 16u) != 0) return -1;
            }
            break;
        case P_PACKED_ZERO_RESERVED_LEN:
        case P_PACKED_ZERO_WRITE_NONZERO:
            /* C-04 false-fail & converse regression: report len=0 while leaving
             * non-zero reserved d->len=0xDEADBEEF; clear or set VIRTQ_DESC_F_WRITE. */
            if (q->is_packed && r->num_completions > 0u) {
                uint32_t idx = p->used_idx;
                uint32_t wrap = p->used_wrap;
                for (i = 0u; i < r->num_completions; ++i) {
                    uint32_t cnt = 0u, fl, cur = idx;
                    uint8_t e[16];
                    do {
                        const uint8_t *bd = p->before + q->desc_gpa + (uint64_t)cur * 16u;
                        fl = (uint32_t)bd[14] | ((uint32_t)bd[15] << 8);
                        cnt++;
                        cur = (cur + 1u) % q->queue_size;
                    } while ((fl & 1u) != 0u && (fl & 4u) == 0u);
                    r->completions[i].len = 0u;
                    memset(e, 0, sizeof(e));
                    put32(e + 8, 0xDEADBEEFu);
                    put16(e + 12, r->completions[i].id);
                    fl = wrap ? 0x8080u : 0u;
                    if (p->mode == P_PACKED_ZERO_WRITE_NONZERO) fl |= 2u;
                    put16(e + 14, fl);
                    if (ref()->write_guest_ram(p->inner, q->desc_gpa + (uint64_t)idx * 16u,
                                               e, 16u) != 0) {
                        return -1;
                    }
                    idx += cnt;
                    if (idx >= q->queue_size) {
                        idx -= q->queue_size;
                        wrap ^= 1u;
                    }
                }
            }
            break;
        case P_PACKED_EXTRA_USED:
            /* C-18 regression: write a spurious extra used descriptor past final_used_idx. */
            if (q->is_packed && r->num_completions < q->queue_size) {
                uint8_t e[16];
                uint32_t fl = r->packed_wrap_counter ? 0x8080u : 0u;
                memset(e, 0, sizeof(e));
                put16(e + 14, fl);
                if (ref()->write_guest_ram(p->inner,
                                           q->desc_gpa + (uint64_t)r->final_used_idx * 16u,
                                           e, 16u) != 0) {
                    return -1;
                }
            }
            break;
        case P_SPLIT_AVAIL_EVENT_NO_FEAT:
            /* S15 regression: write avail_event footer when EVENT_IDX is not negotiated. */
            if (!q->is_packed && (q->features & VQ_CONF_F_EVENT_IDX) == 0u) {
                uint8_t ev[2] = {0x34u, 0x12u};
                if (ref()->write_guest_ram(p->inner,
                                           q->device_gpa + 4u + (uint64_t)q->queue_size * 8u,
                                           ev, 2u) != 0) {
                    return -1;
                }
            }
            break;
        default:
            break;
    }
    p->used_idx = r->final_used_idx;
    p->used_wrap = r->packed_wrap_counter;
    return 0;
}
static void p_destroy(void *h) {
    probe *p = (probe *)h;
    if (p != NULL) {
        ref()->destroy(p->inner);
        free(p->before);
        free(p->after);
        free(p);
    }
}

static const vq_conf_sut_ops PROBE_OPS = {
    "probe", p_create, p_init, p_reset, p_write, p_read, p_kick, p_destroy
};

#define ABI_FAIL(msg) do { printf("ABI-BAD %s\n", msg); return 1; } while (0)

static int abi_check(const char *dir) {
    struct { vq_conf_summary s; unsigned char guard[32]; } g;
    vq_conf_run_opts *o;
    vq_conf_summary *hs;
    vq_conf_run_opts bad = VQ_CONF_RUN_OPTS_INIT;
    char suite[4096];
    size_t i;
    int rc;

    /* The single v0.1.0 layout (ABI version 1). */
    if (VQ_CONF_ABI_VERSION != 1 || vq_conf_abi_version() != VQ_CONF_ABI_VERSION) {
        ABI_FAIL("abi version");
    }
    if (sizeof(vq_conf_run_opts) != 16u || offsetof(vq_conf_run_opts, struct_size) != 0u ||
        offsetof(vq_conf_run_opts, check_flags) != 4u ||
        offsetof(vq_conf_run_opts, supported_features) != 8u) {
        ABI_FAIL("vq_conf_run_opts layout");
    }
    if (sizeof(vq_conf_summary) != 48u || offsetof(vq_conf_summary, vectors_skipped) != 8u ||
        offsetof(vq_conf_summary, check_flags) != 32u ||
        offsetof(vq_conf_summary, elapsed_seconds) != 40u) {
        ABI_FAIL("vq_conf_summary layout");
    }
    if (sizeof(vq_conf_queue_cfg) != 48u || sizeof(vq_conf_kick_result) != 2060u) {
        ABI_FAIL("callback struct layout");
    }

    /* NULL opts = full mode; a guard canary right after the caller's struct. */
    memset(&g, 0xA5, sizeof(g));
    rc = vq_conf_run_directory(ref(), NULL, dir, NULL, &g.s);
    for (i = 0u; i < sizeof(g.guard); ++i) {
        if (g.guard[i] != 0xA5u) ABI_FAIL("vq_conf_run_directory wrote past vq_conf_summary");
    }
    if (rc != 0 || g.s.vectors_checked != 68u || g.s.check_flags != 0u || g.s.reserved != 0u) {
        ABI_FAIL("default run");
    }

    /* Exact-size heap structs: an ASan build traps any read or write past them. */
    o = (vq_conf_run_opts *)malloc(sizeof(vq_conf_run_opts));
    hs = (vq_conf_summary *)malloc(sizeof(vq_conf_summary));
    if (o == NULL || hs == NULL) ABI_FAIL("oom");
    memset(o, 0, sizeof(*o));
    o->struct_size = (uint32_t)sizeof(*o);
    o->check_flags = VQ_CONF_CHECK_STRUCTURAL_ONLY | VQ_CONF_RUN_CONTINUE_ON_ERROR;
    memset(hs, 0, sizeof(*hs));
    rc = vq_conf_run_directory(ref(), NULL, dir, o, hs);
    if (rc != 0 || hs->vectors_checked != 68u || hs->check_flags != o->check_flags) {
        ABI_FAIL("structural run");
    }
    /* Suite entry point accumulates into the caller's summary. */
    snprintf(suite, sizeof(suite), "%s/consumer_conformance.json", dir);
    memset(hs, 0, sizeof(*hs));
    if (vq_conf_run_suite_file(ref(), NULL, suite, NULL, hs) != 0 || hs->vectors_checked != 10u) {
        ABI_FAIL("suite run");
    }
    if (vq_conf_run_suite_file(ref(), NULL, suite, o, hs) != 0 || hs->vectors_checked != 20u ||
        hs->suites_checked != 2u) {
        ABI_FAIL("suite accumulation");
    }
    free(o);
    free(hs);

    /* A wrong `struct_size` (stale binding / uninitialized struct) and unknown
     * flag bits are rejected loudly. */
    bad.struct_size = (uint32_t)sizeof(uint32_t);
    if (vq_conf_run_directory(ref(), NULL, dir, &bad, NULL) == 0) ABI_FAIL("struct_size");
    if (vq_conf_run_suite_file(ref(), NULL, suite, &bad, NULL) == 0) ABI_FAIL("struct_size");
    bad.struct_size = (uint32_t)sizeof(bad);
    bad.check_flags = 0x80u;
    if (vq_conf_run_directory(ref(), NULL, dir, &bad, NULL) == 0) ABI_FAIL("unknown flags");
    printf("ABI-OK\n");
    return 0;
}

/* Hostile descriptor tables straight into the exported reference callbacks. */
static void wdesc(void *h, uint64_t tbl, unsigned i, uint64_t a, uint32_t l, uint16_t f,
                  uint16_t n) {
    uint8_t e[16];
    unsigned k;
    for (k = 0u; k < 8u; ++k) e[k] = (uint8_t)(a >> (8u * k));
    put32(e + 8, l);
    put16(e + 12, f);
    put16(e + 14, n);
    (void)ref()->write_guest_ram(h, tbl + (uint64_t)i * 16u, e, 16u);
}

static int null_ops_check(const char *dir) {
    char suite[4096];
    vq_conf_sut_ops ops;
    vq_conf_summary sum;
    int k;

    snprintf(suite, sizeof(suite), "%s/consumer_conformance.json", dir);
    if (vq_conf_run_directory(NULL, NULL, dir, NULL, &sum) == 0) ABI_FAIL("null ops dir");
    if (vq_conf_run_suite_file(NULL, NULL, suite, NULL, &sum) == 0) ABI_FAIL("null ops suite");
    for (k = 0; k < 7; ++k) {
        ops = *ref();
        ops.name = (k % 2 == 0) ? NULL : "partial-ops";
        if (k == 0) ops.create = NULL;
        else if (k == 1) ops.init_queue = NULL;
        else if (k == 2) ops.reset_device = NULL;
        else if (k == 3) ops.write_guest_ram = NULL;
        else if (k == 4) ops.read_guest_ram = NULL;
        else if (k == 5) ops.kick_and_quiesce = NULL;
        else ops.destroy = NULL;
        if (vq_conf_run_directory(&ops, NULL, dir, NULL, &sum) == 0) ABI_FAIL("partial ops dir");
        if (vq_conf_run_suite_file(&ops, NULL, suite, NULL, &sum) == 0) ABI_FAIL("partial ops suite");
    }
    /* NULL `name` with all 7 valid callbacks must succeed safely. */
    ops = *ref();
    ops.name = NULL;
    memset(&sum, 0, sizeof(sum));
    if (vq_conf_run_suite_file(&ops, NULL, suite, NULL, &sum) != 0 || sum.vectors_checked != 10u) {
        ABI_FAIL("unnamed valid ops");
    }
    printf("NULL-OPS-OK\n");
    return 0;
}

static void wpdesc(void *h, uint64_t tbl, unsigned i, uint64_t a, uint32_t l, uint16_t id,
                   uint16_t fl) {
    uint8_t e[16];
    unsigned k;
    for (k = 0u; k < 8u; ++k) e[k] = (uint8_t)(a >> (8u * k));
    put32(e + 8, l);
    put16(e + 12, id);
    put16(e + 14, fl);
    (void)ref()->write_guest_ram(h, tbl + (uint64_t)i * 16u, e, 16u);
}

static int hostile(int which) {
    const uint32_t ram = 0x100000u;
    vq_conf_queue_cfg q;
    vq_conf_kick_result kr;
    uint8_t av[6] = {0, 0, 1, 0, 0, 0};
    uint8_t *zero = (uint8_t *)calloc(ram, 1u);
    void *h = NULL;
    unsigned i;
    if (zero == NULL || ref()->create(NULL, ram, &h) != 0) return 1;
    (void)ref()->write_guest_ram(h, 0u, zero, ram);
    free(zero);
    memset(&q, 0, sizeof(q));
    q.queue_size = (which == 1) ? 512u : ((which == 8) ? 32u : 8u);
    q.is_packed = (which == 5 || which == 7) ? 1u : 0u;
    q.features = VQ_CONF_F_VERSION_1 |
                 ((which == 2 || which == 4 || which == 5) ? VQ_CONF_F_INDIRECT_DESC : 0u) |
                 (q.is_packed ? VQ_CONF_F_RING_PACKED : 0u);
    q.desc_gpa = 0x1000u;
    q.driver_gpa = 0x40000u;
    q.device_gpa = 0x50000u;
    q.ram_size = ram;
    q.device_kind = VQ_CONF_DEV_QUEUE_ONLY;
    if (ref()->init_queue(h, &q) != 0) return 1;
    if (which == 1) {        /* 300-descriptor direct chain (> 256 segments) */
        for (i = 0u; i < 300u; ++i) {
            wdesc(h, 0x1000u, i, 0x60000u + i, 1u, (uint16_t)((i + 1u < 300u) ? 1u : 0u),
                  (uint16_t)(i + 1u));
        }
    } else if (which == 2) { /* 1 direct + 256 indirect entries */
        wdesc(h, 0x1000u, 0u, 0x60000u, 1u, 1u, 1u);
        wdesc(h, 0x1000u, 1u, 0x70000u, 256u * 16u, 4u, 0u);
        for (i = 0u; i < 256u; ++i) {
            wdesc(h, 0x70000u, i, 0x60100u + i, 1u, (uint16_t)((i + 1u < 256u) ? 1u : 0u),
                  (uint16_t)(i + 1u));
        }
    } else if (which == 3) { /* buffer GPA near UINT64_MAX: gpa + len wraps */
        wdesc(h, 0x1000u, 0u, UINT64_MAX - 0xFFu, 0x200u, 0u, 0u);
    } else if (which == 4) { /* indirect table GPA near UINT64_MAX */
        wdesc(h, 0x1000u, 0u, UINT64_MAX - 0xFu, 32u, 4u, 0u);
    } else if (which == 5) { /* W7: Packed direct descriptor chained to INDIRECT (§2.8.19) */
        wpdesc(h, 0x1000u, 0u, 0x60000u, 16u, 0u, 0x0081u); /* AVAIL=1, NEXT=1 */
        wpdesc(h, 0x1000u, 1u, 0x70000u, 16u, 7u, 0x0084u); /* AVAIL=1, INDIRECT=1 */
    } else if (which == 6) { /* W7: Split partial needs_reset preserves final_used_idx */
        uint8_t av2[8] = {0, 0, 2, 0, 0, 0, 99, 0}; /* head[0]=0 valid, head[1]=99 invalid */
        wdesc(h, 0x1000u, 0u, 0x60000u, 16u, 2u, 0u);
        (void)ref()->write_guest_ram(h, 0x40000u, av2, sizeof(av2));
        memset(&kr, 0, sizeof(kr));
        if (ref()->kick_and_quiesce(h, 0u, &kr) != 0) return 1;
        printf("hostile6_k1 needs_reset=%u completions=%u final_used_idx=%u wrap=%u\n",
               (unsigned)kr.needs_reset, (unsigned)kr.num_completions,
               (unsigned)kr.final_used_idx, (unsigned)kr.packed_wrap_counter);
        memset(&kr, 0, sizeof(kr));
        if (ref()->kick_and_quiesce(h, 0u, &kr) != 0) return 1;
        printf("hostile6_k2 needs_reset=%u completions=%u final_used_idx=%u wrap=%u\n",
               (unsigned)kr.needs_reset, (unsigned)kr.num_completions,
               (unsigned)kr.final_used_idx, (unsigned)kr.packed_wrap_counter);
        ref()->destroy(h);
        return 0;
    } else if (which == 7) { /* W7: Packed partial needs_reset preserves idx & wrap */
        wpdesc(h, 0x1000u, 0u, 0x60000u, 16u, 5u, 0x0082u); /* valid writable */
        wpdesc(h, 0x1000u, 1u, UINT64_MAX - 8u, 64u, 6u, 0x0080u); /* OOB */
        memset(&kr, 0, sizeof(kr));
        if (ref()->kick_and_quiesce(h, 0u, &kr) != 0) return 1;
        printf("hostile7_k1 needs_reset=%u completions=%u final_used_idx=%u wrap=%u\n",
               (unsigned)kr.needs_reset, (unsigned)kr.num_completions,
               (unsigned)kr.final_used_idx, (unsigned)kr.packed_wrap_counter);
        memset(&kr, 0, sizeof(kr));
        if (ref()->kick_and_quiesce(h, 0u, &kr) != 0) return 1;
        printf("hostile7_k2 needs_reset=%u completions=%u final_used_idx=%u wrap=%u\n",
               (unsigned)kr.needs_reset, (unsigned)kr.num_completions,
               (unsigned)kr.final_used_idx, (unsigned)kr.packed_wrap_counter);
        ref()->destroy(h);
        return 0;
    } else {                 /* W7: Aliased chain > REF_CHAIN_PAYLOAD_LIMIT (16 MiB) */
        for (i = 0u; i < 20u; ++i) {
            wdesc(h, 0x1000u, i, 0u, ram, (uint16_t)((i + 1u < 20u) ? 1u : 0u),
                  (uint16_t)(i + 1u));
        }
    }
    if (!q.is_packed) {
        (void)ref()->write_guest_ram(h, 0x40000u, av, sizeof(av));
    }
    memset(&kr, 0, sizeof(kr));
    if (ref()->kick_and_quiesce(h, 0u, &kr) != 0) return 1;
    printf("hostile%d needs_reset=%u completions=%u final_used_idx=%u wrap=%u\n",
           which, (unsigned)kr.needs_reset, (unsigned)kr.num_completions,
           (unsigned)kr.final_used_idx, (unsigned)kr.packed_wrap_counter);
    /* Ring footprints outside RAM are refused by init_queue. */
    q.device_gpa = ram - 4u;
    if (q.is_packed) q.desc_gpa = ram - 16u;
    if (ref()->init_queue(h, &q) == 0) printf("hostile%d BAD: footprint accepted\n", which);
    ref()->destroy(h);
    return 0;
}

int main(int argc, char **argv) {
    static const char *names[] = {"none", "random_payload", "no_indirect", "drop_irq",
                                  "ro_write", "len_over_cap", "half_len", "wrong_id",
                                  "zero_completions", "ro_write_drop_irq", "lying", "ooo",
                                  "ooo_always", "packed_clear_write", "packed_zero_reserved_len",
                                  "packed_zero_write_nonzero", "packed_extra_used",
                                  "split_avail_event_no_feat"};
    const vq_conf_sut_ops *ops = &PROBE_OPS;
    vq_conf_run_opts opts = VQ_CONF_RUN_OPTS_INIT;
    vq_conf_summary sum;
    int mode = -1;
    int rc;
    size_t i;
    if (argc != 5) return 2;
    if (strcmp(argv[2], "abi") == 0) return abi_check(argv[1]);
    if (strcmp(argv[2], "null_ops") == 0) return null_ops_check(argv[1]);
    if (strncmp(argv[2], "hostile", 7u) == 0) return hostile(atoi(argv[2] + 7));
    for (i = 0u; i < sizeof(names) / sizeof(names[0]); ++i) {
        if (strcmp(argv[2], names[i]) == 0) mode = (int)i;
    }
    if (strcmp(argv[2], "payload_mutant") == 0) {
        ops = vq_conf_reference_payload_mutant_sut_ops();
        mode = P_NONE;
    }
    if (mode < 0) return 2;
    memset(&sum, 0, sizeof(sum));
    opts.check_flags = (uint32_t)strtoul(argv[3], NULL, 0);
    opts.supported_features = (uint64_t)strtoull(argv[4], NULL, 16);
    rc = vq_conf_run_directory(ops, &mode, argv[1], &opts, &sum);
    printf("rc=%d suites=%u checked=%u failed=%u skipped=%u steps=%u twins=%u flags=%u "
           "may=%u neg=%u\n", rc,
           (unsigned)sum.suites_checked, (unsigned)sum.vectors_checked,
           (unsigned)sum.vectors_failed, (unsigned)sum.vectors_skipped,
           (unsigned)sum.steps_checked, (unsigned)sum.twin_groups_checked,
           (unsigned)sum.check_flags, (unsigned)sum.may_dual_irq_checks,
           (unsigned)sum.negative_selftests_passed);
    return 0;
}
"""

class CRunnerTest(unittest.TestCase):
    tmp: tempfile.TemporaryDirectory
    runner: Path

    @classmethod
    def setUpClass(cls) -> None:
        cc = shutil.which("cc")
        if cc is None:
            raise unittest.SkipTest("no C compiler (`cc`) on PATH")
        cls.cc = cc
        cls.tmp = tempfile.TemporaryDirectory()
        cls.runner = Path(cls.tmp.name) / "conf_runner"
        res = subprocess.run(
            [cc, *C_FLAGS, str(C_SRC), "-o", str(cls.runner)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if res.returncode != 0:
            cls.tmp.cleanup()
            raise AssertionError(f"C runner failed to compile:\n{res.stderr}")
        probe_src = Path(cls.tmp.name) / "probe.c"
        probe_src.write_text(_C_PROBE, encoding="utf-8")
        cls.probe = Path(cls.tmp.name) / "probe"
        res = subprocess.run(
            [cc, *C_FLAGS, *C_STRICT_FLAGS, "-DVQ_CONF_LIBRARY_ONLY", f"-I{C_DIR}",
             str(probe_src), str(C_SRC), "-o", str(cls.probe)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if res.returncode != 0:
            cls.tmp.cleanup()
            raise AssertionError(f"C probe failed to compile:\n{res.stderr}")

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def _c(self, *args: str) -> subprocess.CompletedProcess:
        return _run([str(self.runner), *args])

    def _probe(
        self, mode: str, flags: int = 0, supported: str = "0"
    ) -> tuple[dict[str, int], subprocess.CompletedProcess]:
        return self._probe_dir(str(VECTORS_DIR), mode, flags, supported)

    def _probe_dir(
        self, vectors: str, mode: str, flags: int = 0, supported: str = "0"
    ) -> tuple[dict[str, int], subprocess.CompletedProcess]:
        res = _run([str(self.probe), vectors, mode, str(flags), supported])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        return _parse_probe(res.stdout), res

    # --- C ABI -----------------------------------------------------------------

    def test_abi_layout_and_no_overflow(self) -> None:
        res = _run([str(self.probe), str(VECTORS_DIR), "abi", "0", "0"])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("ABI-OK", res.stdout)
        self.assertIn("vq_conf_run_opts.struct_size=4 (expected 16; initialize with "
                      "VQ_CONF_RUN_OPTS_INIT)", res.stderr)
        self.assertIn("vq_conf_run_opts.check_flags=0x80 has unknown bits", res.stderr)
        header = (C_DIR / "conformance_runner.h").read_text(encoding="utf-8")
        for stale in ("_v2", "_ex(", "frozen since"):
            self.assertNotIn(stale, header)

    # --- Guest-visible used ring (B2) -----------------------------------------

    def test_lying_device_fails_every_vector_in_both_modes(self) -> None:
        # Reports the right completions but reverts every used-ring / packed
        # descriptor write-back: the driver sees nothing, so every vector fails.
        for flags in (int(CONTINUE_ON_ERROR), int(CONTINUE_ON_ERROR | STRUCTURAL_ONLY)):
            with self.subTest(flags=flags):
                got, res = self._probe("lying", flags)
                self.assertEqual((got["rc"], got["checked"], got["failed"]),
                                 (-1, 0, EXPECTED_VECTORS), res.stderr)
                self.assertEqual(res.stderr.count(": used ring: "), EXPECTED_VECTORS, res.stderr)
                self.assertIn("[FAIL] vector vq_split_01_wo_q8 step 0: used ring: completion[0] "
                              "(id=0) was reported but not published: used->idx=0 (was 0)",
                              res.stderr)
                self.assertRegex(res.stderr, r"\[FAIL\] vector vq_packed_01_single_wo_enable_q8 "
                                 r"step 0: used ring: completion\[0\] \(id=\d+\) was reported "
                                 r"but descriptor slot 0 is not marked used \(flags=0x[0-9a-f]{4}, "
                                 r"expected AVAIL=USED=1\)")

    def test_reported_order_must_match_the_used_ring(self) -> None:
        # Swapping only the reported completions (not the ring) is caught by
        # the used-ring read-back even though the ids are a legal multiset.
        tmp = Path(self.tmp.name)
        harness = tmp / "harness_swap.c"
        harness.write_text(_C_HARNESS, encoding="utf-8")
        exe = tmp / "harness_swap"
        res = subprocess.run(
            [self.cc, *C_FLAGS, "-DVQ_CONF_LIBRARY_ONLY", f"-I{C_DIR}",
             str(harness), str(C_SRC), "-o", str(exe)],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.assertEqual(res.returncode, 0, res.stderr)
        res = _run([str(exe), str(VECTORS_DIR)])
        self.assertIn("CASE-OK reported order != used ring, structural", res.stdout)
        self.assertIn("[FAIL] vector vq_packed_12_batch_two_chains_one_kick step 0: used ring: "
                      "used descriptor at slot 0 has Buffer ID ", res.stderr)

    # --- Out-of-order completion without VIRTIO_F_IN_ORDER ---------------------

    def test_shorter_used_len_passes_structural_only(self) -> None:
        # Writing and reporting fewer bytes than the writable capacity is legal
        # for a real device (OASIS §2.7.8.2): structural-only accepts it, full
        # mode rejects it at the canonical used.len check.
        got, res = self._probe("half_len", int(STRUCTURAL_ONLY))
        self.assertEqual((got["rc"], got["checked"], got["failed"]),
                         (0, EXPECTED_VECTORS, 0), res.stderr)
        got, res = self._probe("half_len", int(CONTINUE_ON_ERROR))
        self.assertEqual((got["rc"], got["checked"]), (-1, 0), res.stderr)
        self.assertNotIn(": used ring: ", res.stderr)

    def test_out_of_order_completion_without_in_order_passes(self) -> None:
        # Reversing every multi-completion step (report AND used ring) is legal
        # without IN_ORDER: all 68 pass in both modes.
        for flags in (0, int(STRUCTURAL_ONLY)):
            with self.subTest(flags=flags):
                got, res = self._probe("ooo", flags)
                self.assertEqual((got["rc"], got["checked"], got["failed"]),
                                 (0, EXPECTED_VECTORS, 0), res.stderr)

    def test_out_of_order_completion_with_in_order_fails(self) -> None:
        in_order_multi = sorted(
            v["id"] for v in _all_vectors()
            if int(v["features_u64"], 16) & rc.VQ_F_IN_ORDER and
            max(len(s["expected_completions"])
                for s in v["allowed_outcomes"]["oasis_strict"]["steps"]) > 1)
        self.assertEqual(len(in_order_multi), 2, in_order_multi)
        for flags in (int(CONTINUE_ON_ERROR), int(CONTINUE_ON_ERROR | STRUCTURAL_ONLY)):
            with self.subTest(flags=flags):
                got, res = self._probe("ooo_always", flags)
                self.assertEqual((got["rc"], got["failed"]), (-1, 2), res.stderr)
                for vid in in_order_multi:
                    self.assertIn(f"[FAIL] vector {vid} step 0 [oasis_strict]: completions: "
                                  "completion[0] id mismatch: expected=0 got=1 "
                                  "(VIRTIO_F_IN_ORDER: FIFO order)", res.stderr)

    # --- Hostile inputs (memory safety, clean failures) -----------------------

    def test_reference_survives_hostile_descriptors(self) -> None:
        for which in (1, 2, 3, 4, 5, 8):
            with self.subTest(case=which):
                res = _run([str(self.probe), str(VECTORS_DIR), f"hostile{which}", "0", "0"])
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn(f"hostile{which} needs_reset=1 completions=0", res.stdout)
                self.assertNotIn("BAD", res.stdout)
        # W7: partial needs_reset preserves final_used_idx / packed_wrap_counter on both
        # the failing kick and subsequent kicks while needs_reset is latched.
        res = _run([str(self.probe), str(VECTORS_DIR), "hostile6", "0", "0"])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("hostile6_k1 needs_reset=1 completions=1 final_used_idx=1 wrap=0", res.stdout)
        self.assertIn("hostile6_k2 needs_reset=1 completions=0 final_used_idx=1 wrap=0", res.stdout)
        res = _run([str(self.probe), str(VECTORS_DIR), "hostile7", "0", "0"])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("hostile7_k1 needs_reset=1 completions=1 final_used_idx=1 wrap=1", res.stdout)
        self.assertIn("hostile7_k2 needs_reset=1 completions=0 final_used_idx=1 wrap=1", res.stdout)

    # --- C-04, C-18, C-19, W6, W8, W9, S15 regressions ------------------------

    def test_c04_packed_desc_f_write_semantics(self) -> None:
        packed_suite = str(VECTORS_DIR / "packed_conformance.json")
        n_packed = len(json.loads((VECTORS_DIR / "packed_conformance.json").read_text())["vectors"])
        # False-pass regression: clearing VIRTQ_DESC_F_WRITE despite len > 0 must fail.
        for flags in (int(CONTINUE_ON_ERROR), int(CONTINUE_ON_ERROR | STRUCTURAL_ONLY)):
            with self.subTest(case="clear_write", flags=flags):
                got, res = self._probe_dir(packed_suite, "packed_clear_write", flags)
                self.assertEqual((got["rc"], got["failed"], got["checked"]),
                                 (-1, n_packed, 0), res.stderr)
                self.assertEqual(res.stderr.count("lacks VIRTQ_DESC_F_WRITE"), n_packed,
                                 res.stderr)
        # False-fail regression (OASIS §2.8.4): len=0 with VIRTQ_DESC_F_WRITE clear and
        # non-zero reserved d->len=0xDEADBEEF must pass structural-only mode.
        got, res = self._probe_dir(packed_suite, "packed_zero_reserved_len",
                                   int(STRUCTURAL_ONLY))
        self.assertEqual((got["rc"], got["checked"], got["failed"]),
                         (0, n_packed, 0), res.stderr)
        # Converse: len=0 with VIRTQ_DESC_F_WRITE set and non-zero d->len must fail.
        got, res = self._probe_dir(packed_suite, "packed_zero_write_nonzero",
                                   int(CONTINUE_ON_ERROR | STRUCTURAL_ONLY))
        self.assertEqual((got["rc"], got["failed"], got["checked"]),
                         (-1, n_packed, 0), res.stderr)
        self.assertEqual(res.stderr.count("has VIRTQ_DESC_F_WRITE with len="), n_packed,
                         res.stderr)

    def test_c18_packed_spurious_extra_used_descriptor_rejected(self) -> None:
        packed_suite = str(VECTORS_DIR / "packed_conformance.json")
        n_packed = len(json.loads((VECTORS_DIR / "packed_conformance.json").read_text())["vectors"])
        for flags in (int(CONTINUE_ON_ERROR), int(CONTINUE_ON_ERROR | STRUCTURAL_ONLY)):
            with self.subTest(flags=flags):
                got, res = self._probe_dir(packed_suite, "packed_extra_used", flags)
                self.assertEqual((got["rc"], got["failed"], got["checked"]),
                                 (-1, n_packed, 0), res.stderr)
                self.assertEqual(res.stderr.count("spurious extra used descriptor"), n_packed,
                                 res.stderr)

    def test_c19_json_validation_large_packed_and_null_callbacks(self) -> None:
        # C-19c: NULL ops / NULL callbacks rejected cleanly; unnamed valid ops passes.
        res = _run([str(self.probe), str(VECTORS_DIR), "null_ops", "0", "0"])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("NULL-OPS-OK", res.stdout)
        self.assertIn("has NULL callback pointer(s)", res.stderr)

        base_split = json.loads((VECTORS_DIR / "split_conformance.json").read_text())
        # C-19a: negative write_confinement, missing projections, wrong-type/overflow fields.
        cases = []
        v1 = copy.deepcopy(base_split["vectors"][0])
        v1["allowed_outcomes"]["oasis_strict"]["steps"][0]["write_confinement"] = [[0, -1]]
        cases.append(("neg_wconf", v1, "write_confinement[0]"))

        v2 = copy.deepcopy(base_split["vectors"][0])
        del v2["projections"]
        cases.append(("missing_proj", v2, "projections"))

        v3 = copy.deepcopy(base_split["vectors"][0])
        v3["projections"]["guest"]["final_used_idx"] = 65537
        cases.append(("u16_overflow_fidx", v3, "final_used_idx"))

        v4 = copy.deepcopy(base_split["vectors"][0])
        v4["projections"]["guest"]["needs_reset"] = "false"
        cases.append(("str_needs_reset", v4, "needs_reset"))

        with tempfile.TemporaryDirectory() as tmp:
            for name, vec, needle in cases:
                with self.subTest(case=name):
                    p = Path(tmp) / f"{name}.json"
                    p.write_text(json.dumps({"format_version": 2, "suite": name,
                                             "vector_count": 1, "vectors": [vec]}),
                                 encoding="utf-8")
                    res = self._c("--structural-only", str(p))
                    self.assertEqual(res.returncode, 1, res.stdout)
                    self.assertIn(needle, res.stderr)

        # C-19b: Packed queue_size = 2048 (> 1024) must zero-init the descriptor ring and pass.
        base_packed = json.loads((VECTORS_DIR / "packed_conformance.json").read_text())
        vp = copy.deepcopy(base_packed["vectors"][0])
        vp["queue_size"] = 2048
        vp["ring_layout"]["desc_gpa"] = 0x80000

        def set_q2048(raw: bytearray, p: int) -> None:
            raw[p + 2 : p + 4] = (2048).to_bytes(2, "little")
            raw[p + 4 : p + 12] = (0x80000).to_bytes(8, "little")

        _rewrite_setup_queue(vp, set_q2048)
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "packed_2048.json"
            p.write_text(json.dumps({"format_version": 2, "suite": "packed_2048",
                                     "vector_count": 1, "vectors": [vp]}),
                         encoding="utf-8")
            for extra in ([], ["--structural-only"]):
                res = self._c(*extra, str(p))
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_w6_json_parser_hardening(self) -> None:
        base = json.loads((VECTORS_DIR / "consumer_conformance.json").read_text())
        sample_vec = copy.deepcopy(base["vectors"][0])
        sample_vec["note"] = "__SURR_PLACEHOLDER__"
        with tempfile.TemporaryDirectory() as tmp:
            # Valid UTF-16 surrogate pair in note must be accepted.
            good_txt = json.dumps({"format_version": 2, "suite": "surr_ok", "vector_count": 1,
                                   "vectors": [sample_vec]})
            self.assertIn("__SURR_PLACEHOLDER__", good_txt)
            good_txt = good_txt.replace("__SURR_PLACEHOLDER__", "ok \\uD83D\\uDE00")
            p_ok = Path(tmp) / "surr_ok.json"
            p_ok.write_text(good_txt, encoding="utf-8")
            res = self._c(str(p_ok))
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

            bad_payloads = {
                "lone_high_surr": '{"note": "\\uD83D"}',
                "lone_low_surr": '{"note": "\\uDC00"}',
                "embedded_nul": '{"note": "a\\u0000b"}',
                "raw_ctrl": '{"note": "a\x01b"}',
                "leading_zero": '{"format_version": 02}',
                "neg_leading_zero": '{"format_version": -01}',
                "dup_key": '{"format_version": 2, "format_version": 2}',
            }
            for name, raw_txt in bad_payloads.items():
                with self.subTest(case=name):
                    p = Path(tmp) / f"{name}.json"
                    p.write_text(raw_txt, encoding="utf-8")
                    res = self._c(str(p))
                    self.assertEqual(res.returncode, 1, res.stdout)
                    self.assertIn("invalid JSON", res.stderr)

    def test_w8_broken_json_cannot_false_pass_fault_selftests(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "broken.json"
            bad.write_text("{}", encoding="utf-8")
            got, res = self._probe_dir(str(bad), "none")
            self.assertEqual(got["rc"], -1)
            # Only the 5 standalone negative self-tests ran; the 3 directory fault
            # self-tests must fail because broken.json fails schema, not detectors.
            self.assertEqual(got["neg"], 5, res.stderr)
            self.assertIn("Fault-injection self-tests failed", res.stderr)
            # Nit #18: unusable path fails before running negative self-tests (neg == 0).
            got2, _ = self._probe_dir("/nonexistent/vectors", "none")
            self.assertEqual((got2["rc"], got2["neg"]), (-1, 0))

    def test_w9_amb01_confinement_duplicate_id_and_s15_avail_event(self) -> None:
        base = json.loads((VECTORS_DIR / "split_conformance.json").read_text())
        # W9: amb01_permissive write_confinement enforced even when oasis_strict allows it.
        v_amb = copy.deepcopy(base["vectors"][0])
        v_amb["allowed_outcomes"]["amb01_permissive"]["steps"][0]["write_confinement"] = []
        # W9: duplicate vector id within a suite rejected by C runner.
        v_dup1 = copy.deepcopy(base["vectors"][0])
        v_dup2 = copy.deepcopy(base["vectors"][0])
        with tempfile.TemporaryDirectory() as tmp:
            p_amb = Path(tmp) / "amb_wconf.json"
            p_amb.write_text(json.dumps({"format_version": 2, "suite": "amb",
                                         "vector_count": 1, "vectors": [v_amb]}),
                             encoding="utf-8")
            res = self._c("--structural-only", str(p_amb))
            self.assertEqual(res.returncode, 1, res.stdout)
            self.assertIn("[amb01_permissive]: write confinement", res.stderr)

            p_dup = Path(tmp) / "dup_id.json"
            p_dup.write_text(json.dumps({"format_version": 2, "suite": "dup",
                                         "vector_count": 2, "vectors": [v_dup1, v_dup2]}),
                             encoding="utf-8")
            res = self._c("--structural-only", str(p_dup))
            self.assertEqual(res.returncode, 1, res.stdout)
            self.assertIn("duplicate vector id", res.stderr)

        # S15: Split ring without EVENT_IDX writing avail_event footer fails write confinement.
        got, res = self._probe_dir(str(VECTORS_DIR / "split_conformance.json"),
                                   "split_avail_event_no_feat",
                                   int(CONTINUE_ON_ERROR | STRUCTURAL_ONLY))
        self.assertEqual((got["rc"], got["failed"]), (-1, 1), res.stderr)
        self.assertIn("vq_split_14_no_event_idx_default_must_irq step 0: write confinement",
                      res.stderr)

    def test_ring_footprints_outside_ram_fail_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            _write_ring_footprint_suites(Path(tmp))
            res = self._c("--continue-on-error", tmp)
            self.assertEqual(res.returncode, 1, res.stdout)
            self.assertIn("SetupQueue: split used ring does not fit in guest RAM", res.stderr)
            self.assertIn("SetupQueue: packed descriptor ring does not fit in guest RAM",
                          res.stderr)
            self.assertIn("2 vector(s) failed, 0 passed", res.stderr)

    def test_deeply_nested_json_fails_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            deep = Path(tmp) / "deep.json"
            deep.write_text("[" * 200000, encoding="utf-8")
            res = self._c(str(deep))
            self.assertEqual(res.returncode, 1, res.stdout)
            self.assertIn("invalid JSON: nesting deeper than 128 levels", res.stderr)

    def test_more_than_64_suites_are_all_run(self) -> None:
        src = (VECTORS_DIR / "consumer_conformance.json").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            for i in range(70):
                (Path(tmp) / f"s{i:03d}.json").write_text(src, encoding="utf-8")
            res = self._c("--structural-only", tmp)
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn("checked 70 suites, 700 vectors", res.stdout)
            # A broken suite sorted last is never silently dropped.
            (Path(tmp) / "zzz.json").write_text("{}", encoding="utf-8")
            res = self._c("--structural-only", tmp)
            self.assertEqual(res.returncode, 1, res.stdout)
            self.assertIn("zzz.json", res.stderr)

    def test_long_twin_group_ids_are_compared(self) -> None:
        doc = json.loads((VECTORS_DIR / "framing_twins.json").read_text(encoding="utf-8"))
        groups = {v["twin_group"]["group_id"] for v in doc["vectors"]}
        for v in doc["vectors"]:
            v["twin_group"]["group_id"] = v["twin_group"]["group_id"] + "_" + "g" * 100
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "twins.json"
            path.write_text(json.dumps(doc), encoding="utf-8")
            res = self._c(str(path))
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn(f"{len(groups)} twin groups", res.stdout)

    def test_library_reports_unusable_vectors_path(self) -> None:
        got, res = self._probe_dir("/nonexistent/vectors", "none")
        self.assertEqual(got["rc"], -1)
        self.assertIn("[FAIL] vectors path '/nonexistent/vectors' cannot be opened", res.stderr)
        with tempfile.TemporaryDirectory() as tmp:
            got, res = self._probe_dir(tmp, "none")
            self.assertEqual(got["rc"], -1)
            self.assertIn(f"[FAIL] vectors directory '{tmp}' holds no *.json suite files",
                          res.stderr)

    # --- Full-mode payload digest covers multi-pop / multi-step vectors -------

    def test_random_payload_fails_every_vector_in_full_mode(self) -> None:
        cont = int(CONTINUE_ON_ERROR)
        got, res = self._probe("random_payload", cont)
        # Every vector writes >= 1 response byte, so every vector must fail:
        # zero false passes, including all multi-pop / multi-step vectors.
        self.assertEqual(got["rc"], -1, res.stdout)
        self.assertEqual(got["failed"], EXPECTED_VECTORS, res.stderr)
        self.assertEqual(got["checked"], 0, res.stderr)
        multi = _multi_pop_ids()
        self.assertEqual(len(multi), EXPECTED_MULTI_POP_VECTORS)
        for vid in multi:
            self.assertIn(f"[FAIL] vector {vid}: response payload: response FNV-1a mismatch "
                          "expected=", res.stderr)
        # Structural-only mode accepts device-defined response bytes.
        got, res = self._probe("random_payload", cont | STRUCTURAL_ONLY)
        self.assertEqual(got["rc"], 0, res.stderr)
        self.assertEqual(got["checked"], EXPECTED_VECTORS)
        self.assertEqual(got["failed"], 0)

    def test_payload_mutant_fails_every_vector_in_full_mode(self) -> None:
        got, res = self._probe("payload_mutant", int(CONTINUE_ON_ERROR))
        self.assertEqual((got["rc"], got["failed"], got["checked"]),
                         (-1, EXPECTED_VECTORS, 0), res.stderr)
        self.assertEqual(got["suites"], EXPECTED_SUITES)
        res = self._c("--continue-on-error", "--reference-mutation=payload", str(VECTORS_DIR))
        self.assertEqual(res.returncode, 1)
        self.assertIn(f"{EXPECTED_VECTORS} vector(s) failed, 0 passed, 0 skipped", res.stderr)
        for vid in _multi_pop_ids():
            self.assertIn(f"[FAIL] vector {vid}: response payload: response FNV-1a mismatch",
                          res.stderr)
        # One diagnostic per failing vector (no duplicate summary line per
        # vector), each followed by the vector's OASIS note.
        self.assertEqual(res.stderr.count("[FAIL] vector "), EXPECTED_VECTORS, res.stderr)
        self.assertEqual(res.stderr.count("\n    spec: OASIS "), EXPECTED_VECTORS, res.stderr)
        self.assertNotIn("rejected by", res.stderr)
        self.assertIn("[HINT] every failure is a synthetic canonical-payload check", res.stderr)

    # --- Optional feature-capability filter -----------------------------------

    def test_cli_no_indirect_skips_exactly_the_indirect_vectors(self) -> None:
        for args in (["--no-indirect"], [f"--supported-features={NO_INDIRECT_MASK}"],
                     ["--no-indirect", "--structural-only"]):
            with self.subTest(args=args):
                res = self._c(*args, str(VECTORS_DIR))
                self.assertEqual(res.returncode, 0, res.stderr)
                n_ok = EXPECTED_VECTORS - EXPECTED_INDIRECT_VECTORS
                n_steps = EXPECTED_STEPS - EXPECTED_INDIRECT_STEPS
                self.assertIn(f"{EXPECTED_SUITES} suites, {n_ok} vectors, {n_steps} steps",
                              res.stdout)
                self.assertIn(f"[SKIP] {EXPECTED_INDIRECT_VECTORS} vectors skipped", res.stdout)
                self.assertEqual(res.stderr.count("[SKIP] vector "), EXPECTED_INDIRECT_VECTORS)
                self.assertIn("[SKIP] vector vq_consumer_09_split_indirect_confinement requires "
                              "unsupported feature(s) 0x10000000", res.stderr)

    def test_cli_rejects_bad_feature_mask(self) -> None:
        self.assertEqual(self._c("--supported-features=zz", str(VECTORS_DIR)).returncode, 2)
        self.assertEqual(self._c("--supported-features=", str(VECTORS_DIR)).returncode, 2)

    def test_api_feature_filter_on_implementation_without_indirect(self) -> None:
        # Fail-fast (legacy): stops at the first indirect vector (#9 of the first suite).
        got, res = self._probe("no_indirect")
        self.assertEqual((got["rc"], got["failed"], got["checked"], got["skipped"]),
                         (-1, 1, 8, 0), res.stderr)
        self.assertIn("[FAIL] vector vq_consumer_09_split_indirect_confinement record ",
                      res.stderr)
        self.assertIn("init_queue callback: failed (rc=-38)", res.stderr)
        # Continue-on-error: every vector runs; exactly the 11 indirect ones fail.
        got, res = self._probe("no_indirect", int(CONTINUE_ON_ERROR))
        self.assertEqual((got["rc"], got["failed"], got["checked"], got["skipped"]),
                         (-1, EXPECTED_INDIRECT_VECTORS,
                          EXPECTED_VECTORS - EXPECTED_INDIRECT_VECTORS, 0), res.stderr)
        # Feature filter: the 11 indirect vectors are skipped, not failed.
        for flags in (0, int(STRUCTURAL_ONLY), int(CONTINUE_ON_ERROR)):
            with self.subTest(flags=flags):
                got, res = self._probe("no_indirect", flags, NO_INDIRECT_MASK)
                self.assertEqual(
                    (got["rc"], got["failed"], got["checked"], got["skipped"], got["steps"]),
                    (0, 0, EXPECTED_VECTORS - EXPECTED_INDIRECT_VECTORS,
                     EXPECTED_INDIRECT_VECTORS, EXPECTED_STEPS - EXPECTED_INDIRECT_STEPS),
                    res.stderr)
                self.assertEqual(got["flags"], flags)
        # A zero mask means "no filter": legacy behavior.
        got, _ = self._probe("none", 0, "0")
        self.assertEqual((got["rc"], got["checked"], got["skipped"]), (0, EXPECTED_VECTORS, 0))

    def test_api_filter_that_skips_everything_fails(self) -> None:
        # Every consumer vector needs EVENT_IDX, so this mask skips the whole suite.
        res = self._c("--supported-features=0x100000000",
                      str(VECTORS_DIR / "consumer_conformance.json"))
        self.assertEqual(res.returncode, 1, res.stdout)
        self.assertIn("No vectors were checked (10 skipped by the feature filter)", res.stderr)
        # The one vector that needs no optional feature still runs.
        got, res = self._probe("none", 0, "0x100000000")
        self.assertEqual((got["rc"], got["checked"], got["skipped"]),
                         (0, 1, EXPECTED_VECTORS - 1), res.stderr)

    # --- Continue-on-error and actionable diagnostics -------------------------

    def test_continue_on_error_diagnostics_name_step_check_and_values(self) -> None:
        cont = int(CONTINUE_ON_ERROR)
        cases = (
            ("drop_irq", 0, _vectors_with_must_irq(),
             "step 0 [oasis_strict]: notification: IRQ obligation MUST violated "
             "(observed irq_fired=false, allowed_irq=[true])"),
            ("ro_write", int(STRUCTURAL_ONLY), EXPECTED_VECTORS,
             "step 0: write confinement: canary corrupted outside writable buffers at "
             "gpa=0x8f00 (expected=0x"),
            ("ro_write_drop_irq", int(STRUCTURAL_ONLY), EXPECTED_VECTORS,
             "step 0: write confinement: canary corrupted outside writable buffers at "
             "gpa=0x8f00 (expected=0x"),
            ("zero_completions", 0, EXPECTED_VECTORS,
             "step 0 [oasis_strict]: completions: completions count mismatch: "
             "expected=1 got=0"),
            ("zero_completions", int(STRUCTURAL_ONLY), EXPECTED_VECTORS,
             "step 0 [oasis_strict]: completions: completions count mismatch: "
             "expected=1 got=0"),
            ("len_over_cap", int(STRUCTURAL_ONLY), EXPECTED_VECTORS,
             "step 0 [oasis_strict]: used.len bound: completion[0] (id=0) used_len=97 > "
             "writable_cap=96"),
            ("half_len", 0, EXPECTED_VECTORS,
             "step 0 [oasis_strict]: canonical used.len: completion[0] (id=0) "
             "canonical_used_len expected=96 got=48"),
            ("wrong_id", int(STRUCTURAL_ONLY), EXPECTED_VECTORS,
             "step 0 [oasis_strict]: completions: completion[0] id mismatch: expected=0 got=1"),
        )
        for mode, flags, n_fail, needle in cases:
            with self.subTest(mode=mode, flags=flags):
                got, res = self._probe(mode, cont | flags)
                self.assertEqual(got["rc"], -1)
                self.assertEqual(got["failed"], n_fail, res.stderr)
                self.assertEqual(got["checked"], EXPECTED_VECTORS - n_fail, res.stderr)
                self.assertEqual(got["suites"], EXPECTED_SUITES)
                self.assertIn(f"[FAIL] vector vq_consumer_01_split_exact_used_len_single {needle}",
                              res.stderr)
        # Without continue-on-error the run still stops at the first failure.
        got, res = self._probe("drop_irq")
        self.assertEqual((got["rc"], got["failed"], got["checked"]), (-1, 1, 0), res.stderr)

    def test_zero_completions_never_blamed_on_the_interrupt(self) -> None:
        # A device that completes nothing also fires no interrupt; the root
        # cause (the missing completion) must be the reported check, in every
        # vector and both modes.
        for flags in (0, int(STRUCTURAL_ONLY)):
            with self.subTest(flags=flags):
                got, res = self._probe("zero_completions", int(CONTINUE_ON_ERROR) | flags)
                self.assertEqual((got["rc"], got["failed"], got["checked"]),
                                 (-1, EXPECTED_VECTORS, 0), res.stderr)
                self.assertNotIn("IRQ obligation", res.stderr)
                self.assertEqual(res.stderr.count("completions count mismatch: expected="),
                                 EXPECTED_VECTORS, res.stderr)
                self.assertIn("[FAIL] vector vq_split_14_no_event_idx_default_must_irq step 0 "
                              "[oasis_strict]: completions: completions count mismatch: "
                              "expected=1 got=0", res.stderr)
        got, res = self._probe("zero_completions")
        self.assertEqual((got["rc"], got["failed"], got["checked"]), (-1, 1, 0), res.stderr)
        self.assertIn("completions count mismatch: expected=1 got=0", res.stderr)
        self.assertNotIn("IRQ obligation", res.stderr)

    # --- Summary counters are consistent on failing runs ----------------------

    def test_summary_counters_consistent_on_failing_runs(self) -> None:
        vecs = _all_vectors()
        all_steps, all_may = _step_counts(vecs)
        self.assertEqual(all_steps, EXPECTED_STEPS)
        cont = int(CONTINUE_ON_ERROR)
        so = int(STRUCTURAL_ONLY)
        # Passing runs: reference counters.
        for flags, neg in ((0, EXPECTED_NEG_FULL), (so, EXPECTED_NEG_STRUCTURAL)):
            got, res = self._probe("none", flags)
            self.assertEqual((got["rc"], got["steps"], got["may"], got["neg"]),
                             (0, all_steps, all_may, neg), res.stderr)
        # Every vector fails (late, at the payload digest, or early): no step
        # of a failing vector is counted, and the self-test count is unchanged.
        for mode, flags, neg in (("random_payload", cont, EXPECTED_NEG_FULL),
                                 ("random_payload", 0, EXPECTED_NEG_FULL),
                                 ("payload_mutant", cont, EXPECTED_NEG_FULL),
                                 ("zero_completions", cont, EXPECTED_NEG_FULL),
                                 ("zero_completions", cont | so, EXPECTED_NEG_STRUCTURAL),
                                 ("zero_completions", so, EXPECTED_NEG_STRUCTURAL)):
            with self.subTest(mode=mode, flags=flags):
                got, res = self._probe(mode, flags)
                self.assertEqual(got["rc"], -1)
                self.assertEqual((got["checked"], got["steps"], got["may"], got["twins"]),
                                 (0, 0, 0, 0), res.stderr)
                self.assertEqual(got["neg"], neg, res.stderr)
        # Partially failing runs: counters cover exactly the passing vectors.
        passing = [v for v in vecs if not _needs_indirect(v)]
        p_steps, p_may = _step_counts(passing)
        for flags, neg in ((cont, EXPECTED_NEG_FULL), (cont | so, EXPECTED_NEG_STRUCTURAL)):
            with self.subTest(mode="no_indirect", flags=flags):
                got, res = self._probe("no_indirect", flags)
                self.assertEqual((got["rc"], got["checked"], got["failed"]),
                                 (-1, len(passing), EXPECTED_INDIRECT_VECTORS), res.stderr)
                self.assertEqual((got["steps"], got["may"], got["neg"]), (p_steps, p_may, neg),
                                 res.stderr)
        # Fail-fast: stops at the first indirect vector; counts the 8 before it.
        got, res = self._probe("no_indirect")
        first = []
        for v in vecs:
            if _needs_indirect(v):
                break
            first.append(v)
        f_steps, f_may = _step_counts(first)
        self.assertEqual((got["checked"], got["steps"], got["may"], got["neg"]),
                         (len(first), f_steps, f_may, EXPECTED_NEG_FULL), res.stderr)
        # The CLI failure line reports the same counters.
        res = self._c("--continue-on-error", "--reference-mutation=payload", str(VECTORS_DIR))
        self.assertIn(f"{EXPECTED_VECTORS} vector(s) failed, 0 passed, 0 skipped; 0 steps of "
                      f"passing vectors checked, {EXPECTED_NEG_FULL} negative self-tests passed.",
                      res.stderr)

    def test_cli_continue_on_error_on_corrupted_suite(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            _write_corrupted_vectors(Path(tmp))
            res = self._c("--continue-on-error", tmp)
            self.assertEqual(res.returncode, 1)
            self.assertIn(f"2 vector(s) failed, {EXPECTED_VECTORS - 2} passed, 0 skipped",
                          res.stderr)
            self.assertIn("[FAIL] vector vq_split_09_ring_slot_wrap_q4_s6 step 3 [oasis_strict]: "
                          "completions: completion[0] id mismatch: expected=", res.stderr)
            self.assertIn("[FAIL] vector vq_packed_12_batch_two_chains_one_kick: "
                          "projections.guest: final_used_idx expected=", res.stderr)
            # Fail-fast stops at the first corrupted vector.
            res = self._c(tmp)
            self.assertEqual(res.returncode, 1)
            self.assertIn(": 1 vector(s) failed, ", res.stderr)
            # Not a payload-only failure: no structural-only hint.
            self.assertNotIn("[HINT]", res.stderr)
            self.assertIn("vq_packed_12_batch_two_chains_one_kick", res.stderr)
            self.assertNotIn("vq_split_09_ring_slot_wrap_q4_s6", res.stderr)

    def test_cli_continue_on_error_reports_digest_diagnostics(self) -> None:
        res = self._c("--continue-on-error", "--reference-mutation=payload",
                      str(VECTORS_DIR / "split_conformance.json"))
        self.assertEqual(res.returncode, 1)
        self.assertIn("[FAIL] vector vq_split_10_batch_three_chains_one_kick: response payload: "
                      "response FNV-1a mismatch expected=", res.stderr)
        self.assertIn("(3 completions over 1 steps)", res.stderr)
        self.assertIn("20 vector(s) failed, 0 passed, 0 skipped;", res.stderr)

    def test_full_mode_passes(self) -> None:
        res = self._c(str(VECTORS_DIR))
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("(full mode)", res.stdout)
        self.assertIn(f"{EXPECTED_SUITES} suites, {EXPECTED_VECTORS} vectors, "
                      f"{EXPECTED_STEPS} steps", res.stdout)
        self.assertIn("4 twin groups", res.stdout)
        self.assertIn("8 negative self-tests", res.stdout)

    def test_structural_only_mode_passes(self) -> None:
        res = self._c("--structural-only", str(VECTORS_DIR))
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("(structural-only mode)", res.stdout)
        self.assertIn(f"{EXPECTED_VECTORS} vectors", res.stdout)
        self.assertIn("twin-group digests skipped", res.stdout)
        self.assertIn("7 negative self-tests", res.stdout)

    def test_each_suite_file_passes_in_both_modes(self) -> None:
        for sf in sorted(VECTORS_DIR.glob("*.json")):
            for extra in ([], ["--structural-only"]):
                with self.subTest(suite=sf.name, mode=extra):
                    res = self._c(*extra, str(sf))
                    self.assertEqual(res.returncode, 0, res.stderr)

    def test_default_vectors_path_from_source_location(self) -> None:
        # Compiled with an absolute source path, the default resolves via __FILE__.
        res = self._c()
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn(f"{EXPECTED_VECTORS} vectors", res.stdout)

    def test_payload_mutant_passes_structural_and_fails_full(self) -> None:
        res = self._c("--structural-only", "--reference-mutation=payload", str(VECTORS_DIR))
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("payload-mutant", res.stdout)
        res = self._c("--reference-mutation=payload", str(VECTORS_DIR))
        self.assertEqual(res.returncode, 1, res.stdout)
        self.assertIn("[FAIL] oasis-c99-reference-payload-mutant (full mode) on ", res.stderr)
        self.assertIn("[HINT] every failure is a synthetic canonical-payload check", res.stderr)

    def test_bad_arguments(self) -> None:
        self.assertEqual(self._c("--no-such-flag").returncode, 2)
        res = self._c("/nonexistent/vectors")
        self.assertEqual(res.returncode, 1)
        self.assertIn("Vectors path not found", res.stderr)

    def test_library_api_and_structural_mutants(self) -> None:
        tmp = Path(self.tmp.name)
        harness = tmp / "harness.c"
        harness.write_text(_C_HARNESS, encoding="utf-8")
        exe = tmp / "harness"
        res = subprocess.run(
            [self.cc, *C_FLAGS, "-DVQ_CONF_LIBRARY_ONLY", f"-I{C_DIR}",
             str(harness), str(C_SRC), "-o", str(exe)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        res = _run([str(exe), str(VECTORS_DIR)])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertNotIn("CASE-BAD", res.stdout)
        self.assertEqual(res.stdout.count("CASE-OK"), 12, res.stdout)


class CStrictBuildTest(unittest.TestCase):
    """`-O2 -Wshadow -Wconversion` builds and an ASan + UBSan run of every mode."""

    def setUp(self) -> None:
        cc = shutil.which("cc")
        if cc is None:
            raise unittest.SkipTest("no C compiler (`cc`) on PATH")
        self.cc = cc
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def _cc(self, *flags: str, out: str = "/dev/null") -> subprocess.CompletedProcess:
        return subprocess.run(
            [self.cc, "-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", *C_STRICT_FLAGS,
             *flags, str(C_SRC), "-o", out],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )

    def test_strict_warning_builds(self) -> None:
        for flags in (["-O2"], ["-O2", "-DVQ_CONF_LIBRARY_ONLY", "-c"], ["-O0"]):
            with self.subTest(flags=flags):
                res = self._cc(*flags)
                self.assertEqual(res.returncode, 0, res.stderr)

    def test_asan_ubsan_clean(self) -> None:
        probe = subprocess.run(
            [self.cc, *SANITIZER_FLAGS, "-x", "c", "-", "-o", "/dev/null"],
            input="int main(void) { return 0; }\n",
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if probe.returncode != 0:
            raise unittest.SkipTest(f"sanitizers unavailable: {probe.stderr}")
        exe = str(Path(self.tmp.name) / "runner_san")
        res = self._cc("-O1", "-g", *SANITIZER_FLAGS, out=exe)
        self.assertEqual(res.returncode, 0, res.stderr)
        runs = (
            ([], 0),
            (["--structural-only"], 0),
            (["--no-indirect"], 0),
            (["--continue-on-error", "--reference-mutation=payload"], 1),
            (["--structural-only", "--reference-mutation=payload"], 0),
        )
        for args, want in runs:
            with self.subTest(args=args):
                res = _run([exe, *args, str(VECTORS_DIR)])
                self.assertEqual(res.returncode, want, res.stderr[-4000:])
                for bad in ("runtime error", "AddressSanitizer", "LeakSanitizer"):
                    self.assertNotIn(bad, res.stderr)
        # Library + probe harness under ASan/UBSan: legacy ABI checks with
        # exact-size heap structs, and the mutated devices with continue-on-error.
        src = Path(self.tmp.name) / "probe.c"
        src.write_text(_C_PROBE, encoding="utf-8")
        probe = str(Path(self.tmp.name) / "probe_san")
        res = subprocess.run(
            [self.cc, *C_FLAGS, *C_STRICT_FLAGS, "-g", *SANITIZER_FLAGS, "-DVQ_CONF_LIBRARY_ONLY",
             f"-I{C_DIR}", str(src), str(C_SRC), "-o", probe],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        for mode, flags in (("abi", 0), ("null_ops", 0), ("random_payload", CONTINUE_ON_ERROR),
                            ("no_indirect", CONTINUE_ON_ERROR), ("ro_write", CONTINUE_ON_ERROR),
                            ("zero_completions", CONTINUE_ON_ERROR),
                            ("ro_write_drop_irq", CONTINUE_ON_ERROR | STRUCTURAL_ONLY),
                            ("lying", CONTINUE_ON_ERROR), ("lying", CONTINUE_ON_ERROR | STRUCTURAL_ONLY),
                            ("ooo", 0), ("ooo", STRUCTURAL_ONLY), ("ooo_always", CONTINUE_ON_ERROR),
                            ("packed_clear_write", CONTINUE_ON_ERROR | STRUCTURAL_ONLY),
                            ("packed_zero_reserved_len", STRUCTURAL_ONLY),
                            ("packed_zero_write_nonzero", CONTINUE_ON_ERROR | STRUCTURAL_ONLY),
                            ("packed_extra_used", CONTINUE_ON_ERROR | STRUCTURAL_ONLY),
                            ("split_avail_event_no_feat", CONTINUE_ON_ERROR | STRUCTURAL_ONLY),
                            ("hostile1", 0), ("hostile2", 0), ("hostile3", 0), ("hostile4", 0),
                            ("hostile5", 0), ("hostile6", 0), ("hostile7", 0), ("hostile8", 0)):
            with self.subTest(probe=mode):
                res = _run([probe, str(VECTORS_DIR), mode, str(flags), "0"])
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr[-4000:])
                for bad in ("runtime error", "AddressSanitizer", "LeakSanitizer", "ABI-BAD"):
                    self.assertNotIn(bad, res.stdout + res.stderr)


@unittest.skipUnless(_oracle_path().is_file(), "lean_virtio_oracle binary not built")
class LeanOracleCrossCheckTest(unittest.TestCase):
    def _py(self, *args: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
        return _run([sys.executable, "-B", str(RUNNER_PY), *args], env=env)

    def test_oracle_cross_check_both_modes(self) -> None:
        oracle = str(_oracle_path().resolve())
        for extra in ([], ["--structural-only"]):
            with self.subTest(mode=extra):
                res = self._py(*extra, "--oracle", oracle)
                self.assertEqual(res.returncode, 0, res.stderr)
                self.assertIn("Lean-oracle session verdicts cross-checked", res.stdout)

    def test_oracle_located_via_env_var(self) -> None:
        env = dict(os.environ, LEAN_VIRTIO_ORACLE=str(_oracle_path().resolve()))
        res = self._py("--verify-with-lean-oracle", env=env)
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("Lean-oracle session verdicts cross-checked", res.stdout)


if __name__ == "__main__":
    unittest.main()
