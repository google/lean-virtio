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

"""Unit and negative-rule tests for OASIS traceability (R1-R7) and kernel reflection
(R8-R10 viewer rules are covered by test_alignment_rules.py and test_rich_display.py)."""

from __future__ import annotations

import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
TRACEABILITY_DIR = TESTS_DIR.parent
LEAN_VIRTIO_DIR = TRACEABILITY_DIR.parent
SPEC_DIR = LEAN_VIRTIO_DIR
BUILD_DIR = LEAN_VIRTIO_DIR / "build"
REQUIREMENTS_DIR = TRACEABILITY_DIR / "ledgers"

if str(TRACEABILITY_DIR) not in sys.path:
    sys.path.insert(0, str(TRACEABILITY_DIR))

import check_trace  # noqa: E402
import oasis_tex  # noqa: E402


OASIS_DIR = LEAN_VIRTIO_DIR / "third_party" / "virtio-spec"
SENTENCES_PATH = BUILD_DIR / "sentences.json"
VIRTQUEUE_OASIS_FILES = frozenset({"split-ring.tex", "packed-ring.tex", "virtio-queue.h"})


def _copy_requirements_dir(
    src_dir: Path,
    dst_dir: Path,
    *,
    virtqueue_text: str | None = None,
    extra_files: dict[str, str] | None = None,
) -> Path:
    """Copy the full `traceability/ledgers/` directory into `dst_dir` before mutating a file,
    preserving sibling `*.toml` ledgers (e.g., Transport) alongside `virtqueue.toml`."""
    shutil.copytree(src_dir, dst_dir)
    if virtqueue_text is not None:
        (dst_dir / "virtqueue.toml").write_text(virtqueue_text, encoding="utf-8")
    for rel_name, content in (extra_files or {}).items():
        out_path = dst_dir / rel_name
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(content, encoding="utf-8")
    return dst_dir


class TestOasisExtraction(unittest.TestCase):
    def test_sentences_inventory_matches_pinned_oasis(self) -> None:
        oasis_tex.ensure_sentences_file(OASIS_DIR, SENTENCES_PATH)
        disk = json.loads(SENTENCES_PATH.read_text(encoding="utf-8"))
        fresh = oasis_tex.extract_sentences_payload(OASIS_DIR)
        self.assertEqual(disk, fresh)
        self.assertGreaterEqual(disk["counts"]["required_normative"], 71)
        self.assertGreaterEqual(disk["counts"]["required_total"], 92)
        # Preserve exact Virtqueue baseline counts across split-ring.tex, packed-ring.tex, virtio-queue.h
        vq_sents = [s for s in disk["sentences"] if s.get("file") in VIRTQUEUE_OASIS_FILES]
        vq_req_norm = sum(
            1
            for s in vq_sents
            if s.get("required") and s.get("section_kind") in {"driver_normative", "device_normative"}
        )
        vq_req_total = sum(1 for s in vq_sents if s.get("required"))
        self.assertEqual(vq_req_norm, 71)
        self.assertEqual(vq_req_total, 92)
        # Ensure BSD license boilerplate was stripped from virtio-queue.h units
        for s in disk["sentences"]:
            self.assertNotIn("BSD licensed", s["text"])

    def test_verify_upstream_dir_accepts_matching_and_rejects_mismatch(self) -> None:
        self.assertEqual(oasis_tex.verify_upstream_dir(OASIS_DIR, OASIS_DIR), [])
        with tempfile.TemporaryDirectory() as tmp:
            fake_up = Path(tmp)
            for fname in oasis_tex.OASIS_PIN["files"]:
                dst = fake_up / fname
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes((OASIS_DIR / fname).read_bytes())
            self.assertEqual(oasis_tex.verify_upstream_dir(fake_up, OASIS_DIR), [])
            (fake_up / "split-ring.tex").write_bytes(b"corrupted upstream content\n")
            errs = oasis_tex.verify_upstream_dir(fake_up, OASIS_DIR)
            self.assertEqual(len(errs), 1)
            self.assertIn("split-ring.tex", errs[0])

    def test_extract_oasis_full_sections_includes_device_types_and_preserves_other_chapters(self) -> None:
        full_secs = check_trace._extract_oasis_full_sections(OASIS_DIR)
        for expected in (
            "§2.1",
            "§2.2",
            "§2.5",
            "§3.1",
            "§4.1",
            "§4.2",
            "§5",
            "§5.4",
            "§5.4.1",
            "§5.4.2",
            "§5.4.3",
            "§5.4.4",
            "§5.4.5",
            "§5.4.6",
            "§5.4.6.1",
            "§5.4.6.2",
            "§6",
            "§6.1",
            "§6.2",
            "§6.3",
        ):
            self.assertIn(expected, full_secs, f"Missing OASIS section {expected}")
        self.assertNotIn("§5.4.99", full_secs)
        self.assertTrue(check_trace._is_device_module("LeanVirtio.Device"))
        self.assertTrue(check_trace._is_device_module("LeanVirtio.Device.Entropy"))
        self.assertFalse(check_trace._is_device_module("LeanVirtio.DeviceOther"))
        self.assertTrue(check_trace._is_device_source("LeanVirtio/Device.lean"))
        self.assertTrue(check_trace._is_device_source("LeanVirtio/Device/Entropy.lean"))
        self.assertTrue(check_trace._is_device_source("Oracle/Device/Eval.lean"))
        # Device spec leaf modules are no longer exempt from R2 OASIS Purity: every device spec
        # module MUST carry @[oasis] / @[oasis_condition] tags and matching requirements.
        self.assertTrue(check_trace._is_spec_module("LeanVirtio.Device.Entropy"))
        self.assertTrue(check_trace._is_spec_module("LeanVirtio.Device.Console"))
        self.assertTrue(check_trace._is_spec_module("LeanVirtio.Device.UntaggedProbe"))
        self.assertFalse(check_trace._is_spec_module("LeanVirtio.Device.Proofs.Entropy"))
        self.assertTrue(check_trace._is_spec_module("LeanVirtio.Virtqueue.UntaggedProbe"))


class TestKernelReflectionHygiene(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.oasis_dir = OASIS_DIR
        cls.sentences_path = SENTENCES_PATH
        oasis_tex.ensure_sentences_file(cls.oasis_dir, cls.sentences_path)
        cls.requirements_path = REQUIREMENTS_DIR
        cls.export_path = BUILD_DIR / "export.json"
        if not cls.export_path.is_file():
            env = os.environ.copy()
            env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
            subprocess.run(["lake", "build"], cwd=str(LEAN_VIRTIO_DIR), env=env, check=True)
            subprocess.run(
                ["lake", "exe", "trace_export", "--out", str(cls.export_path)],
                cwd=str(LEAN_VIRTIO_DIR),
                env=env,
                check=True,
            )

    def test_public_helpers_through_library_import(self) -> None:
        """A consumer needs neither import all nor knowledge of individual modules."""
        script = """
import LeanVirtio
#check LeanVirtio.flatRanges_length
#check LeanVirtio.GuestRange.mem_flat_iff
#check LeanVirtio.splitWF_iff_layoutOk
#check LeanVirtio.Memory.RC11.sameLoc_iff_loc
#check LeanVirtio.DriverStar.publish_chain_complete
#check LeanVirtio.split_reference_device_safe
#check LeanVirtio.neg_split_drv_missing_sc_lost_irq
#check LeanVirtio.neg_packed_drv_missing_sc_lost_irq
#check LeanVirtio.neg_split_dev_missing_sc_lost_irq
#check LeanVirtio.neg_packed_dev_missing_sc_lost_irq
"""
        env = os.environ.copy()
        env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
        result = subprocess.run(
            ["lake", "env", "lean", "--stdin"], cwd=LEAN_VIRTIO_DIR, env=env,
            input=script, capture_output=True, text=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_kernel_alpha_and_comment_invariance_via_lean_frontend(self) -> None:
        """Verify at the Lean kernel Expr level that binder names/mdata preserve hashes and `by native_decide` is caught."""
        lean_bin = Path.home() / ".elan" / "bin" / "lean"
        if not lean_bin.is_file():
            self.skipTest("lean binary not found in ~/.elan/bin")

        script = """
import Lean
import LeanVirtio.Tools.TraceExport.Core
open Lean TraceExportCore

inductive ProbePayload where
  | c1 (x : Nat)
  | c2 (x : Nat)
  | c3 (x : Nat)
  | c4 (x : Nat)
  | c5 (x : Nat)
  | c6 (x : Nat)
  | c7 (x : Nat)
  | c8 (x : Nat)
  | c9 (x : Nat)
  | c10 (x : Nat)
  deriving DecidableEq

theorem cleanDecideThm : (1 + 1 == 2) = true := by decide
theorem badNativeDecideThm : (1 + 1 == 2) = true := by native_decide
theorem transitiveNativeCaller : (1 + 1 == 2) = true := badNativeDecideThm

#eval show MetaM Unit from do
  let ty1 := Expr.forallE `alpha (mkConst `Nat) (mkApp (mkConst `Nat.succ) (mkBVar 0)) .default
  let ty2 := Expr.forallE `beta  (mkConst `Nat) (Expr.mdata {} (mkApp (mkConst `Nat.succ) (mkBVar 0))) .default
  let tyImpl := Expr.forallE `alpha (mkConst `Nat) (mkApp (mkConst `Nat.succ) (mkBVar 0)) .implicit
  let h1 := hashExprHex [`u] (Expr.sort (.param `u))
  let h2 := hashExprHex [`v] (Expr.sort (.param `v))
  if hashExprHex [] ty1 != hashExprHex [] ty2 then
    throwError "alpha/mdata invariance broken"
  if hashExprHex [] ty1 == hashExprHex [] tyImpl then
    throwError "binderInfo distinction broken"
  if h1 != h2 then
    throwError "universe param alpha invariance broken"
  let env ← getEnv
  -- Verify macro-hygiene scopes (._@.<Mod>.<hash>._hygCtx._hyg.<n>) are normalized away
  -- while preserving distinct suffixes such as `.het`.
  let mut sawSameCtor := false
  let mut sawSameCtorHet := false
  for (nm, _) in env.constants.map₂.toList do
    let canon := canonConstNameStr nm
    if canon.startsWith "ProbePayload." then
      if (canon.splitOn "._@.").length > 1 || (canon.splitOn "_hyg").length > 1 then
        throwError s!"macro hygiene scope leaked into canonConstNameStr: {canon}"
      if canon == "ProbePayload.match_on_same_ctor" then sawSameCtor := true
      if canon == "ProbePayload.match_on_same_ctor.het" then sawSameCtorHet := true
  if !sawSameCtor || !sawSameCtorHet then
    throwError s!"expected normalized match_on_same_ctor (.het) helpers, got ({sawSameCtor}, {sawSameCtorHet})"
  let (cleanND, _) := (hasTransitiveNativeDecide (fun _ => true) env `cleanDecideThm).run {}
  let (badND, _) := (hasTransitiveNativeDecide (fun _ => true) env `badNativeDecideThm).run {}
  let (callerND, _) := (hasTransitiveNativeDecide (fun _ => true) env `transitiveNativeCaller).run {}
  if cleanND then
    throwError "clean `by decide` theorem falsely flagged as native_decide"
  if !badND then
    throwError "direct `by native_decide` theorem was NOT detected by hasTransitiveNativeDecide"
  if !callerND then
    throwError "caller of `by native_decide` theorem was NOT detected"
"""
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "Probe.lean"
            src.write_text(script, encoding="utf-8")
            env = os.environ.copy()
            env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
            res = subprocess.run(
                ["lake", "env", "lean", str(src)],
                cwd=str(LEAN_VIRTIO_DIR),
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, f"Kernel hash / native_decide probe failed: {res.stderr}\n{res.stdout}")

    def test_role_kind_violation_fails_check_trace(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            # Tagging a `def` (`kind != "thm"`) with `refinement` MUST fail check_trace R3
            exp_mut = json.loads(self.export_path.read_text(encoding="utf-8"))
            exp_mut["oasisTags"].append(
                {
                    "decl": "LeanVirtio.MAX_QUEUE_SIZE",
                    "reqId": "split.layout.max_queue_size",
                    "role": "refinement",
                }
            )
            by_name = {d["name"]: d for d in exp_mut["declarations"]}
            priv_witness = next(
                t for t in exp_mut["oasisTags"]
                if t["role"] == "witness" and by_name[t["decl"]].get("isPrivate")
            )
            pub_witnesses = [
                t for t in exp_mut["oasisTags"]
                if t["role"] == "witness" and not by_name[t["decl"]].get("isPrivate")
            ]
            pub_witness = pub_witnesses[0]
            pub_witness_unmarked = next(t for t in pub_witnesses if t["decl"] != pub_witness["decl"])
            claims = [t for t in exp_mut["oasisTags"] if t["role"] == "obligation"]
            entropy = next(t for t in claims if t["reqId"] == "entropy.op.no_readable_buffers")
            obligation, both, unmarked, norm_witness = [t for t in claims if t != entropy][:4]
            by_name[both["decl"]]["isHelper"] = True
            by_name[pub_witness_unmarked["decl"]]["isHelper"] = False
            exp_mut["oasisTags"].remove(unmarked)
            # A public helper may provide refinement evidence, but cannot cover the sentence.
            entropy["role"] = "refinement"
            by_name[entropy["decl"]]["isHelper"] = True
            exp_mut["oasisTags"].extend([
                dict(priv_witness, role="obligation"),
                dict(obligation, role="witness"),
                dict(obligation, reqId=priv_witness["reqId"]),
                dict(norm_witness, role="witness"),
                {
                    "decl": "LeanVirtio.nonvacuity_T2_splitWF",
                    "reqId": "split.layout.alignment_and_contiguity",
                    "role": "obligation",
                },
            ])
            mut_exp = tdir / "export_bad_role.json"
            mut_exp.write_text(json.dumps(exp_mut), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(any("R3 (Roles)" in e and "MAX_QUEUE_SIZE" in e for e in errs))
            self.assertTrue(any(priv_witness["decl"] in e and "must be public" in e for e in errs))
            self.assertTrue(any(priv_witness["decl"] in e and "cannot also claim obligations" in e for e in errs))
            self.assertFalse(any(pub_witness["decl"] in e and "R3 (Roles)" in e for e in errs))
            self.assertTrue(any(pub_witness_unmarked["decl"] in e and "exactly one obligation" in e for e in errs))
            self.assertTrue(any(norm_witness["decl"] in e and "cannot also claim obligations" in e for e in errs))
            self.assertTrue(any(obligation["decl"] in e and "cannot also claim obligations" in e for e in errs))
            self.assertTrue(any(obligation["decl"] in e and "exactly one obligation" in e for e in errs))
            self.assertTrue(any(both["decl"] in e and "cannot claim obligations" in e for e in errs))
            self.assertTrue(any(unmarked["decl"] in e and "exactly one obligation" in e for e in errs))
            self.assertFalse(any(entropy["decl"] in e and "R3 (Roles)" in e for e in errs))
            self.assertTrue(any("entropy.op.no_readable_buffers" in e and "lacks a public obligation" in e for e in errs))
            self.assertTrue(
                any(
                    "R3 (Witnesses)" in e
                    and "LeanVirtio.nonvacuity_T2_splitWF" in e
                    and "cannot also claim obligations" in e
                    for e in errs
                )
            )

    def test_rc11_decoupled_and_r3_exempt_by_module_only(self) -> None:
        for rc11_file in sorted((LEAN_VIRTIO_DIR / "LeanVirtio" / "RC11").glob("*.lean")):
            src = rc11_file.read_text(encoding="utf-8")
            self.assertNotIn("LeanVirtio.Trace.Attr", src, rc11_file.name)
            self.assertNotIn("oasis_helper", src, rc11_file.name)

        exp_mut = json.loads(self.export_path.read_text(encoding="utf-8"))
        base = {"kind": "thm", "lineStart": 1, "isProjection": False, "isInternal": False, "isPrivate": False, "isHelper": False, "typeDeps": [], "valueDeps": [], "axioms": [], "hasSorry": False}
        exp_mut["declarations"].extend([
            {**base, "name": "LeanVirtio.Probe.rc11ModThm", "userName": "LeanVirtio.Probe.rc11ModThm", "module": "LeanVirtio.RC11.Probe"},
            {**base, "name": "LeanVirtio.Probe.rc11TwoOblsThm", "userName": "LeanVirtio.Probe.rc11TwoOblsThm", "module": "LeanVirtio.RC11.Probe"},
            {**base, "name": "LeanVirtio.Probe.rc11HelperOblThm", "userName": "LeanVirtio.Probe.rc11HelperOblThm", "module": "LeanVirtio.RC11.Probe", "isHelper": True},
            {**base, "name": "LeanVirtio.Memory.RC11.fakeNameThm", "userName": "LeanVirtio.Memory.RC11.fakeNameThm", "module": "LeanVirtio.Proofs.Probe"},
            {**base, "name": "LeanVirtio.Probe.rc11PrefixThm", "userName": "LeanVirtio.Probe.rc11PrefixThm", "module": "LeanVirtio.RC11Fake"},
        ])
        exp_mut["oasisTags"].extend([
            {"decl": "LeanVirtio.Probe.rc11TwoOblsThm", "reqId": "split.layout.max_queue_size", "role": "obligation"},
            {"decl": "LeanVirtio.Probe.rc11TwoOblsThm", "reqId": "split.layout.alignment_and_contiguity", "role": "obligation"},
            {"decl": "LeanVirtio.Probe.rc11HelperOblThm", "reqId": "split.layout.max_queue_size", "role": "obligation"},
        ])
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_rc11_r3.json"
            mut_exp.write_text(json.dumps(exp_mut), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertFalse(any("LeanVirtio.Probe.rc11ModThm" in e for e in errs), errs)
            self.assertTrue(any("LeanVirtio.Probe.rc11TwoOblsThm" in e and "exactly one obligation" in e for e in errs), errs)
            self.assertTrue(any("LeanVirtio.Probe.rc11HelperOblThm" in e and "cannot claim obligations" in e for e in errs), errs)
            self.assertTrue(any("LeanVirtio.Memory.RC11.fakeNameThm" in e and "exactly one obligation" in e for e in errs), errs)
            self.assertTrue(any("LeanVirtio.Probe.rc11PrefixThm" in e and "exactly one obligation" in e for e in errs), errs)

    def test_bitvec_literals_do_not_leak_internal_tofin(self) -> None:
        exp = json.loads(self.export_path.read_text(encoding="utf-8"))
        by_name = {d["name"]: d for d in exp["declarations"]}
        for d in exp["declarations"]:
            lit = d.get("literal")
            if isinstance(lit, str):
                self.assertNotIn("toFin", lit, f"{d['name']} leaked toFin in literal: {lit}")
                self.assertNotIn("Fin.Internal", lit, f"{d['name']} leaked Fin.Internal in literal: {lit}")
            lfields = d.get("literalFields")
            if isinstance(lfields, list):
                for entry in lfields:
                    field = str(entry.get("field", ""))
                    val = str(entry.get("value", ""))
                    self.assertNotEqual(field, "toFin", f"{d['name']} leaked toFin field: {lfields}")
                    self.assertNotIn("Fin.Internal", val, f"{d['name']} leaked Fin.Internal in field: {entry}")
                    self.assertNotIn("#", val, f"{d['name']} left unformatted BitVec literal in field: {entry}")
        for name, expected in (
            ("LeanVirtio.VIRTQ_DESC_F_NEXT", "1"),
            ("LeanVirtio.VIRTQ_DESC_F_USED", "32768"),
            ("LeanVirtio.Transport.MMIO_MAGIC_VALUE_CONST", "1953655158"),
            ("LeanVirtio.Transport.MMIO_INT_KNOWN_MASK", "3"),
        ):
            self.assertIn(name, by_name)
            self.assertEqual(by_name[name].get("literal"), expected, name)
            self.assertIsNone(by_name[name].get("literalFields"), name)
        init_lc = by_name["LeanVirtio.Transport.initLifecycleState"]
        status_vals = [e["value"] for e in (init_lc.get("literalFields") or []) if e.get("field") == "status"]
        self.assertEqual(status_vals, ["0"])


class TestCheckTraceNegativeRules(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.oasis_dir = OASIS_DIR
        cls.sentences_path = SENTENCES_PATH
        oasis_tex.ensure_sentences_file(cls.oasis_dir, cls.sentences_path)
        cls.requirements_path = REQUIREMENTS_DIR
        cls.virtqueue_req_path = cls.requirements_path / "virtqueue.toml"
        cls.export_path = BUILD_DIR / "export.json"

    def test_baseline_r1_to_r7_pass(self) -> None:
        errs, payload = check_trace.verify_all(
            lean_root=LEAN_VIRTIO_DIR,
            oasis_dir=self.oasis_dir,
            sentences_path=self.sentences_path,
            requirements_path=self.requirements_path,
            export_path=self.export_path,
        )
        self.assertEqual(errs, [])
        self.assertEqual(payload["counts"]["oasis_required_covered"], payload["counts"]["oasis_required_total"])

    def test_requirements_dir_loading_merges_and_rejects_empty_or_dup_ambiguity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            empty_dir = Path(tmp) / "empty"
            empty_dir.mkdir()
            with self.assertRaises(FileNotFoundError):
                check_trace.load_requirements_doc(empty_dir)

            multi_dir = Path(tmp) / "multi"
            (multi_dir / "devices").mkdir(parents=True)
            (multi_dir / "a.toml").write_text(
                'schema_version = 1\n'
                '[[requirements]]\nid = "a.1"\n'
                '[ambiguities.AMB-01]\ntitle = "A"\n'
                '[[glossary]]\nterm = "t1"\nlean = "X"\n'
                '[[flows]]\nid = "f1"\n',
                encoding="utf-8",
            )
            (multi_dir / "devices" / "b.toml").write_text(
                'schema_version = 1\n'
                '[[requirements]]\nid = "b.1"\n'
                '[ambiguities.AMB-02]\ntitle = "B"\n'
                '[[glossary]]\nterm = "t2"\nlean = "Y"\n'
                '[[flows]]\nid = "f2"\n',
                encoding="utf-8",
            )
            doc = check_trace.load_requirements_doc(multi_dir)
            self.assertEqual(doc["schema_version"], 1)
            self.assertEqual([r["id"] for r in doc["requirements"]], ["a.1", "b.1"])
            self.assertEqual(sorted(doc["ambiguities"]), ["AMB-01", "AMB-02"])
            self.assertEqual([g["term"] for g in doc["glossary"]], ["t1", "t2"])
            self.assertEqual([f["id"] for f in doc["flows"]], ["f1", "f2"])

            # Duplicate ambiguity key across files MUST raise ValueError
            (multi_dir / "devices" / "c.toml").write_text(
                'schema_version = 1\n[ambiguities.AMB-01]\ntitle = "Dup"\n',
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                check_trace.load_requirements_doc(multi_dir)

    def test_r2_missing_required_sentence_fails(self) -> None:
        req_txt = self.virtqueue_req_path.read_text(encoding="utf-8").replace(
            '  "split-ring.tex:drv-the-virtqueue-available-ring#6582c7eb",\n',
            '  "split-ring.tex:split-virtqueues#3013f244",\n',
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_req_dir = _copy_requirements_dir(
                self.requirements_path, Path(tmp) / "requirements", virtqueue_text=req_txt
            )
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_req_dir,
                export_path=self.export_path,
            )
            self.assertTrue(any("R2 (Exhaustive)" in e for e in errs), f"Expected R2 failure, got {errs}")

    def test_r3_missing_refinement_role_fails(self) -> None:
        exp_mut = json.loads(self.export_path.read_text(encoding="utf-8"))
        exp_mut["oasisTags"] = [
            t
            for t in exp_mut["oasisTags"]
            if not (t["reqId"] == "split.layout.max_queue_size" and t["role"] == "refinement")
        ]
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export.json"
            mut_exp.write_text(json.dumps(exp_mut), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(any("R3 (Roles)" in e for e in errs), f"Expected R3 failure, got {errs}")

    def test_r4_missing_feature_condition_in_closure_fails(self) -> None:
        req_txt = self.virtqueue_req_path.read_text(encoding="utf-8").replace(
            'id = "split.layout.max_queue_size"\ntitle = "Split Virtqueue Maximum Queue Size (32768)"',
            'id = "split.layout.max_queue_size"\nfeature_gate = "VIRTIO_F_EVENT_IDX"\ntitle = "Split Virtqueue Maximum Queue Size (32768)"',
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_req_dir = _copy_requirements_dir(
                self.requirements_path, Path(tmp) / "requirements", virtqueue_text=req_txt
            )
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_req_dir,
                export_path=self.export_path,
            )
            self.assertTrue(any("R4 (Conditions)" in e for e in errs), f"Expected R4 failure, got {errs}")

    def test_r5_sorry_or_native_decide_fails(self) -> None:
        exp_mut = json.loads(self.export_path.read_text(encoding="utf-8"))
        exp_mut["declarations"][0]["axioms"].append("sorryAx")
        exp_mut["declarations"][1]["usesNativeDecide"] = True
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export.json"
            mut_exp.write_text(json.dumps(exp_mut), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(any("sorryAx" in e for e in errs), f"Expected sorryAx failure, got {errs}")
            self.assertTrue(any("native_decide" in e for e in errs), f"Expected native_decide failure, got {errs}")

    def test_r6_invalid_section_citation_fails(self) -> None:
        exp_mut = json.loads(self.export_path.read_text(encoding="utf-8"))
        exp_mut["declarations"][0]["docString"] = "Invalid section citation §2.7.99."
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export.json"
            mut_exp.write_text(json.dumps(exp_mut), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(any("R6 (Section)" in e and "§2.7.99" in e for e in errs), f"Expected R6 failure, got {errs}")

    def test_r7_disconnected_ambiguity_fails(self) -> None:
        req_txt = self.virtqueue_req_path.read_text(encoding="utf-8").replace(
            '  "packed.sg.mid_chain_unavailability",\n',
            "",
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_req_dir = _copy_requirements_dir(
                self.requirements_path, Path(tmp) / "requirements", virtqueue_text=req_txt
            )
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_req_dir,
                export_path=self.export_path,
            )
            self.assertTrue(any("R7 (Ambiguity)" in e for e in errs), f"Expected R7 failure, got {errs}")

    def test_r7_ambiguity_declarations_and_linked_flows_fail_closed(self) -> None:
        base_errs, base_payload = check_trace.verify_all(
            lean_root=LEAN_VIRTIO_DIR,
            oasis_dir=self.oasis_dir,
            sentences_path=self.sentences_path,
            requirements_path=self.requirements_path,
            export_path=self.export_path,
        )
        self.assertEqual(base_errs, [])
        exp = json.loads(self.export_path.read_text(encoding="utf-8"))
        # Pick one exported non-internal declaration not currently in symbol_index to verify index inclusion.
        extra_decl = next(
            d["name"]
            for d in exp["declarations"]
            if not d.get("isInternal")
            and not check_trace._is_auto_child(d["name"])
            and d["name"] not in base_payload["symbol_index"]
        )

        def run_probe(extra_amb_fields: str) -> tuple[list[str], dict]:
            probe_toml = (
                "schema_version = 1\n\n"
                "[[requirements]]\n"
                'id = "split.probe.amb_test"\n'
                'title = "Synthetic ambiguity probe"\n'
                'actor = "invariant"\n'
                'modality = "may"\n'
                'disposition = "out-of-scope"\n'
                'ambiguity_ids = ["AMB-99"]\n'
                'sentence_ids = ["split-ring.tex:split-virtqueues#3013f244"]\n'
                'rationale = "Synthetic probe for R7 ambiguity declarations and linked_flows validation."\n\n'
                "[ambiguities.AMB-99]\n"
                'title = "Synthetic Ambiguity"\n'
                'sections = ["§2.7"]\n'
                'oasis_issue_slug = "01-zero-length-descriptor-order"\n'
                'summary = "Synthetic probe."\n'
                'linked_requirements = ["split.probe.amb_test"]\n'
                f"{extra_amb_fields}"
            )
            with tempfile.TemporaryDirectory() as tmp:
                mut_req_dir = _copy_requirements_dir(
                    self.requirements_path,
                    Path(tmp) / "requirements",
                    extra_files={"amb_probe.toml": probe_toml},
                )
                return check_trace.verify_all(
                    lean_root=LEAN_VIRTIO_DIR,
                    oasis_dir=self.oasis_dir,
                    sentences_path=self.sentences_path,
                    requirements_path=mut_req_dir,
                    export_path=self.export_path,
                )

        # Positive: explicit declarations + linked_flows pass, preserve order, keep oasis_issue_slug,
        # and add explicit ambiguity declarations to symbol_index with `refs`.
        errs_ok, payload_ok = run_probe(
            f'declarations = ["{extra_decl}", "LeanVirtio.ChainPolicy.oasis"]\n'
            'linked_flows = ["split.flow.framing_and_indirect", "split.flow.lifecycle"]\n'
        )
        self.assertEqual(errs_ok, [], errs_ok)
        amb99 = payload_ok["ambiguities"]["AMB-99"]
        self.assertEqual(amb99["declarations"], [extra_decl, "LeanVirtio.ChainPolicy.oasis"])
        self.assertEqual(amb99["linked_flows"], ["split.flow.framing_and_indirect", "split.flow.lifecycle"])
        self.assertEqual(amb99["oasis_issue_slug"], "01-zero-length-descriptor-order")
        self.assertIn(extra_decl, payload_ok["symbol_index"])
        self.assertIsInstance(payload_ok["symbol_index"][extra_decl].get("refs"), list)

        # Negative: unknown declaration fails R7.
        errs_unk_decl, _ = run_probe('declarations = ["LeanVirtio.DoesNotExist"]\n')
        self.assertTrue(
            any("R7 (Ambiguity)" in e and "AMB-99" in e and "unknown declaration `LeanVirtio.DoesNotExist`" in e for e in errs_unk_decl),
            errs_unk_decl,
        )

        # Negative: duplicate declaration fails R7.
        errs_dup_decl, _ = run_probe('declarations = ["LeanVirtio.ChainPolicy.oasis", "LeanVirtio.ChainPolicy.oasis"]\n')
        self.assertTrue(
            any("R7 (Ambiguity)" in e and "AMB-99" in e and "duplicate entries" in e for e in errs_dup_decl),
            errs_dup_decl,
        )

        # Negative: auto-generated / internal declaration fails R7.
        errs_auto_decl, _ = run_probe('declarations = ["LeanVirtio.SplitDesc.rec"]\n')
        self.assertTrue(
            any("R7 (Ambiguity)" in e and "AMB-99" in e and "internal/auto-generated" in e for e in errs_auto_decl),
            errs_auto_decl,
        )

        # Negative: malformed declarations fails R7.
        errs_bad_decl, _ = run_probe('declarations = "LeanVirtio.ChainPolicy.oasis"\n')
        self.assertTrue(
            any("R7 (Ambiguity)" in e and "AMB-99" in e and "must be a list of declaration names" in e for e in errs_bad_decl),
            errs_bad_decl,
        )

        # Negative: unknown flow ID in linked_flows fails R7.
        errs_unk_flow, _ = run_probe('linked_flows = ["split.flow.does_not_exist"]\n')
        self.assertTrue(
            any("R7 (Ambiguity)" in e and "AMB-99" in e and "unknown flow `split.flow.does_not_exist`" in e for e in errs_unk_flow),
            errs_unk_flow,
        )

        # Negative: duplicate flow ID in linked_flows fails R7.
        errs_dup_flow, _ = run_probe('linked_flows = ["split.flow.lifecycle", "split.flow.lifecycle"]\n')
        self.assertTrue(
            any("R7 (Ambiguity)" in e and "AMB-99" in e and "duplicate entries" in e for e in errs_dup_flow),
            errs_dup_flow,
        )

        # Negative: malformed linked_flows fails R7.
        errs_bad_flow, _ = run_probe('linked_flows = "split.flow.lifecycle"\n')
        self.assertTrue(
            any("R7 (Ambiguity)" in e and "AMB-99" in e and "must be a list of flow IDs" in e for e in errs_bad_flow),
            errs_bad_flow,
        )

    def test_r6_missing_oasis_issue_slug_fails_when_issues_dir_provided(self) -> None:
        req_txt = self.virtqueue_req_path.read_text(encoding="utf-8").replace(
            'oasis_issue_slug = "01-zero-length-descriptor-order"',
            'oasis_issue_slug = "99-does-not-exist"',
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_req_dir = _copy_requirements_dir(
                self.requirements_path, Path(tmp) / "requirements", virtqueue_text=req_txt
            )
            issues_dir = Path(tmp) / "oasis-issues"
            issues_dir.mkdir()
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_req_dir,
                export_path=self.export_path,
                oasis_issues_dir=issues_dir,
            )
            self.assertTrue(any("R6 (Issue)" in e and "99-does-not-exist" in e for e in errs), f"Expected R6 Issue failure, got {errs}")

    def test_r3_missing_or_overlapping_negative_witness_fails(self) -> None:
        base_txt = self.virtqueue_req_path.read_text(encoding="utf-8")
        # 1) Missing negative_witnesses (or both witnesses on a `must` clause) MUST fail R3
        missing_neg = base_txt.replace(
            'positive_witnesses = ["LeanVirtio.nonvacuity_T2_splitWF", "LeanVirtio.nonvacuity_T2_span_back_to_back_regions"]\n'
            'negative_witnesses = ["LeanVirtio.neg_split_layout_alignment_and_ram_conjuncts", "LeanVirtio.neg_split_layout_overlapping_rings"]\n',
            "",
            1,
        )
        self.assertNotEqual(base_txt, missing_neg)
        with tempfile.TemporaryDirectory() as tmp:
            mut_req_dir = _copy_requirements_dir(
                self.requirements_path, Path(tmp) / "requirements_missing_neg", virtqueue_text=missing_neg
            )
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_req_dir,
                export_path=self.export_path,
            )
            self.assertTrue(
                any("R3 (Witnesses)" in e and "split.layout.alignment_and_contiguity" in e and "negative_witnesses" in e for e in errs),
                f"Expected R3 missing negative_witnesses failure, got {errs}",
            )

        # 2) Overlapping positive_witnesses and negative_witnesses MUST fail R3
        overlap_txt = base_txt.replace(
            'negative_witnesses = ["LeanVirtio.neg_split_layout_size_exceeds_max"]',
            'negative_witnesses = ["LeanVirtio.nonvacuity_T2_splitWF"]',
            1,
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_req_dir = _copy_requirements_dir(
                self.requirements_path, Path(tmp) / "requirements_overlap", virtqueue_text=overlap_txt
            )
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_req_dir,
                export_path=self.export_path,
            )
            self.assertTrue(
                any("R3 (Witnesses)" in e and "overlapping" in e for e in errs),
                f"Expected R3 overlapping witness failure, got {errs}",
            )

        # 3) Unrelated theorem or non-theorem in negative_witnesses MUST fail R3
        unrelated_txt = base_txt.replace(
            'negative_witnesses = ["LeanVirtio.neg_split_layout_size_exceeds_max"]',
            'negative_witnesses = ["LeanVirtio.neg_packed_sg_exceeds_queue_size"]',
            1,
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_req_dir = _copy_requirements_dir(
                self.requirements_path, Path(tmp) / "requirements_unrelated", virtqueue_text=unrelated_txt
            )
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_req_dir,
                export_path=self.export_path,
            )
            self.assertTrue(
                any("R3 (Witnesses)" in e and "does not reference any symbol bound" in e for e in errs),
                f"Expected R3 unrelated witness failure, got {errs}",
            )

        # 4) Missing write_confinement_theorems on write-prohibition clause MUST fail R3
        missing_wc = base_txt.replace(
            'write_confinement_obligation = "device_writes_confined"\n',
            "",
            1,
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_req_dir = _copy_requirements_dir(
                self.requirements_path, Path(tmp) / "requirements_missing_wc", virtqueue_text=missing_wc
            )
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=mut_req_dir,
                export_path=self.export_path,
            )
            self.assertTrue(
                any("R3 (WriteConfinement)" in e for e in errs),
                f"Expected R3 WriteConfinement failure, got {errs}",
            )

    def test_r3_refinement_link_and_unbridged_def_fail(self) -> None:
        exp_orig = json.loads(self.export_path.read_text(encoding="utf-8"))

        # 1) A refinement theorem whose typeDeps do not mention both a `definition` and a `decision` symbol MUST fail R3 (RefinementLink)
        exp_unlink = copy.deepcopy(exp_orig)
        for d in exp_unlink["declarations"]:
            if d["name"] == "LeanVirtio.splitWF_iff_layoutOk":
                d["typeDeps"] = ["LeanVirtio.SplitQueueLayoutOk"]
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_unlink.json"
            mut_exp.write_text(json.dumps(exp_unlink), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(
                any("R3 (RefinementLink)" in e and "split.layout.max_queue_size" in e for e in errs),
                f"Expected R3 (RefinementLink) failure, got {errs}",
            )

        # 2) An island `definition`-tagged symbol unreferenced by any `refinement` theorem MUST fail R3 (UnbridgedDef)
        exp_island = copy.deepcopy(exp_orig)
        exp_island["oasisTags"].append(
            {
                "decl": "LeanVirtio.U16_MOD",
                "reqId": "split.layout.max_queue_size",
                "role": "definition",
            }
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_island.json"
            mut_exp.write_text(json.dumps(exp_island), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(
                any("R3 (UnbridgedDef)" in e and "LeanVirtio.U16_MOD" in e for e in errs),
                f"Expected R3 (UnbridgedDef) failure, got {errs}",
            )

    def test_r2_untagged_virtqueue_module_fails_while_rc11_exempt(self) -> None:
        exp_orig = json.loads(self.export_path.read_text(encoding="utf-8"))

        # 1) Untagged Virtqueue, Transport, and non-RC11 Memory modules MUST fail R2 (OASIS Purity)
        exp_bad = copy.deepcopy(exp_orig)
        exp_bad["modules"].extend(
            [
                "LeanVirtio.Virtqueue.UntaggedProbe",
                "LeanVirtio.Transport.UntaggedProbe",
                "LeanVirtio.Memory.UntaggedProbe",
            ]
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_r2_bad.json"
            mut_exp.write_text(json.dumps(exp_bad), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(
                any(
                    "R2 (OASIS Purity)" in e
                    and "LeanVirtio.Virtqueue.UntaggedProbe" in e
                    for e in errs
                ),
                f"Expected R2 failure for Virtqueue module, got {errs}",
            )
            self.assertTrue(
                any(
                    "R2 (OASIS Purity)" in e
                    and "LeanVirtio.Transport.UntaggedProbe" in e
                    for e in errs
                ),
                f"Expected R2 failure for Transport module, got {errs}",
            )
            self.assertTrue(
                any(
                    "R2 (OASIS Purity)" in e
                    and "LeanVirtio.Memory.UntaggedProbe" in e
                    for e in errs
                ),
                f"Expected R2 failure for non-RC11 Memory module, got {errs}",
            )

        # 2) Exact LeanVirtio.Memory.RC11(.<submod>) prefix, 2-component umbrella
        # `LeanVirtio.Transport`, and `LeanVirtio.Device(.<submod>)` are exempt from R2
        # (while tagged `LeanVirtio.Transport.Pci` satisfies R2); valid §5.4.6.2 citations
        # in Device docstrings pass R6, while bogus §-sections in Transport/Device docstrings
        # still fail R6.
        exp_ok = copy.deepcopy(exp_orig)
        exp_ok["modules"].extend(
            [
                "LeanVirtio.RC11",
                "LeanVirtio.RC11.Basic",
                "LeanVirtio.Spec.Transport",
                "LeanVirtio.Spec.Transport.Pci",
                "LeanVirtio.Spec.Device",
                "LeanVirtio.Spec.Device.Entropy.Protocol",
            ]
        )
        exp_ok["declarations"].append(
            {
                "name": "LeanVirtio.Device.Entropy.ValidSectionProbe",
                "kind": "def",
                "module": "LeanVirtio.Spec.Device.Entropy.Protocol",
                "docString": "Valid Entropy Device citations §5.4, §5.4.6.1, and §5.4.6.2.",
                "typeDeps": [],
                "valueDeps": [],
                "axioms": [],
                "hasSorry": False,
            }
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_r2_ok.json"
            mut_exp.write_text(json.dumps(exp_ok), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertEqual(errs, [], f"Expected zero errors for RC11/Transport/Device modules, got {errs}")

        exp_bad_sec = copy.deepcopy(exp_orig)
        exp_bad_sec["declarations"].extend(
            [
                {
                    "name": "LeanVirtio.Transport.BogusSectionProbe",
                    "kind": "def",
                    "module": "LeanVirtio.Spec.Transport.Pci",
                    "docString": "Bogus section citation §4.1.99.",
                    "typeDeps": [],
                    "valueDeps": [],
                    "axioms": [],
                    "hasSorry": False,
                },
                {
                    "name": "LeanVirtio.Device.Entropy.BogusSectionProbe",
                    "kind": "def",
                    "module": "LeanVirtio.Spec.Device.Entropy.Protocol",
                    "docString": "Bogus section citation §5.4.99.",
                    "typeDeps": [],
                    "valueDeps": [],
                    "axioms": [],
                    "hasSorry": False,
                },
            ]
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_r6_tr_bad.json"
            mut_exp.write_text(json.dumps(exp_bad_sec), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(
                any("R6 (Section)" in e and "§4.1.99" in e for e in errs),
                f"Expected R6 failure for bogus Transport section §4.1.99, got {errs}",
            )
            self.assertTrue(
                any("R6 (Section)" in e and "§5.4.99" in e for e in errs),
                f"Expected R6 failure for bogus Device section §5.4.99, got {errs}",
            )

    def test_r6_subparagraph_extraction_and_readme_validation(self) -> None:
        full_secs = check_trace._extract_oasis_full_sections(self.oasis_dir)
        # All 5 `transport-pci.tex` \subparagraph headings (including MSI-X normative blocks) must resolve.
        for expected_sec in (
            "§4.1.4.11.0.1",
            "§4.1.5.1.1.1",
            "§4.1.5.1.2.1",
            "§4.1.5.1.2.2",
            "§4.1.5.1.3.1",
        ):
            self.assertIn(expected_sec, full_secs)

        # Transport docstring citing a \subparagraph section passes R6.
        exp_ok = json.loads(self.export_path.read_text(encoding="utf-8"))
        exp_ok["declarations"].append(
            {
                "name": "LeanVirtio.Transport.SubparagraphSectionProbe",
                "kind": "def",
                "module": "LeanVirtio.Spec.Transport.Pci",
                "docString": "Valid MSI-X normative subparagraph citations §4.1.5.1.2.1 and §4.1.5.1.2.2.",
                "typeDeps": [],
                "valueDeps": [],
                "axioms": [],
                "hasSorry": False,
            }
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_subpara_ok.json"
            mut_exp.write_text(json.dumps(exp_ok), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertEqual(errs, [], f"Expected subparagraph citations to pass R6, got {errs}")

            # README R6 validates ALL OASIS sections (Virtqueue + Transport + \subparagraph), rejecting bogus ones.
            sent_doc = json.loads(self.sentences_path.read_text(encoding="utf-8"))
            vq_secs = {sec["label"] for sec in sent_doc["sections"]}
            all_secs = vq_secs | full_secs
            readme_ok = Path(tmp) / "README_ok.md"
            readme_ok.write_text(
                "Covers §2.7.1, §2.8.10, §4.1.4.3, §4.1.5.1.2.1, §4.1.5.1.2.2, §4.2.2, and §6.1.\n",
                encoding="utf-8",
            )
            ok_errs: list[str] = []
            check_trace._check_readme_section_refs(readme_ok, vq_secs, all_secs, ok_errs)
            self.assertEqual(ok_errs, [])

            readme_bad = Path(tmp) / "README_bad.md"
            readme_bad.write_text(
                "Bogus refs: §2.7.99, §4.1.99, §4.2.99, §9.9.\n",
                encoding="utf-8",
            )
            bad_errs: list[str] = []
            check_trace._check_readme_section_refs(readme_bad, vq_secs, all_secs, bad_errs)
            for bogus in ("§2.7.99", "§4.1.99", "§4.2.99", "§9.9"):
                self.assertTrue(
                    any(bogus in e for e in bad_errs),
                    f"Expected README R6 error for {bogus}, got {bad_errs}",
                )

    def test_r8_plural_lean_decls_vector_loading(self) -> None:
        errs, payload = check_trace.verify_all(
            lean_root=LEAN_VIRTIO_DIR,
            oasis_dir=self.oasis_dir,
            sentences_path=self.sentences_path,
            requirements_path=self.requirements_path,
            export_path=self.export_path,
        )
        self.assertEqual(errs, [])
        vectors = payload["vectors"]
        # Singular `lean_decl` Virtqueue suites remain intact.
        for vq_decl in (
            "LeanVirtio.virtqNeedEvent",
            "LeanVirtio.PackedIndex.advanceClosed",
            "LeanVirtio.packedShouldSendNotify",
            "LeanVirtio.consumerAccessTraceCheck",
        ):
            self.assertIn(vq_decl, vectors)
        # Plural `lean_decls` Transport suite (`tests/oracle/vectors/transport_fsm.json`, 51 vectors) is ingested for all 9 decls.
        tfsm = json.loads((LEAN_VIRTIO_DIR / "tests" / "oracle" / "vectors" / "transport_fsm.json").read_text(encoding="utf-8"))
        self.assertEqual(len(tfsm["lean_decls"]), 9)
        self.assertEqual(len(tfsm["vectors"]), 51)
        for decl in tfsm["lean_decls"]:
            self.assertIn(decl, vectors)
            suites = [s for s in vectors[decl] if s["suite"] == "transport_fsm"]
            self.assertEqual(len(suites), 1)
            self.assertEqual(len(suites[0]["vectors"]), 51)

        # Unit-test `_load_test_vectors` on synthetic singular, plural, dedup, unknown, and malformed inputs.
        by_name = {"LeanVirtio.A": {}, "LeanVirtio.B": {}}
        with tempfile.TemporaryDirectory() as tmp:
            troot = Path(tmp)
            vdir = troot / "vectors"
            vdir.mkdir()
            (vdir / "01_plural_dedup.json").write_text(
                json.dumps(
                    {
                        "suite": "multi",
                        "spec_section": "§4.1",
                        "lean_decl": "LeanVirtio.A",
                        "lean_decls": ["LeanVirtio.A", "LeanVirtio.B"],
                        "vectors": [{"id": "v1"}],
                    }
                ),
                encoding="utf-8",
            )
            (vdir / "02_unknown.json").write_text(
                json.dumps({"suite": "bad_decl", "lean_decls": ["LeanVirtio.Nope"], "vectors": []}),
                encoding="utf-8",
            )
            (vdir / "03_empty.json").write_text(
                json.dumps({"suite": "empty_list", "lean_decls": [], "vectors": []}),
                encoding="utf-8",
            )
            v_errs: list[str] = []
            loaded = check_trace._load_test_vectors(troot, by_name, v_errs)
            self.assertEqual(len(loaded["LeanVirtio.A"]), 1)
            self.assertEqual(len(loaded["LeanVirtio.B"]), 1)
            self.assertTrue(any("LeanVirtio.Nope" in e for e in v_errs), v_errs)
            self.assertTrue(any("`lean_decls` must be a non-empty list" in e for e in v_errs), v_errs)

    def test_r3b_transport_witness_polarity_and_generic_closure_types(self) -> None:
        exp = json.loads(self.export_path.read_text(encoding="utf-8"))
        by_name = {d["name"]: d for d in exp["declarations"]}

        # All Transport container structs in GENERIC_CLOSURE_TYPES must resolve to exported declarations.
        tr_generic = [nm for nm in check_trace.GENERIC_CLOSURE_TYPES if nm.startswith("LeanVirtio.Transport.")]
        self.assertGreaterEqual(len(tr_generic), 8)
        for nm in tr_generic:
            self.assertIn(nm, by_name, f"GENERIC_CLOSURE_TYPES entry `{nm}` missing from export.json")

        # Match the declared witness, not compiler auxiliaries such as neg_x._proof_1.
        transport = [nm for nm, d in by_name.items() if str(d.get("module", "")).startswith((
            "LeanVirtio.Proofs.Transport",
            "LeanVirtio.Proofs.Lifecycle",
            "LeanVirtio.Proofs.Witnesses.Transport",
        ))]
        tr_pos = sorted(nm for nm in transport if nm.rsplit(".", 1)[-1].startswith("pos_"))
        tr_neg = sorted(nm for nm in transport if nm.rsplit(".", 1)[-1].startswith("neg_"))
        for nm in tr_pos + tr_neg:
            self.assertTrue(by_name[nm].get("ppType"), f"Missing witness statement: {nm}")
        self.assertGreaterEqual(len(tr_pos), 10)
        self.assertGreaterEqual(len(tr_neg), 10)

        # True polarity passes with zero false positives.
        ok_errs: list[str] = []
        check_trace._check_witness_polarity("pci.probe", tr_pos, tr_neg, by_name, ok_errs)
        self.assertEqual(ok_errs, [], f"False polarity error on real Transport witnesses: {ok_errs}")

        # Every Transport negative witness placed in `positive_witnesses` MUST be rejected.
        for neg_w in tr_neg:
            bad_errs: list[str] = []
            check_trace._check_witness_polarity("pci.probe", [neg_w], [], by_name, bad_errs)
            self.assertTrue(
                any("R3 (WitnessPolarity)" in e and neg_w in e for e in bad_errs),
                f"Expected R3 (WitnessPolarity) when negative witness `{neg_w}` is placed in positive_witnesses",
            )

        # Positive-acceptance Transport witnesses placed in `negative_witnesses` MUST be rejected.
        for pos_w in (
            "LeanVirtio.Transport.pos_config_u64_snapshot_retry_recovery",
            "LeanVirtio.Transport.pos_mmio_probe_shm_selector_and_selective_w1c",
            "LeanVirtio.Transport.pos_pci_admin_vq_shared_doorbell_and_notify_combos",
        ):
            bad_errs = []
            check_trace._check_witness_polarity("pci.probe", [], [pos_w], by_name, bad_errs)
            self.assertTrue(
                any("R3 (WitnessPolarity)" in e and pos_w in e for e in bad_errs),
                f"Expected R3 (WitnessPolarity) when positive witness `{pos_w}` is placed in negative_witnesses",
            )

    def test_multi_domain_classification_counts_and_markdown_rendering(self) -> None:
        for dom in check_trace.VIRTQUEUE_DOMAINS:
            self.assertEqual(check_trace._classify_domain_and_layer(f"{dom}.foo.bar"), (dom, "virtqueue"))
            self.assertEqual(check_trace._classify_domain_and_layer(f"{dom}.flow.bar"), (dom, "virtqueue"))
        for dom in check_trace.TRANSPORT_DOMAINS:
            self.assertEqual(check_trace._classify_domain_and_layer(f"{dom}.foo.bar"), (dom, "transport"))
            self.assertEqual(check_trace._classify_domain_and_layer(f"{dom}.flow.bar"), (dom, "transport"))
        # Unknown prefixes fall back cleanly without ever being misclassified into `packed`.
        self.assertEqual(check_trace._classify_domain_and_layer("blk.req.capacity"), ("blk", "other"))
        self.assertEqual(check_trace._classify_domain_and_layer("bare_id"), ("other", "other"))

        errs, payload = check_trace.verify_all(
            lean_root=LEAN_VIRTIO_DIR,
            oasis_dir=self.oasis_dir,
            sentences_path=self.sentences_path,
            requirements_path=self.requirements_path,
            export_path=self.export_path,
        )
        self.assertEqual(errs, [])
        c = payload["counts"]
        self.assertGreater(c["locked_declarations_total"], 0)
        self.assertGreater(c["locked_trust_surface_total"], 0)
        self.assertGreater(c["bound_declarations_total"], 0)
        self.assertLessEqual(c["locked_declarations_total"], c["exported_declarations_total"])
        self.assertEqual(sum(c["requirements_by_domain"].values()), c["requirements_total"])
        self.assertEqual(sum(c["requirements_by_layer"].values()), c["requirements_total"])
        self.assertEqual(sum(c["flows_by_domain"].values()), c["flows_total"])
        self.assertEqual(sum(c["flows_by_layer"].values()), c["flows_total"])

        # Virtqueue-only Markdown output stays byte-identical to docs/clause_traceability.md.
        docs_md = LEAN_VIRTIO_DIR.parent / "docs" / "clause_traceability.md"
        if docs_md.is_file():
            self.assertEqual(check_trace.render_clause_traceability_markdown(payload), docs_md.read_text(encoding="utf-8"))

        # Multi-domain Virtqueue + Transport Markdown renders dynamic heading, domain breakdown, and Domain columns.
        multi_payload = copy.deepcopy(payload)
        multi_payload["oasis"]["files"]["transport-pci.tex"] = {"section": "4.1", "sha256": "a" * 64}
        sample_tr_req = copy.deepcopy(multi_payload["requirements"][0])
        sample_tr_req["id"] = "pci.common.queue_enable"
        sample_tr_req["domain"] = "pci"
        sample_tr_req["layer"] = "transport"
        sample_tr_req["primary_section"] = "§4.1.4.3"
        multi_payload["requirements"].append(sample_tr_req)
        md_multi = check_trace.render_clause_traceability_markdown(multi_payload)
        self.assertIn("# OASIS VIRTIO 1.4 Virtqueue & Transport Clause Traceability Matrix", md_multi)
        self.assertIn("`transport-pci.tex` (§4.1):", md_multi)
        self.assertIn("- **Domain Breakdown**:", md_multi)
        self.assertIn("| Requirement ID | Domain | Section |", md_multi)
        self.assertIn("| `pci.common.queue_enable` | `pci` | §4.1.4.3 |", md_multi)
        self.assertIn("| Flow ID | Domain | Sections |", md_multi)

    def test_r2_untagged_device_module_and_device_parity_fail_closed(self) -> None:
        """Rule R2 catches untagged LeanVirtio.Device.* modules and OASIS_PIN <-> DEVICE_DOMAINS drift."""
        exp_data = json.loads(self.export_path.read_text(encoding="utf-8"))
        exp_untagged = copy.deepcopy(exp_data)
        exp_untagged.setdefault("modules", []).append("LeanVirtio.Device.UntaggedProbe")
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_untagged_dev.json"
            mut_exp.write_text(json.dumps(exp_untagged), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(
                any("R2 (OASIS Purity)" in e and "LeanVirtio.Device.UntaggedProbe" in e for e in errs),
                f"Expected R2 (OASIS Purity) for untagged Device module, got: {errs}",
            )

        orig_dev_domains = check_trace.DEVICE_DOMAINS
        try:
            check_trace.DEVICE_DOMAINS = tuple(d for d in orig_dev_domains if d != "entropy")
            errs_drift, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=self.export_path,
            )
            self.assertTrue(
                any("R2 (DeviceParity)" in e for e in errs_drift),
                f"Expected R2 (DeviceParity) on DEVICE_DOMAINS drift, got: {errs_drift}",
            )
        finally:
            check_trace.DEVICE_DOMAINS = orig_dev_domains

    def test_r3_unbridged_decision_and_r4_no_feature_gate_smuggling(self) -> None:
        """An unrelated `decision` or `interpretation` tag is rejected by R3 and cannot smuggle R4 `feature_gate`."""
        full_secs = check_trace._extract_oasis_full_sections(self.oasis_dir)
        for sec in ("§1", "§7", "§7.2", "§7.2.1", "§7.3", "§7.4"):
            self.assertIn(sec, full_secs)

        exp_data = json.loads(self.export_path.read_text(encoding="utf-8"))
        exp_mut = copy.deepcopy(exp_data)
        by_name = {d["name"]: d for d in exp_mut["declarations"]}
        base_def = copy.deepcopy(by_name["LeanVirtio.Transport.isDeviceSuspended"])
        base_thm = copy.deepcopy(by_name["LeanVirtio.Transport.bridgedSuspendDrainReady_iff"])
        # 1. Add an unrelated `decision` declaration referencing `VIRTIO_F_SUSPEND` and bind
        #    it to `lifecycle.suspend.device_drain_before_suspended` via top-level `oasisTags`.
        # 2. Replace bridged roots of that requirement with a minimal def+ref that does NOT
        #    reach `VIRTIO_F_SUSPEND`, so ONLY the unbridged smuggler references it.
        smuggler = copy.deepcopy(base_def)
        smuggler.update(
            {
                "name": "LeanVirtio.Transport.unbridgedSmugglerDecision",
                "userName": "LeanVirtio.Transport.unbridgedSmugglerDecision",
                "typeDeps": [],
                "valueDeps": ["LeanVirtio.Transport.VIRTIO_F_SUSPEND"],
                "oasisTags": [
                    {"reqId": "lifecycle.suspend.device_drain_before_suspended", "role": "decision"}
                ],
                "conditionTags": [],
            }
        )
        dummy_def = copy.deepcopy(base_def)
        dummy_def.update(
            {
                "name": "LeanVirtio.Transport.dummyDrainDef",
                "userName": "LeanVirtio.Transport.dummyDrainDef",
                "typeDeps": [],
                "valueDeps": [],
                "oasisTags": [],
                "conditionTags": [],
            }
        )
        dummy_ref = copy.deepcopy(base_thm)
        dummy_ref.update(
            {
                "name": "LeanVirtio.Transport.dummyDrainRef",
                "userName": "LeanVirtio.Transport.dummyDrainRef",
                "typeDeps": ["LeanVirtio.Transport.dummyDrainDef"],
                "valueDeps": [],
                "oasisTags": [],
                "conditionTags": [],
            }
        )
        exp_mut["declarations"].extend([smuggler, dummy_def, dummy_ref])
        req_id = "lifecycle.suspend.device_drain_before_suspended"
        exp_mut["oasisTags"] = [
            t for t in exp_mut["oasisTags"] if not (t.get("reqId") == req_id and t.get("role") in {"definition", "decision", "refinement"})
        ]
        exp_mut["oasisTags"].extend(
            [
                {"role": "definition", "reqId": req_id, "decl": "LeanVirtio.Transport.dummyDrainDef"},
                {"role": "refinement", "reqId": req_id, "decl": "LeanVirtio.Transport.dummyDrainRef"},
                {"role": "decision", "reqId": req_id, "decl": "LeanVirtio.Transport.unbridgedSmugglerDecision"},
            ]
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp = Path(tmp) / "export_smuggle.json"
            mut_exp.write_text(json.dumps(exp_mut), encoding="utf-8")
            errs, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp,
            )
            self.assertTrue(
                any(
                    "R3 (UnbridgedDecision)" in e
                    and "LeanVirtio.Transport.unbridgedSmugglerDecision" in e
                    for e in errs
                ),
                f"Expected R3 (UnbridgedDecision) for smuggler decision, got: {errs}",
            )
            self.assertTrue(
                any("R4 (Conditions)" in e and req_id in e for e in errs),
                f"Expected R4 (Conditions) to reject feature_gate smuggling via unbridged decision, got: {errs}",
            )

        # Also verify: (a) a decision referencing `dummyDrainDef` via valueDeps without appearing
        # in any refinement theorem is STILL rejected by strict R3 (UnbridgedDecision), and
        # (b) an `interpretation` tag on a `formalized` requirement is rejected by R3 and cannot
        # smuggle `feature_gate` in R4.
        exp_mut2 = copy.deepcopy(exp_data)
        smuggler_ref_def = copy.deepcopy(base_def)
        smuggler_ref_def.update(
            {
                "name": "LeanVirtio.Transport.unprovenDecisionReferencingDef",
                "userName": "LeanVirtio.Transport.unprovenDecisionReferencingDef",
                "typeDeps": [],
                "valueDeps": ["LeanVirtio.Transport.dummyDrainDef", "LeanVirtio.Transport.VIRTIO_F_SUSPEND"],
                "oasisTags": [{"reqId": req_id, "role": "decision"}],
                "conditionTags": [],
            }
        )
        interp_smuggler = copy.deepcopy(base_def)
        interp_smuggler.update(
            {
                "name": "LeanVirtio.Transport.interpFeatureSmuggler",
                "userName": "LeanVirtio.Transport.interpFeatureSmuggler",
                "typeDeps": [],
                "valueDeps": ["LeanVirtio.Transport.VIRTIO_F_SUSPEND"],
                "oasisTags": [{"reqId": req_id, "role": "interpretation"}],
                "conditionTags": [],
            }
        )
        exp_mut2["declarations"].extend([smuggler_ref_def, interp_smuggler, dummy_def, dummy_ref])
        exp_mut2["oasisTags"] = [
            t
            for t in exp_mut2["oasisTags"]
            if not (t.get("reqId") == req_id and t.get("role") in {"definition", "decision", "refinement", "interpretation"})
        ]
        exp_mut2["oasisTags"].extend(
            [
                {"role": "definition", "reqId": req_id, "decl": "LeanVirtio.Transport.dummyDrainDef"},
                {"role": "refinement", "reqId": req_id, "decl": "LeanVirtio.Transport.dummyDrainRef"},
                {"role": "decision", "reqId": req_id, "decl": "LeanVirtio.Transport.unprovenDecisionReferencingDef"},
                {"role": "interpretation", "reqId": req_id, "decl": "LeanVirtio.Transport.interpFeatureSmuggler"},
            ]
        )
        with tempfile.TemporaryDirectory() as tmp:
            mut_exp2 = Path(tmp) / "export_smuggle2.json"
            mut_exp2.write_text(json.dumps(exp_mut2), encoding="utf-8")
            errs2, _ = check_trace.verify_all(
                lean_root=LEAN_VIRTIO_DIR,
                oasis_dir=self.oasis_dir,
                sentences_path=self.sentences_path,
                requirements_path=self.requirements_path,
                export_path=mut_exp2,
            )
            self.assertTrue(
                any(
                    "R3 (UnbridgedDecision)" in e
                    and "LeanVirtio.Transport.unprovenDecisionReferencingDef" in e
                    for e in errs2
                ),
                f"Expected strict R3 (UnbridgedDecision) even when valueDeps cites def, got: {errs2}",
            )
            self.assertTrue(
                any(
                    "R3 (Roles)" in e
                    and "must not carry" in e
                    and "LeanVirtio.Transport.interpFeatureSmuggler" in e
                    for e in errs2
                ),
                f"Expected R3 (Roles) rejecting disallowed interpretation on formalized req, got: {errs2}",
            )
            self.assertTrue(
                any("R4 (Conditions)" in e and req_id in e for e in errs2),
                f"Expected R4 (Conditions) to reject interpretation feature_gate smuggling, got: {errs2}",
            )

    def test_shared_required_sentence_counted_once_conservatively(self) -> None:
        errs, payload = check_trace.verify_all(
            lean_root=LEAN_VIRTIO_DIR, oasis_dir=self.oasis_dir,
            sentences_path=self.sentences_path, requirements_path=self.requirements_path,
            export_path=self.export_path,
        )
        self.assertEqual(errs, [])
        c = payload["counts"]
        sent_disp = c["required_sentences_by_disposition"]
        self.assertEqual(sum(sent_disp.values()), c["oasis_required_covered"])
        self.assertEqual(c["oasis_required_covered"], c["oasis_required_total"])
        reqs = {r["id"]: r for r in payload["requirements"]}
        for gid in (
            "split.desc.no_read_writable", "packed.desc.no_read_writable",
            "split.used.drv_should_ignore_beyond_len", "mmio.irq.used_bit_each_active_queue",
        ):
            self.assertEqual(reqs[gid]["disposition"], "gap")
        gap_sids = {
            s["id"] for r in payload["requirements"] if r["disposition"] == "gap"
            for s in r["sentences"] if s.get("required")
        }
        self.assertEqual(sent_disp["gap"], len(gap_sids))
        spurious = reqs["split.notify.drv_handle_spurious"]
        self.assertEqual(spurious["disposition"], "formalized")
        self.assertEqual(
            [decl["name"] for decl in spurious["roles"]["obligation"]],
            ["LeanVirtio.Strong.stepSplitCoupled_handles_spurious_notify"],
        )
        self.assertIn(
            "LeanVirtio.stepSplitCoupled",
            [decl["name"] for decl in spurious["roles"]["decision"]],
        )
        for rid, theorem in (
            ("packed.desc.dev_no_change_after_used", "device_no_change_after_used"),
            ("packed.desc.drv_observe_used_before_reuse", "driver_observes_used_before_reuse"),
            ("packed.desc.drv_no_change_after_avail", "driver_no_change_after_avail"),
            ("packed.sg.drv_head_avail_last", "driver_head_available_last"),
        ):
            req = reqs[rid]
            self.assertEqual(req["disposition"], "formalized")
            self.assertEqual(
                [decl["name"] for decl in req["roles"]["obligation"]],
                [f"LeanVirtio.PackedOwnership.{theorem}"],
            )
            self.assertIn(
                "LeanVirtio.PackedOwnership.step_simulates",
                [decl["name"] for decl in req["roles"]["refinement"] if decl["is_helper"]],
            )
        order = reqs["packed.ring.write_start_in_completion_order"]
        self.assertEqual(order["disposition"], "formalized")
        self.assertEqual(
            [decl["name"] for decl in order["roles"]["obligation"]],
            ["LeanVirtio.PackedOwnership.Completion.write_start_in_completion_order"],
        )
        required_gap_obligations = {
            ("content.tex:drv-device-suspend#b8d99226", "driver", "must"),
            ("transport-pci.tex:drv-common-configuration-structure-layout#d04b82ca", "driver", "must"),
            ("device-types/console/description.tex:drv-multiport-device-operation#7449596e", "driver", "should"),
        }
        gap_obligations = {
            (s["id"], r["actor"], r["modality"])
            for r in payload["requirements"] if r["disposition"] == "gap"
            for s in r["sentences"] if s.get("required")
        }
        self.assertTrue(
            required_gap_obligations <= gap_obligations,
            f"Missing gap obligations: {sorted(required_gap_obligations - gap_obligations)}",
        )
        for rid, predicate in (
            ("console.multiport.driver_sends_device_ready", "SendsDeviceReady"),
            ("console.multiport.console_port_open_on_receipt", "OpensConsolePortOnReceipt"),
        ):
            req = reqs[rid]
            self.assertEqual((req["actor"], req["modality"], req["disposition"]), ("driver", "must", "formalized"))
            self.assertEqual(reqs[f"{rid}_exec"]["disposition"], "gap")
            self.assertIn((req["sentences"][0]["id"], "driver", "must"), gap_obligations)
            self.assertEqual(
                [a["decl"] for a in req["alignment"] if a.get("oasis_span")],
                [f"LeanVirtio.Device.ConsoleMultiportDriver.{predicate}"],
            )
            self.assertFalse(req["roles"].get("obligation"))
        dev_ready = reqs["console.multiport.driver_device_ready"]
        self.assertEqual(
            (dev_ready["actor"], dev_ready["modality"], dev_ready["disposition"]),
            ("invariant", "descriptive", "formalized"),
        )
        self.assertFalse(dev_ready["roles"].get("obligation"))
        self.assertFalse(any(
            a.get("oasis_span") == "SHOULD ignore this data"
            for a in reqs["split.used.drv_ignore_beyond_len"]["alignment"]
        ))
        flags = reqs["split.notify.drv_used_ring_flags_init"]
        self.assertEqual((flags["actor"], flags["modality"], flags["disposition"]), ("driver", "must", "formalized"))
        self.assertEqual([d["name"] for d in flags["roles"]["definition"]], ["LeanVirtio.DriverWorld.init"])
        self.assertEqual(
            [d["name"] for d in flags["roles"]["obligation"]], ["LeanVirtio.DriverWorld.init_usedFlags"]
        )
        irq_sid = reqs["mmio.irq.used_bit_each_active_queue"]["sentences"][0]["id"]
        status_sids = [s["id"] for s in reqs["mmio.irq.status_ack_and_reset_clear"]["sentences"]]
        self.assertNotIn(irq_sid, status_sids)

    def test_r3_gap_masking_requires_exact_actor_and_modality(self) -> None:
        """A `gap` on another actor or modality must not mask a missing obligation."""
        target_rid = "console.multiport.driver_sends_device_ready"
        peer_rid = "console.multiport.driver_sends_device_ready_exec"
        sid = "device-types/console/description.tex:drv-multiport-device-operation#a73ab2d9"
        expected_err = f"R3 (Roles): `{target_rid}` lacks a public obligation for ['{sid}']"
        base_console = (self.requirements_path / "device_console.toml").read_text(encoding="utf-8")
        head, sep, tail = base_console.partition(f'id = "{peer_rid}"\n')
        self.assertTrue(sep)
        for field, old, new in (("actor", "driver", "device"), ("modality", "must", "must_not")):
            old_line = f'{field} = "{old}"\n'
            self.assertIn(old_line, tail)
            mut_console = head + sep + tail.replace(old_line, f'{field} = "{new}"\n', 1)
            with tempfile.TemporaryDirectory() as tmp:
                mut_req_dir = _copy_requirements_dir(
                    self.requirements_path,
                    Path(tmp) / "requirements",
                    extra_files={"device_console.toml": mut_console},
                )
                errs, _ = check_trace.verify_all(
                    lean_root=LEAN_VIRTIO_DIR,
                    oasis_dir=self.oasis_dir,
                    sentences_path=self.sentences_path,
                    requirements_path=mut_req_dir,
                    export_path=self.export_path,
                )
                self.assertIn(expected_err, errs)


if __name__ == "__main__":
    unittest.main()
