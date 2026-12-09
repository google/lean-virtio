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

"""Unit and integration tests for `trace/tools/device_spec_mutation.py`.

Validates:
  1. Synthetic fail-closed tests for all Family 4 Static Hygiene checks `(a)`-`(e)`
     on Lean 4 `module`-system files:
       - dead helpers, dead `inductive`/`structure` types, and duplicate core/transport shadowing;
       - undocumented `_` wildcard pattern binders and unused `_param` headers;
       - positive/negative witness polarity, `False ->` vacuity, uninhabited transitions,
         tautological `Prop` delegation, and forbidden `bv_decide` / `native_decide`;
       - dual-polarity coverage across all 12 OASIS §6 reserved bits, PCI/MMIO transports,
         Split/Packed rings, and Entropy fill/fault modes;
       - `module` declaration enforcement and top-level import hygiene.
  2. Error-to-declaration mapping for `S*` (conjunct drops) vs `P*` (paired `Bool + Prop`
     symmetric relaxations preserving `*_iff` while failing downstream consequence theorems).
  3. Live `LeanVirtio/Device/` hygiene (including `kernel_export=True`), mutant anchor
     coverage across `S*`, `P*`, and `M*`, and representative out-of-tree `/tmp` mutant kills.
"""

from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

TESTS_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TESTS_DIR.parents[1]
SPEC_DIR = LEAN_VIRTIO_DIR
TOOLS_DIR = LEAN_VIRTIO_DIR / "tools" / "mutation"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import device_spec_mutation as dsm_tool  # noqa: E402

GOOGLE_HEADER = """/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
"""


def _populate_clean_synthetic_device_tree(root: Path) -> None:
    """Create a minimal synthetic Lean 4 `module` `LeanVirtio/Device/**` tree satisfying all hygiene rules."""
    ddir = root / "LeanVirtio" / "Device"
    pdir = ddir / "Proofs"
    pdir.mkdir(parents=True, exist_ok=True)

    _legacy_specs = ("Common", "Entropy", "Console", "Bridged", "EntropyBridged", "ConsoleBridged")
    _legacy_proofs = ("Common", "Entropy", "Console", "Bridged", "EntropyBridged", "ConsoleBridged", "Witnesses", "ConsoleWitnesses")
    (root / "LeanVirtio" / "Device.lean").write_text(
        GOOGLE_HEADER
        + "\nmodule\n\n"
        + "\n".join(f"public import LeanVirtio.Device.{m}" for m in _legacy_specs)
        + "\n",
        encoding="utf-8",
    )
    (ddir / "Proofs.lean").write_text(
        GOOGLE_HEADER
        + "\nmodule\n\n"
        + "\n".join(f"public import LeanVirtio.Device.Proofs.{m}" for m in _legacy_proofs)
        + "\n",
        encoding="utf-8",
    )

    reserved_lines = " |||\n    ".join(
        f"featureBit {name}" for name, _ in dsm_tool.OASIS_RESERVED_FEATURE_BITS
    )
    (ddir / "Common.lean").write_text(
        GOOGLE_HEADER
        + f"""
module

public import LeanVirtio.Core.Basic

@[expose] public section

namespace LeanVirtio.Device

def transportReservedFeaturesMask : Nat :=
  {reserved_lines}

def checkCommonRule (x : Nat) : Bool :=
  decide (x > 0) && decide (transportReservedFeaturesMask > 0)

def CommonRuleOk (x : Nat) : Prop :=
  x > 0

def execCommonDemo : Option Nat → Bool
  | some v => checkCommonRule v
  -- §5: absent optional input is ignored as a no-op.
  | none => false

end LeanVirtio.Device
""",
        encoding="utf-8",
    )

    for mod in ("Entropy", "Console", "Bridged", "EntropyBridged", "ConsoleBridged"):
        fn_check = f"check{mod}Rule"
        fn_prop = f"{mod}RuleOk"
        fn_step = f"step{mod}Demo"
        prop_block = (
            f"\ndef {fn_prop} (x : Nat) : Prop :=\n  x > 0\n"
            if mod in ("Entropy", "Console")
            else ""
        )
        (ddir / f"{mod}.lean").write_text(
            GOOGLE_HEADER
            + f"""
module

public import LeanVirtio.Device.Common

@[expose] public section

namespace LeanVirtio.Device

def {fn_check} (x : Nat) : Bool :=
  decide (x > 0)
{prop_block}
def {fn_step} : Option Nat → Bool
  | some v => {fn_check} v
  -- §5.4: absent optional input is ignored as a no-op.
  | none => false

end LeanVirtio.Device
""",
            encoding="utf-8",
        )

    for mod in ("Common", "Entropy", "Console"):
        fn_check = f"check{mod}Rule"
        fn_prop = f"{mod}RuleOk"
        fn_step = "execCommonDemo" if mod == "Common" else f"step{mod}Demo"
        (pdir / f"{mod}.lean").write_text(
            GOOGLE_HEADER
            + f"""
module

public import LeanVirtio.Device.{mod}

public section

namespace LeanVirtio.Device

theorem {fn_check}_iff (x : Nat) :
    {fn_check} x = true ↔ {fn_prop} x := by
  simp [{fn_check}, {fn_prop}]

theorem {fn_step}_some_implies_pos (x : Nat)
    (h : {fn_step} (some x) = true) : x ≥ 1 := by
  omega

end LeanVirtio.Device
""",
            encoding="utf-8",
        )

    for mod in ("Bridged", "EntropyBridged", "ConsoleBridged"):
        fn_check = f"check{mod}Rule"
        fn_step = f"step{mod}Demo"
        (pdir / f"{mod}.lean").write_text(
            GOOGLE_HEADER
            + f"""
module

public import LeanVirtio.Device.{mod}

public section

namespace LeanVirtio.Device

theorem {fn_step}_some_implies_pos (x : Nat)
    (h : {fn_step} (some x) = true) : x ≥ 1 := by
  omega

theorem {fn_check}_zero_false : {fn_check} 0 = false := by
  decide

end LeanVirtio.Device
""",
            encoding="utf-8",
        )

    (pdir / "Witnesses.lean").write_text(
        GOOGLE_HEADER
        + """
module

public import LeanVirtio.Device.Proofs.Common
public import LeanVirtio.Device.Proofs.Entropy
public import LeanVirtio.Device.Proofs.Bridged
public import LeanVirtio.Device.Proofs.EntropyBridged

public section

namespace LeanVirtio.Device.Witnesses

theorem pos_device_pci_mmio_split_packed_ok :
    let _pciTag := (stepEntropyPci, popSplit, completedSplit, maxChunk, some 4)
    let _mmioTag := (stepEntropyMmio, popPacked, completedPacked)
    let _feats := (VIRTIO_F_VERSION_1, VIRTIO_F_RING_PACKED, VIRTIO_F_IN_ORDER, VIRTIO_F_RING_RESET, VIRTIO_F_SR_IOV, VIRTIO_F_INDIRECT_DESC, VIRTIO_F_ADMIN_VQ, VIRTIO_F_NOTIF_CONFIG_DATA, VIRTIO_F_NOTIFICATION_DATA, VIRTIO_F_SUSPEND)
    execCommonDemo (some 1) = true ∧
    stepEntropyDemo (some 1) = true ∧
    stepBridgedDemo (some 1) = true ∧
    stepEntropyBridgedDemo (some 1) = true := by
  decide

theorem neg_device_pci_mmio_split_packed_rejected :
    let _pciTag := (stepEntropyPci, popSplit, forbiddenReadableBuffers, zeroWritableCapacity)
    let _mmioTag := (stepEntropyMmio, popPacked, emptyEntropySource)
    let _feats := (VIRTIO_F_VERSION_1, VIRTIO_F_RING_PACKED, VIRTIO_F_IN_ORDER, VIRTIO_F_RING_RESET, VIRTIO_F_SR_IOV, VIRTIO_F_ADMIN_VQ, VIRTIO_F_NOTIF_CONFIG_DATA, VIRTIO_F_NOTIFICATION_DATA, VIRTIO_F_SUSPEND)
    checkCommonRule 0 = false ∧
    checkEntropyRule 0 = false ∧
    checkBridgedRule 0 = false ∧
    checkEntropyBridgedRule 0 = false := by
  decide

end LeanVirtio.Device.Witnesses
""",
        encoding="utf-8",
    )

    (pdir / "ConsoleWitnesses.lean").write_text(
        GOOGLE_HEADER
        + """
module

public import LeanVirtio.Device.Proofs.Console
public import LeanVirtio.Device.Proofs.ConsoleBridged

public section

namespace LeanVirtio.Device.Witnesses

theorem pos_console_demo_ok :
    stepConsoleDemo (some 1) = true ∧
    stepConsoleBridgedDemo (some 1) = true := by
  decide

theorem neg_console_demo_rejected :
    checkConsoleRule 0 = false ∧
    checkConsoleBridgedRule 0 = false := by
  decide

end LeanVirtio.Device.Witnesses
""",
        encoding="utf-8",
    )


class TestDeviceHygieneScannerSelfTests(unittest.TestCase):
    def test_clean_synthetic_tree_passes_all_hygiene_checks(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_dmut_self_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_device_tree(root)
            report = dsm_tool.audit_device_hygiene(
                root, use_kernel_export=False, check_repo_gates=False
            )
            self.assertTrue(report["clean"], f"Unexpected hygiene errors: {report['errors']}")

    def test_family4a_catches_dead_helper_dead_inductive_and_core_shadowing(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_dmut_dead_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_device_tree(root)
            ent = root / "LeanVirtio" / "Device" / "Entropy.lean"
            ent.write_text(
                ent.read_text(encoding="utf-8").replace(
                    "end LeanVirtio.Device",
                    "inductive DeadEntropyScratch where\n  | unused (x : Nat)\n"
                    "def initDeadEntropyScratch (x : Nat) : DeadEntropyScratch := .unused x\n"
                    "def featureBit (n : Nat) : Nat := 1 <<< n\n"
                    "end LeanVirtio.Device",
                ),
                encoding="utf-8",
            )
            errs, meta = dsm_tool.check_dead_and_duplicate_helpers(root)
            joined = "\n".join(errs)
            self.assertIn("DeadHelper", joined)
            self.assertIn("initDeadEntropyScratch", joined)
            self.assertIn("DeadTypeDecl", joined)
            self.assertIn("DeadEntropyScratch", joined)
            self.assertIn("DuplicateCoreHelper", joined)
            self.assertTrue(meta["dead_helpers"])
            self.assertTrue(meta["dead_types"])

    def test_family4b_catches_undocumented_wildcard_binders(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_dmut_wild_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_device_tree(root)
            brg = root / "LeanVirtio" / "Device" / "Bridged.lean"
            brg.write_text(
                brg.read_text(encoding="utf-8").replace(
                    "end LeanVirtio.Device",
                    "def badDeviceMatch (_unused : Nat) : Option (Nat × Bool) → Bool\n"
                    "  | some (q, _) => q == 0\n"
                    "  | none => false\n"
                    "end LeanVirtio.Device",
                ),
                encoding="utf-8",
            )
            errs, meta = dsm_tool.check_wildcard_binders(root)
            self.assertTrue(any("UndocumentedWildcardArm" in e for e in errs), errs)
            self.assertTrue(any("UndocumentedWildcardParam" in e for e in errs), errs)
            self.assertEqual(len(meta["undocumented_wildcards"]), 2)

    def test_family4c_catches_vacuity_polarity_tautology_uninhabited_and_bv_decide(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_dmut_vac_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_device_tree(root)
            ent_spec = root / "LeanVirtio" / "Device" / "Entropy.lean"
            ent_spec.write_text(
                ent_spec.read_text(encoding="utf-8").replace(
                    "end LeanVirtio.Device",
                    "def stepEntropyNeverTested (x : Nat) : Bool := x == 99\n"
                    "def LazyDelegatedEntropyRel (x : Nat) (r : Bool) : Prop :=\n"
                    "  stepEntropyNeverTested x = r\n"
                    "end LeanVirtio.Device",
                ),
                encoding="utf-8",
            )
            ent_proof = root / "LeanVirtio" / "Device" / "Proofs" / "Entropy.lean"
            ent_proof.write_text(
                ent_proof.read_text(encoding="utf-8").replace(
                    "end LeanVirtio.Device",
                    "theorem vacuous_entropy_thm (h : False) : stepEntropyNeverTested 0 = true := False.elim h\n"
                    "theorem neg_entropy_bundled_bad : checkEntropyRule 1 = true ∧ checkEntropyRule 0 = false := by decide\n"
                    "theorem bv_leak : true = true := by bv_decide\n"
                    "end LeanVirtio.Device",
                ),
                encoding="utf-8",
            )
            errs, _ = dsm_tool.check_witnesses_and_vacuity(root)
            joined = "\n".join(errs)
            self.assertIn("VacuousFalsePremise", joined)
            self.assertIn("NegativeWitnessPolarity", joined)
            self.assertIn("UninhabitedTransitionPrecondition", joined)
            self.assertIn("TautologicalPropDelegation", joined)
            self.assertIn("ForbiddenToken (bv_decide)", joined)

    def test_family4d_catches_missing_polarity_axes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_dmut_pol_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_device_tree(root)
            wproof = root / "LeanVirtio" / "Device" / "Proofs" / "Witnesses.lean"
            wproof.write_text(
                wproof.read_text(encoding="utf-8")
                .replace("popPacked", "popOther")
                .replace("VIRTIO_F_RING_PACKED", "VIRTIO_F_OTHER"),
                encoding="utf-8",
            )
            errs, meta = dsm_tool.check_device_polarity_coverage(root)
            self.assertIn("ring:packed:neg", meta["polarity_gaps"])
            self.assertTrue(any("ring:packed:neg" in e for e in errs))

    def test_family4e_catches_missing_module_and_passes_live_repo(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_dmut_mod_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_device_tree(root)
            com = root / "LeanVirtio" / "Device" / "Common.lean"
            com.write_text(com.read_text(encoding="utf-8").replace("\nmodule\n", "\n"), encoding="utf-8")
            errs, _ = dsm_tool.check_split_and_overlay_compat(root)
            self.assertTrue(any("MissingModuleKeyword" in e for e in errs), errs)

        live_errs, meta = dsm_tool.check_split_and_overlay_compat(LEAN_VIRTIO_DIR)
        self.assertEqual(live_errs, [], "Live repo header/module/import errors:\n" + "\n".join(live_errs))
        self.assertIn("lean_header_module_and_import_shape", meta["compat_checks_run"])

    def test_error_classifier_separates_non_thm_iff_and_consequence_kills(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_dmut_errcls_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_device_tree(root)
            proof_spans = {
                d.name: d
                for d in dsm_tool.extract_lean_declarations(root, "LeanVirtio/Device/Proofs/Entropy.lean")
            }
            spec_spans = {
                d.name: d
                for d in dsm_tool.extract_lean_declarations(root, "LeanVirtio/Device/Entropy.lean")
            }
            ln_conseq = proof_spans["stepEntropyDemo_some_implies_pos"].line_start + 1
            ln_iff = proof_spans["checkEntropyRule_iff"].line_start + 1
            ln_def = spec_spans["checkEntropyRule"].line_start + 1

            out_conseq = f"error: LeanVirtio/Device/Proofs/Entropy.lean:{ln_conseq}:2: omega could not prove the goal\n"
            c1 = dsm_tool._classify_lean_errors(root, out_conseq)
            self.assertEqual(c1["broken_non_theorems"], [])
            self.assertEqual(c1["broken_iff_theorems"], [])
            self.assertEqual(
                c1["killing_consequence_theorems"],
                ["LeanVirtio/Device/Proofs/Entropy.lean:stepEntropyDemo_some_implies_pos"],
            )

            out_iff = f"LeanVirtio/Device/Proofs/Entropy.lean:{ln_iff}:2: error: simp made no progress\n"
            c2 = dsm_tool._classify_lean_errors(root, out_iff)
            self.assertEqual(
                c2["broken_iff_theorems"],
                ["LeanVirtio/Device/Proofs/Entropy.lean:checkEntropyRule_iff"],
            )

            out_def = f"LeanVirtio/Device/Entropy.lean:{ln_def}:2: error: unknown identifier 'typo'\n"
            c3 = dsm_tool._classify_lean_errors(root, out_def)
            self.assertEqual(
                c3["broken_non_theorems"],
                ["LeanVirtio/Device/Entropy.lean:checkEntropyRule(def)"],
            )


class TestLiveDeviceMutationAndHygiene(unittest.TestCase):
    def test_live_mutant_catalog_applies_cleanly(self) -> None:
        count = dsm_tool.validate_all_mutants_apply(LEAN_VIRTIO_DIR, dsm_tool.MUTANTS)
        self.assertGreaterEqual(count, 90, f"Expected >= 90 Device mutants, got {count}")
        cats = {m.category for m in dsm_tool.MUTANTS}
        self.assertEqual(cats, {"conjunct_drop", "paired_clause", "oracle_scenario"})
        self.assertGreaterEqual(
            sum(1 for m in dsm_tool.MUTANTS if m.category == "conjunct_drop"), 45
        )
        self.assertGreaterEqual(
            sum(1 for m in dsm_tool.MUTANTS if m.category == "paired_clause"), 20
        )
        self.assertGreaterEqual(
            sum(1 for m in dsm_tool.MUTANTS if m.category == "oracle_scenario"), 20
        )
        covered_mods = {m.target_module for m in dsm_tool.MUTANTS}
        covered_paths = {ed.rel_path for m in dsm_tool.MUTANTS for ed in m.edits}
        expected_paths = {"LeanVirtio/" + mod.replace(".", "/") + ".lean" for mod in dsm_tool.EXPECTED_SPEC_MODULES}
        self.assertTrue(
            expected_paths.issubset(covered_paths),
            f"Missing spec modules in catalog: {expected_paths - covered_paths}",
        )
        self.assertIn("OracleEval", covered_mods)
        for m in dsm_tool.MUTANTS:
            self.assertFalse(m.algebraically_redundant, f"{m.mutant_id} marked algebraically redundant")
            if m.category == "oracle_scenario":
                self.assertTrue(m.executable_oracle)
                self.assertIsNotNone(m.expected_scenario_tag)

    def test_live_device_hygiene_and_kernel_export(self) -> None:
        hygiene = dsm_tool.audit_device_hygiene(LEAN_VIRTIO_DIR)
        self.assertTrue(
            hygiene["clean"],
            "Device hygiene violations:\n" + "\n".join(hygiene["errors"]),
        )
        self.assertTrue(hygiene["kernel_export_loaded"], "Expected trace_export kernel audit to run")

    def test_live_representative_mutant_kills(self) -> None:
        oracle_bin = LEAN_VIRTIO_DIR / ".lake" / "build" / "bin" / "lean_virtio_oracle"
        if not oracle_bin.is_file():
            self.skipTest("Compiled lean_virtio_oracle binary not present")

        sample_ids = [
            # Family 1 (S*): single-conjunct drops across Common, Entropy, Bridged, EntropyBridged, Console
            "S04_COM_PROFILE_OFFERED_DROP_VERSION1",
            "S23_ENT_DRV_REQ_ALLOW_READABLE",
            "S40_BRG_PCI_STEP_DROP_ZERO_CFG_GUARD",
            "S48_EBRG_PCI_EFILL_DROP_U16_OVERFLOW",
            "S59_CON_PORT_NAME_DROP_PORT_READY",
            # Family 2 (P*): paired Bool+Prop relaxations preserving *_iff, killed by consequence thms/witnesses
            "P04_PAIR_TRANS_RESERVED_ALLOW_DEV_BIT_0",
            "P15_PAIR_PCICFG_DROP_SPLIT_POW2",
            "P22_PAIR_ENT_BATCH_SKIP_ALLOW_PARTIAL",
            "P30_PAIR_CON_PORT_NAME_DROP_PORT_READY",
            # Family 3 (M*): real Lean executable oracle scenario kills (unmasked 1-to-1)
            "M02_ORACLE_ENT_ALLOW_DEV_BIT_0",
            "M13_ORACLE_TRACE_PCI_ALLOW_EMPTY_UC",
            "M16_ORACLE_TRACE_MMIO_ALLOW_DEV_FEAT_FOK",
            "M22_ORACLE_EVAL_DROP_EXEC_RANGE_CAP",
            "M28_ORACLE_CON_ALLOW_PORT_NAME_BEFORE_PORT_READY",
        ]
        rep = dsm_tool.run_mutation_suite(mutant_ids=sample_ids, workers=4, lean_root=LEAN_VIRTIO_DIR)
        self.assertTrue(rep["all_passed"], f"Representative Device mutants failed: {rep}")


if __name__ == "__main__":
    unittest.main()
