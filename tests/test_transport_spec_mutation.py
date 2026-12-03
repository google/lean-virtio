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

"""Unit and integration tests for `trace/tools/transport_spec_mutation.py`.

Validates:
  1. Synthetic fail-closed tests for all Family 4 Static Hygiene checks `(a)`-`(e)`
     on Lean 4 `module`-system files:
       - dead helpers, dead `inductive`/`structure` types (e.g. dead `ActiveQueueRuntime`),
         and duplicate core helper shadowing;
       - undocumented `_` wildcard pattern binders and unused `_param` headers;
       - positive/negative witness polarity, `False ->` vacuity, uninhabited transitions,
         tautological `Prop` delegation, and forbidden `bv_decide` / `native_decide`;
       - all 12 OASIS §6 reserved feature bits in both `true` and `false` polarities;
       - `module` declaration enforcement, split-readiness, and snapshot `module` overlay compat.
  2. Error-to-declaration mapping for `S*` (conjunct drops) vs `P*` (paired `Bool + Prop`
     symmetric relaxations preserving `*_iff` while failing downstream consequence theorems).
  3. Live `LeanVirtio/Transport/` hygiene (including `kernel_export=True`), mutant anchor
     coverage across `S*`, `P*`, and `M*`, and representative out-of-tree `/tmp` mutant kills.
"""

from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

TESTS_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TESTS_DIR.parent
SPEC_DIR = LEAN_VIRTIO_DIR / "spec"
TRACE_DIR = LEAN_VIRTIO_DIR / "trace"
TOOLS_DIR = TRACE_DIR / "tools"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import transport_spec_mutation as tsm_tool  # noqa: E402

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


def _populate_clean_synthetic_transport_tree(root: Path) -> None:
    """Create a minimal synthetic Lean 4 `module` `LeanVirtio/Transport/**` tree satisfying all hygiene rules."""
    tdir = root / "LeanVirtio" / "Transport"
    pdir = tdir / "Proofs"
    pdir.mkdir(parents=True, exist_ok=True)

    (root / "LeanVirtio" / "Transport.lean").write_text(
        GOOGLE_HEADER
        + "\nmodule\n\n"
        + "\n".join(f"public import LeanVirtio.Transport.{m}" for m in tsm_tool.EXPECTED_SPEC_MODULES)
        + "\n",
        encoding="utf-8",
    )
    (tdir / "Proofs.lean").write_text(
        GOOGLE_HEADER
        + "\nmodule\n\n"
        + "\n".join(f"public import LeanVirtio.Transport.Proofs.{m}" for m in tsm_tool.EXPECTED_PROOF_MODULES)
        + "\n",
        encoding="utf-8",
    )

    feat_consts = "\n".join(
        f"def {name} : Nat := {bit}" for name, bit, _ in tsm_tool.OASIS_RESERVED_FEATURE_CONCEPTS
    )
    (tdir / "Lifecycle.lean").write_text(
        GOOGLE_HEADER
        + f"""
module

public import LeanVirtio.Core.Basic

@[expose] public section

namespace LeanVirtio.Transport

{feat_consts}

def featureBit (idx : Nat) : Nat := 1 <<< idx

def hasFeatureBit (mask idx : Nat) : Bool := (mask &&& featureBit idx) != 0

def checkLifecycleRule (x : Nat) : Bool :=
  decide (x > 0) && hasFeatureBit (featureBit VIRTIO_F_VERSION_1) VIRTIO_F_VERSION_1

def LifecycleRuleOk (x : Nat) : Prop :=
  x > 0

def stepLifecycleDemo : Option Nat → Bool
  | some v => checkLifecycleRule v
  -- §2.1: absent optional input is ignored as a no-op.
  | none => false

end LeanVirtio.Transport
""",
        encoding="utf-8",
    )

    for mod in ("ConfigSpace", "Bridge", "Pci", "Mmio", "BridgedRuntime"):
        fn_check = f"check{mod}Rule"
        fn_prop = f"{mod}RuleOk"
        fn_step = f"step{mod}Demo"
        (tdir / f"{mod}.lean").write_text(
            GOOGLE_HEADER
            + f"""
module

public import LeanVirtio.Transport.Lifecycle

@[expose] public section

namespace LeanVirtio.Transport

def {fn_check} (x : Nat) : Bool :=
  decide (x > 0)

def {fn_prop} (x : Nat) : Prop :=
  x > 0

def {fn_step} : Option Nat → Bool
  | some v => {fn_check} v
  -- §2.1: absent optional input is ignored as a no-op.
  | none => false

end LeanVirtio.Transport
""",
            encoding="utf-8",
        )

    # Declarative proof modules: Lifecycle, Pci, Mmio, Bridge
    for mod in ("Lifecycle", "Pci", "Mmio"):
        fn_check = f"check{mod}Rule"
        fn_prop = f"{mod}RuleOk"
        fn_step = f"step{mod}Demo"
        (pdir / f"{mod}.lean").write_text(
            GOOGLE_HEADER
            + f"""
module

public import LeanVirtio.Transport.{mod}

public section

namespace LeanVirtio.Transport

theorem {fn_check}_iff (x : Nat) :
    {fn_check} x = true ↔ {fn_prop} x := by
  simp [{fn_check}, {fn_prop}]

theorem {fn_step}_some_implies_pos (x : Nat)
    (h : {fn_step} (some x) = true) : x ≥ 1 := by
  omega

end LeanVirtio.Transport
""",
            encoding="utf-8",
        )

    (pdir / "Bridge.lean").write_text(
        GOOGLE_HEADER
        + """
module

public import LeanVirtio.Transport.Bridge
public import LeanVirtio.Transport.BridgedRuntime

public section

namespace LeanVirtio.Transport

theorem checkBridgedRuntimeRule_iff (x : Nat) :
    checkBridgedRuntimeRule x = true ↔ BridgedRuntimeRuleOk x := by
  simp [checkBridgedRuntimeRule, BridgedRuntimeRuleOk]

theorem checkBridgeRule_iff (x : Nat) :
    checkBridgeRule x = true ↔ BridgeRuleOk x := by
  simp [checkBridgeRule, BridgeRuleOk]

theorem stepBridgedRuntimeDemo_some_implies_pos (x : Nat)
    (h : stepBridgedRuntimeDemo (some x) = true) : x ≥ 1 := by
  omega

theorem pos_bridge_demo_accepts_one :
    stepBridgeDemo (some 1) = true ∧ stepBridgedRuntimeDemo (some 1) = true := by
  decide

theorem neg_bridge_demo_rejects_zero :
    checkBridgeRule 0 = false ∧ checkBridgedRuntimeRule 0 = false := by
  decide

end LeanVirtio.Transport
""",
        encoding="utf-8",
    )

    feat_true_checks = " ∧\n    ".join(
        f"hasFeatureBit (featureBit {name}) {name} = true"
        for name, _, _ in tsm_tool.OASIS_RESERVED_FEATURE_CONCEPTS
    )
    feat_false_checks = " ∧\n    ".join(
        f"hasFeatureBit 0 {name} = false"
        for name, _, _ in tsm_tool.OASIS_RESERVED_FEATURE_CONCEPTS
    )
    (pdir / "Witnesses.lean").write_text(
        GOOGLE_HEADER
        + f"""
module

public import LeanVirtio.Transport.Proofs.Lifecycle
public import LeanVirtio.Transport.Proofs.Pci
public import LeanVirtio.Transport.Proofs.Mmio

public section

namespace LeanVirtio.Transport

theorem pos_all_transitions_and_features_true :
    stepLifecycleDemo (some 1) = true ∧
    stepConfigSpaceDemo (some 1) = true ∧
    stepPciDemo (some 1) = true ∧
    stepMmioDemo (some 1) = true ∧
    {feat_true_checks} := by
  decide

theorem neg_all_rules_false :
    checkLifecycleRule 0 = false ∧
    checkConfigSpaceRule 0 = false ∧
    checkPciRule 0 = false ∧
    checkMmioRule 0 = false := by
  decide

theorem neg_all_features_false :
    {feat_false_checks} := by
  decide

theorem config_rule_iff (x : Nat) :
    checkConfigSpaceRule x = true ↔ ConfigSpaceRuleOk x := by
  simp [checkConfigSpaceRule, ConfigSpaceRuleOk]

end LeanVirtio.Transport
""",
        encoding="utf-8",
    )


class TestTransportHygieneScannerSelfTests(unittest.TestCase):
    def test_clean_synthetic_tree_passes_all_hygiene_checks(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_tmut_self_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_transport_tree(root)
            report = tsm_tool.audit_transport_hygiene(
                root, use_kernel_export=False, check_repo_gates=False
            )
            self.assertTrue(report["clean"], f"Unexpected hygiene errors: {report['errors']}")

    def test_family4a_catches_dead_helper_dead_inductive_and_core_shadowing(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_tmut_dead_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_transport_tree(root)
            bridge = root / "LeanVirtio" / "Transport" / "Bridge.lean"
            bridge.write_text(
                bridge.read_text(encoding="utf-8").replace(
                    "end LeanVirtio.Transport",
                    "inductive DeadActiveQueueRuntime where\n  | split (x : Nat)\n"
                    "def initDeadActiveQueueRuntime (x : Nat) : DeadActiveQueueRuntime := .split x\n"
                    "def isPowerOfTwo (n : Nat) : Bool := n > 0\n"
                    "end LeanVirtio.Transport",
                ),
                encoding="utf-8",
            )
            errs, meta = tsm_tool.check_dead_and_duplicate_helpers(root)
            joined = "\n".join(errs)
            self.assertIn("DeadHelper", joined)
            self.assertIn("initDeadActiveQueueRuntime", joined)
            self.assertIn("DeadTypeDecl", joined)
            self.assertIn("DeadActiveQueueRuntime", joined)
            self.assertIn("DuplicateCoreHelper", joined)
            self.assertTrue(meta["dead_helpers"])
            self.assertTrue(meta["dead_types"])

    def test_family4b_catches_undocumented_wildcard_binders(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_tmut_wild_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_transport_tree(root)
            pci = root / "LeanVirtio" / "Transport" / "Pci.lean"
            pci.write_text(
                pci.read_text(encoding="utf-8").replace(
                    "end LeanVirtio.Transport",
                    "def badKickMatch (_unused : Nat) : Option (Nat × Bool) → Bool\n"
                    "  | some (off, _) => off < 16\n"
                    "  | none => false\n"
                    "end LeanVirtio.Transport",
                ),
                encoding="utf-8",
            )
            errs, meta = tsm_tool.check_wildcard_binders(root)
            self.assertTrue(any("UndocumentedWildcardArm" in e for e in errs), errs)
            self.assertTrue(any("UndocumentedWildcardParam" in e for e in errs), errs)
            self.assertEqual(len(meta["undocumented_wildcards"]), 2)

    def test_family4c_catches_vacuity_polarity_tautology_uninhabited_and_bv_decide(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_tmut_vac_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_transport_tree(root)
            mmio_spec = root / "LeanVirtio" / "Transport" / "Mmio.lean"
            mmio_spec.write_text(
                mmio_spec.read_text(encoding="utf-8").replace(
                    "end LeanVirtio.Transport",
                    "def stepMmioNeverTested (x : Nat) : Bool := x == 99\n"
                    "def LazyDelegatedStepRel (x : Nat) (r : Bool) : Prop :=\n"
                    "  stepMmioNeverTested x = r\n"
                    "end LeanVirtio.Transport",
                ),
                encoding="utf-8",
            )
            mmio_proof = root / "LeanVirtio" / "Transport" / "Proofs" / "Mmio.lean"
            mmio_proof.write_text(
                mmio_proof.read_text(encoding="utf-8").replace(
                    "end LeanVirtio.Transport",
                    "theorem vacuous_mmio_thm (h : False) : stepMmioNeverTested 0 = true := False.elim h\n"
                    "theorem neg_mmio_bundled_bad : checkMmioRule 1 = true ∧ checkMmioRule 0 = false := by decide\n"
                    "theorem bv_leak : true = true := by bv_decide\n"
                    "end LeanVirtio.Transport",
                ),
                encoding="utf-8",
            )
            errs, _ = tsm_tool.check_witnesses_and_vacuity(root)
            joined = "\n".join(errs)
            self.assertIn("VacuousFalsePremise", joined)
            self.assertIn("NegativeWitnessPolarity", joined)
            self.assertIn("UninhabitedTransitionPrecondition", joined)
            self.assertIn("TautologicalPropDelegation", joined)
            self.assertIn("ForbiddenToken (bv_decide)", joined)

    def test_family4d_catches_missing_feature_polarity(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_tmut_feat_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_transport_tree(root)
            wproof = root / "LeanVirtio" / "Transport" / "Proofs" / "Witnesses.lean"
            wproof.write_text(
                wproof.read_text(encoding="utf-8").replace(
                    "hasFeatureBit (featureBit VIRTIO_F_RING_RESET) VIRTIO_F_RING_RESET = true ∧",
                    "",
                ),
                encoding="utf-8",
            )
            errs, meta = tsm_tool.check_feature_polarity_coverage(root)
            self.assertIn("VIRTIO_F_RING_RESET:true", meta["polarity_gaps"])
            self.assertTrue(any("VIRTIO_F_RING_RESET" in e for e in errs))

    def test_family4e_catches_missing_module_and_passes_live_repo(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_tmut_mod_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_transport_tree(root)
            pci = root / "LeanVirtio" / "Transport" / "Pci.lean"
            pci.write_text(pci.read_text(encoding="utf-8").replace("\nmodule\n", "\n"), encoding="utf-8")
            errs, _ = tsm_tool.check_split_and_snapshot_compat(root)
            self.assertTrue(any("MissingModuleKeyword" in e for e in errs), errs)

        live_errs, meta = tsm_tool.check_split_and_snapshot_compat(LEAN_VIRTIO_DIR)
        self.assertEqual(live_errs, [], "Live repo split/snapshot errors:\n" + "\n".join(live_errs))
        self.assertIn("lean_header_module_and_import_shape", meta["compat_checks_run"])
        parent_scripts = LEAN_VIRTIO_DIR.parent / "scripts"
        if parent_scripts.is_dir() and list(parent_scripts.glob("export_*_snapshot.py")):
            self.assertIn("export_snapshot.apply_lean_module_overlay", meta["compat_checks_run"])

    def test_error_classifier_separates_non_thm_iff_and_consequence_kills(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lv_tmut_errcls_") as tmp:
            root = Path(tmp)
            _populate_clean_synthetic_transport_tree(root)
            proof_spans = {
                d.name: d
                for d in tsm_tool.extract_lean_declarations(root, "LeanVirtio/Transport/Proofs/Pci.lean")
            }
            spec_spans = {
                d.name: d
                for d in tsm_tool.extract_lean_declarations(root, "LeanVirtio/Transport/Pci.lean")
            }
            ln_conseq = proof_spans["stepPciDemo_some_implies_pos"].line_start + 1
            ln_iff = proof_spans["checkPciRule_iff"].line_start + 1
            ln_def = spec_spans["checkPciRule"].line_start + 1

            out_conseq = f"error: LeanVirtio/Transport/Proofs/Pci.lean:{ln_conseq}:2: omega could not prove the goal\n"
            c1 = tsm_tool._classify_lean_errors(root, out_conseq)
            self.assertEqual(c1["broken_non_theorems"], [])
            self.assertEqual(c1["broken_iff_theorems"], [])
            self.assertEqual(
                c1["killing_consequence_theorems"],
                ["LeanVirtio/Transport/Proofs/Pci.lean:stepPciDemo_some_implies_pos"],
            )

            out_iff = f"LeanVirtio/Transport/Proofs/Pci.lean:{ln_iff}:2: error: simp made no progress\n"
            c2 = tsm_tool._classify_lean_errors(root, out_iff)
            self.assertEqual(
                c2["broken_iff_theorems"],
                ["LeanVirtio/Transport/Proofs/Pci.lean:checkPciRule_iff"],
            )

            out_def = f"LeanVirtio/Transport/Pci.lean:{ln_def}:2: error: unknown identifier 'typo'\n"
            c3 = tsm_tool._classify_lean_errors(root, out_def)
            self.assertEqual(
                c3["broken_non_theorems"],
                ["LeanVirtio/Transport/Pci.lean:checkPciRule(def)"],
            )


class TestLiveTransportMutationAndHygiene(unittest.TestCase):
    def test_live_mutant_catalog_applies_cleanly(self) -> None:
        count = tsm_tool.validate_all_mutants_apply(LEAN_VIRTIO_DIR, tsm_tool.MUTANTS)
        self.assertGreaterEqual(count, 100, f"Expected >= 100 Transport mutants, got {count}")
        cats = {m.category for m in tsm_tool.MUTANTS}
        self.assertEqual(cats, {"conjunct_drop", "paired_clause", "oracle_scenario"})
        self.assertGreaterEqual(
            sum(1 for m in tsm_tool.MUTANTS if m.category == "conjunct_drop"), 60
        )
        self.assertGreaterEqual(
            sum(1 for m in tsm_tool.MUTANTS if m.category == "paired_clause"), 25
        )
        self.assertGreaterEqual(
            sum(1 for m in tsm_tool.MUTANTS if m.category == "oracle_scenario"), 20
        )
        covered_mods = {m.target_module for m in tsm_tool.MUTANTS}
        self.assertTrue(
            set(tsm_tool.EXPECTED_SPEC_MODULES).issubset(covered_mods),
            f"Missing spec modules in catalog: {set(tsm_tool.EXPECTED_SPEC_MODULES) - covered_mods}",
        )
        for m in tsm_tool.MUTANTS:
            self.assertFalse(m.algebraically_redundant, f"{m.mutant_id} marked algebraically redundant")
            if m.category == "oracle_scenario":
                self.assertTrue(m.executable_oracle)
                self.assertIsNotNone(m.expected_scenario_tag)

    def test_live_transport_hygiene_and_kernel_export(self) -> None:
        hygiene = tsm_tool.audit_transport_hygiene(LEAN_VIRTIO_DIR)
        self.assertTrue(
            hygiene["clean"],
            "Transport hygiene violations:\n" + "\n".join(hygiene["errors"]),
        )
        self.assertTrue(hygiene["kernel_export_loaded"], "Expected trace_export kernel audit to run")

    def test_live_representative_mutant_kills(self) -> None:
        oracle_bin = LEAN_VIRTIO_DIR / ".lake" / "build" / "bin" / "lean_virtio_oracle"
        if not oracle_bin.is_file():
            self.skipTest("Compiled lean_virtio_oracle binary not present")

        sample_ids = [
            # Family 1 (S*): single-conjunct drops across Lifecycle, Bridge, BridgedRuntime
            "S04_LIFE_VALIDATE_ALLOW_BIT_CLEARING",
            "S26_BRIDGE_CAN_ENABLE_DROP_LAYOUT_WF",
            "S58_BRIDGED_PCI_DROP_FAULT_PROPAGATION",
            # Family 2 (P*): paired Bool+Prop relaxations preserving *_iff, killed by consequence thms
            "P14_PAIR_PCI_COMMON_WRITE_DROP_RING_RESET_FEAT",
            "P24_PAIR_BRIDGED_GATE_DROP_NOT_FAILED",
            # Family 3 (M*): real Lean executable oracle scenario kills (unmasked 1-to-1)
            "M06_ORACLE_FEAT_DROP_SRIOV_CAP_GATE",
            "M13_ORACLE_CFG_ACCEPT_TORN_SNAPSHOT",
            "M21_ORACLE_MMIO_PLACEHOLDER_ALLOW_WRITE",
            "M24_ORACLE_BRIDGED_MMIO_DROP_FAULT_PROP",
        ]
        rep = tsm_tool.run_mutation_suite(mutant_ids=sample_ids, workers=4, lean_root=LEAN_VIRTIO_DIR)
        self.assertTrue(rep["all_passed"], f"Representative Transport mutants failed: {rep}")


if __name__ == "__main__":
    unittest.main()
