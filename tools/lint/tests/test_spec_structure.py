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

"""Unit tests for `tools/lint/spec_structure.py` (Rules S1-S5)."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import spec_structure as audit  # noqa: E402


class TestSpecStructuralAudit(unittest.TestCase):
    def test_s1_rejects_dead_policy_knob_even_if_allowlisted(self) -> None:
        export = {
            "fieldLiveness": [
                {
                    "module": "LeanVirtio.Device.Foo",
                    "struct": "LeanVirtio.Device.FooPolicy",
                    "field": "strictMode",
                    "proj": "LeanVirtio.Device.FooPolicy.strictMode",
                    "fieldType": "Bool",
                    "isBool": True,
                    "execSemantic": False,
                    "execSelfUpdate": False,
                    "execCopyThrough": True,
                    "propSemantic": True,
                    "proofTypeUsed": True,
                }
            ]
        }
        allow = {
            "schema_version": 1,
            "allow": [
                {
                    "proj": "LeanVirtio.Device.FooPolicy.strictMode",
                    "category": "observable_metadata",
                    "justification": "attempt to bypass S1",
                }
            ],
        }
        errs, _ = audit.check_field_liveness(export, allow, "")
        self.assertTrue(any("S1 (DeadKnob)" in e for e in errs), errs)

    def test_s2a_rejects_ghost_bool_state_flag_even_if_allowlisted(self) -> None:
        export = {
            "fieldLiveness": [
                {
                    "module": "LeanVirtio.Device.Foo",
                    "struct": "LeanVirtio.Device.FooPortState",
                    "field": "driverReady",
                    "proj": "LeanVirtio.Device.FooPortState.driverReady",
                    "fieldType": "Bool",
                    "isBool": True,
                    "execSemantic": False,
                    "execSelfUpdate": False,
                    "execCopyThrough": True,
                    "propSemantic": False,
                    "proofTypeUsed": True,
                }
            ]
        }
        allow = {
            "schema_version": 1,
            "allow": [
                {
                    "proj": "LeanVirtio.Device.FooPortState.driverReady",
                    "category": "observable_metadata",
                    "justification": "attempt to bypass S2a",
                }
            ],
        }
        errs, _ = audit.check_field_liveness(export, allow, "")
        self.assertTrue(any("S2a (GhostStateFlag)" in e for e in errs), errs)

    def test_s2b_requires_observation_and_s3_rejects_stale_entry(self) -> None:
        export = {
            "fieldLiveness": [
                {
                    "module": "LeanVirtio.Device.Foo",
                    "struct": "LeanVirtio.Device.FooState",
                    "field": "bytesLog",
                    "proj": "LeanVirtio.Device.FooState.bytesLog",
                    "fieldType": "List",
                    "isBool": False,
                    "execSemantic": False,
                    "execSelfUpdate": True,
                    "execCopyThrough": True,
                    "propSemantic": False,
                    "proofTypeUsed": False,
                },
                {
                    "module": "LeanVirtio.Device.Foo",
                    "struct": "LeanVirtio.Device.FooState",
                    "field": "liveFlag",
                    "proj": "LeanVirtio.Device.FooState.liveFlag",
                    "fieldType": "Bool",
                    "isBool": True,
                    "execSemantic": True,
                    "execSelfUpdate": False,
                    "execCopyThrough": True,
                    "propSemantic": False,
                    "proofTypeUsed": True,
                },
            ]
        }
        allow = {
            "schema_version": 1,
            "allow": [
                {
                    "proj": "LeanVirtio.Device.FooState.bytesLog",
                    "category": "observable_log",
                    "justification": "audit log",
                },
                {
                    "proj": "LeanVirtio.Device.FooState.liveFlag",
                    "category": "observable_metadata",
                    "justification": "stale entry",
                },
            ],
        }
        errs, _ = audit.check_field_liveness(export, allow, "")
        self.assertTrue(any("S2b (UnobservedField)" in e for e in errs), errs)
        self.assertTrue(any("S3 (StaleAllowlist)" in e for e in errs), errs)

        # Once observed in Oracle and stale entry removed, passes cleanly.
        allow_clean = {"schema_version": 1, "allow": [allow["allow"][0]]}
        errs_ok, _ = audit.check_field_liveness(export, allow_clean, "let x := st.bytesLog")
        self.assertEqual(errs_ok, [])

        # Per-file dict corpus: identically named field on an unrelated struct MUST NOT exempt `FooState.bytesLog`,
        # even when the file imports an umbrella parent namespace (`LeanVirtio.Device`) or sibling module.
        errs_unrel, _ = audit.check_field_liveness(
            export, allow_clean, {"Oracle/Other/Eval.lean": "def f (o : OtherState) := o.bytesLog"}
        )
        self.assertTrue(any("S2b (UnobservedField)" in e for e in errs_unrel), errs_unrel)

        errs_umbrella, _ = audit.check_field_liveness(
            export,
            allow_clean,
            {"Oracle/Device/Eval.lean": "public import LeanVirtio.Device\nimport LeanVirtio.Device.Entropy\ndef f (s : EntropyState) := s.bytesLog"},
        )
        self.assertTrue(any("S2b (UnobservedField)" in e for e in errs_umbrella), errs_umbrella)

        # Per-file dict corpus: file referencing `FooState` passes.
        errs_rel, _ = audit.check_field_liveness(
            export, allow_clean, {"Oracle/Device/Eval.lean": "import LeanVirtio.Device.Foo\ndef f (s : FooState) := s.bytesLog"}
        )
        self.assertEqual(errs_rel, [])

    def test_s4_detects_missing_mutants_ctors_and_chain_asymmetry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dev_dir = root / "LeanVirtio" / "Device"
            proofs_dir = dev_dir / "Proofs"
            proofs_dir.mkdir(parents=True)
            (dev_dir / "Dummy.lean").write_text("module\n", encoding="utf-8")
            (dev_dir / "DummyBridged.lean").write_text("module\n", encoding="utf-8")
            (proofs_dir / "Dummy.lean").write_text("module\n", encoding="utf-8")
            (proofs_dir / "DummyBridged.lean").write_text("module\n", encoding="utf-8")
            (proofs_dir / "DummyWitnesses.lean").write_text(
                "theorem pos_dummy_ok : True := trivial\ntheorem neg_dummy_bad : True := trivial\n",
                encoding="utf-8",
            )
            export = {
                "declarations": [
                    {
                        "name": "LeanVirtio.Device.DummyEv",
                        "module": "LeanVirtio.Device.Dummy",
                        "kind": "induct",
                        "ppType": "Type",
                    },
                    {
                        "name": "LeanVirtio.Device.DummyEv.a",
                        "module": "LeanVirtio.Device.Dummy",
                        "kind": "ctor",
                    },
                    {
                        "name": "LeanVirtio.Device.DummyEv.b",
                        "module": "LeanVirtio.Device.Dummy",
                        "kind": "ctor",
                    },
                    {
                        "name": "LeanVirtio.Device.T_only_a",
                        "module": "LeanVirtio.Device.Proofs.Dummy",
                        "kind": "thm",
                        "isInternal": False,
                        "lineStart": 10,
                        "typeDeps": ["LeanVirtio.Device.DummyEv.a"],
                        "valueDeps": [],
                    },
                    # Compiler-generated theorems referencing DummyEv.b MUST NOT mask S4c.
                    {
                        "name": "LeanVirtio.Device.DummyEv.b.sizeOf_spec",
                        "module": "LeanVirtio.Device.Dummy",
                        "kind": "thm",
                        "isInternal": False,
                        "lineStart": None,
                        "typeDeps": ["LeanVirtio.Device.DummyEv.b"],
                        "valueDeps": [],
                    },
                    {
                        "name": "LeanVirtio.Device.DummyEv.b.injEq",
                        "module": "LeanVirtio.Device.Dummy",
                        "kind": "thm",
                        "isInternal": False,
                        "lineStart": None,
                        "typeDeps": ["LeanVirtio.Device.DummyEv.b"],
                        "valueDeps": [],
                    },
                    {
                        "name": "LeanVirtio.Device.DummyEv.ofNat_ctorIdx",
                        "module": "LeanVirtio.Device.Dummy",
                        "kind": "thm",
                        "isInternal": False,
                        "lineStart": 12,
                        "typeDeps": ["LeanVirtio.Device.DummyEv.b"],
                        "valueDeps": ["LeanVirtio.Device.DummyEv.b"],
                    },
                    {
                        "name": "_private.LeanVirtio.Device.Dummy.0.internal_b",
                        "module": "LeanVirtio.Device.Dummy",
                        "kind": "thm",
                        "isInternal": True,
                        "lineStart": None,
                        "typeDeps": ["LeanVirtio.Device.DummyEv.b"],
                        "valueDeps": [],
                    },
                ]
            }
            mutants = [
                SimpleNamespace(
                    mutant_id="S01_DUMMY",
                    target_module="Dummy",
                    edits=(SimpleNamespace(rel_path="LeanVirtio/Device/Dummy.lean"),),
                )
            ]
            errs, meta = audit.check_device_symmetry(root, export, mutants=mutants)
            self.assertEqual(meta["devices"]["Dummy"]["inductive_ctors_checked"], 2)
            self.assertEqual(meta["devices"]["Dummy"]["inductive_ctors_uncovered"], 1)
            self.assertTrue(any("S4d (ProtocolBoundaryAsymmetry)" in e for e in errs), errs)
            self.assertTrue(any("S4b (MutationAsymmetry)" in e and "`P*`" in e for e in errs), errs)
            self.assertTrue(any("S4b (MutationAsymmetry)" in e and "`M*`" in e for e in errs), errs)
            self.assertTrue(any("S4c (UncoveredInductiveCtor)" in e and "DummyEv.b" in e for e in errs), errs)

    def test_s5_detects_unguarded_temporal_flow_and_accepts_order_witness(self) -> None:
        sentences = {
            "sentences": [
                {
                    "id": "dev.tex:init#11111111",
                    "text": "After creating each port, a PORT_READY message is sent before config options.",
                }
            ]
        }
        export = {
            "declarations": [
                {"name": "Foo", "kind": "def", "typeDeps": [], "valueDeps": []},
                {
                    "name": "LeanVirtio.Device.Witnesses.neg_port_before_ready",
                    "kind": "thm",
                    "typeDeps": ["Foo"],
                    "valueDeps": [],
                },
                {
                    "name": "LeanVirtio.Device.Witnesses.pos_port_ready",
                    "kind": "thm",
                    "typeDeps": ["Foo"],
                    "valueDeps": [],
                },
            ]
        }
        req_unguarded = {
            "requirements": [],
            "ambiguities": {},
            "flows": [
                {
                    "id": "foo.flow.init",
                    "kind": "protocol",
                    "sentence_ids": ["dev.tex:init#11111111"],
                    "alignments": [{"sentence_id": "dev.tex:init#11111111", "lean_target": "Foo"}],
                }
            ],
        }
        errs, _ = audit.check_temporal_flow_closure(sentences, req_unguarded, export)
        self.assertTrue(any("S5/R13 (UnguardedTemporalFlow)" in e for e in errs), errs)

        # Positive witness alone is rejected as order_witness.
        req_pos_only = {
            "requirements": [],
            "ambiguities": {},
            "flows": [
                {
                    "id": "foo.flow.init",
                    "kind": "protocol",
                    "sentence_ids": ["dev.tex:init#11111111"],
                    "alignments": [
                        {
                            "sentence_id": "dev.tex:init#11111111",
                            "lean_target": "Foo",
                            "order_witness": "LeanVirtio.Device.Witnesses.pos_port_ready",
                        }
                    ],
                }
            ],
        }
        errs_pos, _ = audit.check_temporal_flow_closure(sentences, req_pos_only, export)
        self.assertTrue(any("S5/R13 (InvalidOrderWitness)" in e for e in errs_pos), errs_pos)

        # Negative witness passes cleanly.
        req_guarded = {
            "requirements": [],
            "ambiguities": {},
            "flows": [
                {
                    "id": "foo.flow.init",
                    "kind": "protocol",
                    "sentence_ids": ["dev.tex:init#11111111"],
                    "alignments": [
                        {
                            "sentence_id": "dev.tex:init#11111111",
                            "lean_target": "Foo",
                            "order_witness": "LeanVirtio.Device.Witnesses.neg_port_before_ready",
                        }
                    ],
                }
            ],
        }
        errs_ok, _ = audit.check_temporal_flow_closure(sentences, req_guarded, export)
        self.assertEqual(errs_ok, [])

    def test_s5_rejects_unrelated_order_witness_and_catches_context_temporal(self) -> None:
        sentences = {
            "sentences": [
                {
                    "id": "content.tex:dev-device-suspend#bullet1",
                    "context": "When the driver sets SUSPEND to 1, the device SHOULD perform the following before presenting SUSPEND as 1:",
                    "text": "Stop consuming more buffers of any virtqueues.",
                }
            ]
        }
        export = {
            "declarations": [
                {"name": "LeanVirtio.Transport.stepLifecycle", "kind": "def", "typeDeps": [], "valueDeps": []},
                {"name": "LeanVirtio.Transport.unrelatedDecl", "kind": "def", "typeDeps": [], "valueDeps": []},
                {
                    "name": "LeanVirtio.Transport.neg_unrelated",
                    "kind": "thm",
                    "typeDeps": ["LeanVirtio.Transport.unrelatedDecl"],
                    "valueDeps": [],
                },
                {
                    "name": "LeanVirtio.Transport.neg_valsmuggle",
                    "kind": "thm",
                    "typeDeps": ["True"],
                    "valueDeps": ["LeanVirtio.Transport.stepLifecycle"],
                },
                {
                    "name": "LeanVirtio.Transport.neg_empty",
                    "kind": "thm",
                    "typeDeps": [],
                    "valueDeps": [],
                },
                {
                    "name": "LeanVirtio.Transport.neg_suspend_drain",
                    "kind": "thm",
                    "typeDeps": ["LeanVirtio.Transport.stepLifecycle"],
                    "valueDeps": [],
                },
            ]
        }
        for bad_wit in (
            "LeanVirtio.Transport.neg_unrelated",
            "LeanVirtio.Transport.neg_valsmuggle",
            "LeanVirtio.Transport.neg_empty",
        ):
            req_unrel = {
                "requirements": [],
                "ambiguities": {},
                "flows": [
                    {
                        "id": "lifecycle.flow.suspend",
                        "kind": "protocol",
                        "declarations": ["LeanVirtio.Transport.stepLifecycle"],
                        "sentence_ids": ["content.tex:dev-device-suspend#bullet1"],
                        "alignments": [
                            {
                                "sentence_id": "content.tex:dev-device-suspend#bullet1",
                                "lean_target": "LeanVirtio.Transport.stepLifecycle",
                                "order_witness": bad_wit,
                            }
                        ],
                    }
                ],
            }
            errs_unrel, _ = audit.check_temporal_flow_closure(sentences, req_unrel, export)
            self.assertTrue(
                any("S5/R13 (UnrelatedOrderWitness)" in e for e in errs_unrel),
                f"Expected UnrelatedOrderWitness for {bad_wit}, got: {errs_unrel}",
            )
            self.assertTrue(
                any("S5/R13 (UnguardedTemporalFlow)" in e for e in errs_unrel),
                f"Expected UnguardedTemporalFlow for {bad_wit}, got: {errs_unrel}",
            )

        req_ok = {
            "requirements": [],
            "ambiguities": {},
            "flows": [
                {
                    "id": "lifecycle.flow.suspend",
                    "kind": "protocol",
                    "declarations": ["LeanVirtio.Transport.stepLifecycle"],
                    "sentence_ids": ["content.tex:dev-device-suspend#bullet1"],
                    "alignments": [
                        {
                            "sentence_id": "content.tex:dev-device-suspend#bullet1",
                            "lean_target": "LeanVirtio.Transport.stepLifecycle",
                            "order_witness": "LeanVirtio.Transport.neg_suspend_drain",
                        }
                    ],
                }
            ],
        }
        errs_ok, meta_ok = audit.check_temporal_flow_closure(sentences, req_ok, export)
        self.assertEqual(errs_ok, [])
        self.assertEqual(meta_ok["temporal_flow_sentences_checked"], 1)
        self.assertEqual(meta_ok["temporal_flow_sentences_covered"], 1)

    @staticmethod
    def _device_events() -> list[dict]:
        chain = {
            "name": "LeanVirtio.Device.DeviceEvent.chain",
            "kind": "ctor",
            "params": [{"name": name, "type": "Bool"} for name in ("hasReadableDesc", "hasWritableDesc")],
        }
        transport_deps = [
            f"LeanVirtio.Device.DeviceEvent.{event}" for event in ("reset", "queueReset", "featuresLocked", "configWrite")
        ]
        return [
            chain,
            {"name": "LeanVirtio.Device.execDeviceProtocolChain", "valueDeps": [chain["name"]]},
            {"name": "LeanVirtio.Device.stepPciDevice", "valueDeps": transport_deps},
            {"name": "LeanVirtio.Device.stepMmioDevice", "valueDeps": transport_deps},
        ]

    def test_s4d_checks_chain_flags_and_each_transport_separately(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            widget = root / "LeanVirtio" / "Spec" / "Device" / "Widget"
            widget.mkdir(parents=True)
            (widget / "Protocol.lean").touch()
            events = self._device_events()
            chain, _, _, mmio = events
            chain["params"][0]["type"] = "Nat"
            mmio["valueDeps"] = mmio["valueDeps"][1:]
            errs, _ = audit.check_device_symmetry(root, {"declarations": events}, mutants=[])
            self.assertTrue(any("ProtocolBoundaryAsymmetry" in e for e in errs), errs)
            self.assertTrue(any("stepMmioDevice" in e and "DeviceEvent.reset" in e for e in errs), errs)

    def test_s4e_enforces_kernel_exact_device_certified(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            spec_dir = root / "LeanVirtio" / "Spec" / "Device" / "Widget"
            proof_dir = root / "LeanVirtio" / "Proofs" / "Device" / "Widget"
            wit_dir = root / "LeanVirtio" / "Proofs" / "Witnesses" / "Device"
            spec_dir.mkdir(parents=True)
            proof_dir.mkdir(parents=True)
            wit_dir.mkdir(parents=True)
            (spec_dir / "Protocol.lean").write_text("module\n", encoding="utf-8")
            (spec_dir / "Runtime.lean").write_text("module\n", encoding="utf-8")
            (proof_dir / "Protocol.lean").write_text("module\n", encoding="utf-8")
            (proof_dir / "Runtime.lean").write_text("module\n", encoding="utf-8")
            (wit_dir / "Widget.lean").write_text(
                "theorem pos_widget_ok : True := trivial\n"
                "theorem neg_widget_bad : True := trivial\n",
                encoding="utf-8",
            )
            mutants = [
                SimpleNamespace(
                    mutant_id=f"{fam}01_WIDGET",
                    target_module="Widget",
                    edits=(SimpleNamespace(rel_path="LeanVirtio/Spec/Device/Widget/Protocol.lean"),),
                )
                for fam in ("S", "P", "M")
            ]
            spec_decl = {
                "name": "LeanVirtio.Device.widgetSpec",
                "module": "LeanVirtio.Spec.Device.Widget.Protocol",
                "kind": "defn",
                "isInternal": False,
                "returnHeadConst": "LeanVirtio.Device.DeviceSpec",
                "returnHeadArgs": ["LeanVirtio.Device.WidgetConfig", "LeanVirtio.Device.WidgetState"],
                "hasPropHypotheses": False,
                "binderCount": 0,
                "axioms": [],
                "usesNativeDecide": False,
            }
            valid_cert = {
                "name": "LeanVirtio.Device.T_widget_certified",
                "module": "LeanVirtio.Proofs.Device.Widget.Runtime",
                "kind": "thm",
                "isInternal": False,
                "lineStart": 42,
                "returnHeadConst": "LeanVirtio.Device.DeviceCertified",
                "returnHeadArgs": [
                    "LeanVirtio.Device.WidgetConfig",
                    "LeanVirtio.Device.WidgetState",
                    "LeanVirtio.Device.widgetSpec",
                    "LeanVirtio.Device.widgetContract",
                ],
                "hasPropHypotheses": False,
                "binderCount": 0,
                "axioms": ["propext", "Quot.sound"],
                "usesNativeDecide": False,
                "typeDeps": ["LeanVirtio.Device.DeviceCertified", "LeanVirtio.Device.widgetSpec"],
                "valueDeps": [],
            }

            export = {"declarations": [spec_decl, valid_cert, *self._device_events()]}


            # 1. Valid DeviceSpec + valid closed DeviceCertified passes cleanly.
            errs, meta = audit.check_device_symmetry(root, export, mutants=mutants)
            self.assertEqual(errs, [])
            self.assertEqual(meta["devices"]["Widget"]["device_specs_certified"], ["LeanVirtio.Device.widgetSpec"])

            # 2. Missing DeviceSpec fails closed.
            errs_nospec, _ = audit.check_device_symmetry(root, {"declarations": [valid_cert]}, mutants=mutants)
            self.assertTrue(any("S4e (MissingDeviceSpec)" in e for e in errs_nospec), errs_nospec)

            # 3. Missing DeviceCertified fails closed.
            errs_nocert, _ = audit.check_device_symmetry(root, {"declarations": [spec_decl]}, mutants=mutants)
            self.assertTrue(any("S4e (MissingDeviceCertificate)" in e for e in errs_nocert), errs_nocert)

            # 4. Cheat patterns MUST all be rejected:
            #    - `False -> DeviceCertified ...` (`hasPropHypotheses = True`)
            #    - `(e : Empty) -> DeviceCertified ...` (`binderCount = 1`)
            #    - `DeviceCertified ... -> False` (`returnHeadConst = "False"`)
            #    - `sorryAx` / custom axiom / `usesNativeDecide = True`
            #    - missing `hasPropHypotheses` metadata (fail-closed)
            cheat_variants = [
                {**valid_cert, "hasPropHypotheses": True},
                {**valid_cert, "binderCount": 1},
                {k: v for k, v in valid_cert.items() if k != "binderCount"},
                {**valid_cert, "returnHeadArgs": [None, None, None, spec_decl["name"]]},
                {**valid_cert, "returnHeadArgs": [spec_decl["name"]]},
                {**valid_cert, "returnHeadConst": "False"},
                {**valid_cert, "axioms": ["sorryAx"]},
                {**valid_cert, "axioms": ["LeanVirtio.FakeAxiom"]},
                {**valid_cert, "usesNativeDecide": True},
                {k: v for k, v in valid_cert.items() if k != "hasPropHypotheses"},
            ]
            for cheat in cheat_variants:
                errs_c, _ = audit.check_device_symmetry(
                    root, {"declarations": [spec_decl, cheat]}, mutants=mutants
                )
                self.assertTrue(
                    any("S4e (MissingDeviceCertificate)" in e for e in errs_c),
                    f"Expected S4e rejection for cheat {cheat}, got: {errs_c}",
                )

            # A certificate for one instance cannot cover the family, even alongside a valid spec.
            spec_decl2 = {**spec_decl, "name": "LeanVirtio.Device.widgetSpecAlt"}
            instance_cert = {
                **valid_cert,
                "name": "LeanVirtio.Device.T_widget_alt_true",
                "returnHeadArgs": [*valid_cert["returnHeadArgs"][:2], spec_decl2["name"], None],
            }
            for binders in (1, None):
                family = {**spec_decl2, "binderCount": binders}
                errs_family, summary = audit.check_device_symmetry(
                    root, {"declarations": [spec_decl, valid_cert, family, instance_cert]}, mutants=mutants
                )
                self.assertTrue(any("S4e (NonClosedDeviceSpec)" in e for e in errs_family), errs_family)
                self.assertEqual(summary["devices"]["Widget"]["device_specs_certified"], [spec_decl["name"]])

            # 5. Uncovered second DeviceSpec in the same device fails closed.
            errs_two, _ = audit.check_device_symmetry(
                root, {"declarations": [spec_decl, spec_decl2, valid_cert]}, mutants=mutants
            )
            self.assertTrue(
                any("S4e (MissingDeviceCertificate)" in e and "widgetSpecAlt" in e for e in errs_two),
                errs_two,
            )


if __name__ == "__main__":
    unittest.main()
