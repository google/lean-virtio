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

"""Out-of-tree Lean 4 specification-weakness, AST mutation, and kernel hygiene suite for `LeanVirtio/Device/`.

Executes strictly in isolated `/tmp` sandboxes (never modifying tracked files)
across four complementary specification-assurance axes for Lean 4 `module`-system files:

  1. `conjunct_drop` (`S*`):
     Systematic single-conjunct and single-guard drops across
     `LeanVirtio/Device/{Common,Entropy,Bridged,EntropyBridged}.lean`.
     Every `S*` mutant must elaborate cleanly as a well-typed Lean specification edit
     (zero syntax/elaboration breakage on `def`/`structure`/`inductive`), be killed by
     `LeanVirtio/Device/Proofs/`, and have zero algebraically redundant survivals.

  2. `paired_clause` (`P*`):
     Simultaneous symmetric relaxations of paired executable (`Bool`) and declarative
     (`Prop`/`structure`) predicates across `LeanVirtio/Device/{Common,Entropy}.lean`
     so `*_iff` biconditional equivalence theorems remain provable. Every `P*` mutant must
     compile `LeanVirtio.Device`, leave paired `*_iff` equivalence theorems unbroken, and
     be killed by at least one independent downstream semantic consequence / invariant
     theorem or witness in `LeanVirtio/Device/Proofs/`.

  3. `oracle_scenario` (`M*`):
     Executable specification and oracle-evaluator relaxations across
     `LeanVirtio/Device/{Common,Entropy,Bridged,EntropyBridged}.lean` and
     `LeanVirtio/Oracle/Device/Eval.lean`, evaluated against a freshly compiled `/tmp`
     `lean_virtio_oracle` across isolated 1-to-1 single-violation `DEVICE_ENTROPY_*`
     scenarios and JSON vectors, catching multi-violation scenario masking where two
     guards fire on the same negative input.

  4. Static + Kernel-Reflection (`trace_export`) Spec & Witness Hygiene Auditor (`audit_device_hygiene`):
       (a) zero dead/unreferenced definitions or types (transitive reachability from
           `Device/Proofs/**` and `Oracle/**`) and zero duplicate/shadowed core or
           transport helpers;
       (b) zero undocumented `_` wildcard pattern binders or unused `_param` headers in
           device spec state transitions and validators;
       (c) paired pure positive acceptance witnesses (`pos_*`) + minimal single-violation
           negative witnesses (`neg_*`) covering every `step*`/`run*`/`exec*` transition
           (`0` `False ->` vacuity, `0` tautological `Prop` delegation, `<= 16` conjuncts
           per `neg_*`), plus `>= 1` top-level `↔` theorem per declarative proof module and
           `>= 1` downstream consequence theorem per non-witness proof module;
       (d) dual-polarity feature, transport (PCI/MMIO), ring (Split/Packed), and fill
           coverage across `LeanVirtio/Spec/Device/Framework.lean` and `LeanVirtio/Device/Proofs/**`;
       (e) zero `sorry`/`admit`/custom axioms/`native_decide`/`bv_decide`/premature `@[oasis]`,
           Apache 2.0 + Lean 4 `module` headers, and top-level import hygiene.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

TOOLS_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TOOLS_DIR.parents[1]
SPEC_DIR = LEAN_VIRTIO_DIR
TESTS_DIR = LEAN_VIRTIO_DIR / "tests"


def _spec_src_root(lean_root: Path) -> Path:
    spec_dir = lean_root / "spec"
    return spec_dir if spec_dir.is_dir() else lean_root

DEVICE_REL_DIR = Path("LeanVirtio/Spec/Device")
DEVICE_PROOFS_REL_DIR = Path("LeanVirtio/Proofs/Device")

EXPECTED_SPEC_MODULES: Tuple[str, ...] = (
    "Spec.Device.Framework",
    "Spec.Device.Entropy.Protocol",
    "Spec.Device.Console.Protocol",
    "Spec.Device.Runtime",
    "Spec.Device.Entropy.Runtime",
    "Spec.Device.Console.Runtime",
)

EXPECTED_PROOF_MODULES: Tuple[str, ...] = (
    "Proofs.Device.Framework",
    "Proofs.Device.Entropy.Protocol",
    "Proofs.Device.Console.Protocol",
    "Proofs.Device.Runtime",
    "Proofs.Device.Entropy.Runtime",
    "Proofs.Device.Console.Runtime",
    "Proofs.Witnesses.Device.Entropy",
    "Proofs.Witnesses.Device.Console",
)

# Proof modules corresponding to spec files with paired `exec ↔ decl` (`*_iff`) equivalences.
DECLARATIVE_PROOF_MODULES: Tuple[str, ...] = (
    "Proofs.Device.Framework",
    "Proofs.Device.Entropy.Protocol",
    "Proofs.Device.Console.Protocol",
)

# Non-witness proof modules that must each contain >= 1 downstream semantic consequence theorem.
CONSEQUENCE_PROOF_MODULES: Tuple[str, ...] = (
    "Proofs.Device.Framework",
    "Proofs.Device.Entropy.Protocol",
    "Proofs.Device.Console.Protocol",
    "Proofs.Device.Runtime",
    "Proofs.Device.Entropy.Runtime",
    "Proofs.Device.Console.Runtime",
)

# Dedicated witness modules that must each contain both `pos_*` and `neg_*` witnesses.
WITNESS_PROOF_MODULES: Tuple[str, ...] = (
    "Proofs.Witnesses.Device.Entropy",
    "Proofs.Witnesses.Device.Console",
)

OASIS_RESERVED_FEATURE_BITS: Tuple[Tuple[str, int], ...] = (
    ("VIRTIO_F_INDIRECT_DESC", 28),
    ("VIRTIO_F_EVENT_IDX", 29),
    ("VIRTIO_F_VERSION_1", 32),
    ("VIRTIO_F_ACCESS_PLATFORM", 33),
    ("VIRTIO_F_RING_PACKED", 34),
    ("VIRTIO_F_IN_ORDER", 35),
    ("VIRTIO_F_ORDER_PLATFORM", 36),
    ("VIRTIO_F_SR_IOV", 37),
    ("VIRTIO_F_NOTIFICATION_DATA", 38),
    ("VIRTIO_F_NOTIF_CONFIG_DATA", 39),
    ("VIRTIO_F_RING_RESET", 40),
    ("VIRTIO_F_ADMIN_VQ", 41),
    ("VIRTIO_F_SUSPEND", 43),
)

# Core / Transport shared definitions that `LeanVirtio/Device/*.lean` must NEVER shadow.
CORE_SHARED_SYMBOLS_NO_SHADOW: Set[str] = {
    "isPowerOfTwo",
    "MAX_QUEUE_SIZE",
    "U16_MOD",
    "U32_MOD",
    "U64_MOD",
    "featureBit",
    "hasFeatureBit",
    "isDeviceLive",
    "canStepBridgedQueue",
    "readByteStream",
    "writeConsumerStream",
    "totalRangeBytes",
}


@dataclass(frozen=True)
class SpecEdit:
    rel_path: str
    old: str
    new: str
    count: int = 1  # 0 means replace all occurrences


@dataclass(frozen=True)
class DeviceMutant:
    mutant_id: str
    category: str  # "conjunct_drop" | "paired_clause" | "oracle_scenario"
    clause_ref: str
    target_module: str
    description: str
    edits: Tuple[SpecEdit, ...]
    executable_oracle: bool = False
    expected_scenario_tag: Optional[str] = None
    algebraically_redundant: bool = False


@dataclass(frozen=True)
class DeclSpan:
    kind: str  # "def" | "abbrev" | "structure" | "inductive" | "theorem" | "instance"
    name: str
    qualified_name: str
    rel_path: str
    line_start: int
    line_end: int
    header_text: str
    full_text: str
    stripped_text: str
    docstring: str


# ---------------------------------------------------------------------------
# Mutant Catalog (Family 1: 52 S*, Family 2: 26 P*, Family 3: 24 M* = 102 total)
# Anchored against `LeanVirtio/Device/*.lean` & `LeanVirtio/Oracle/Device/Eval.lean`.
# ---------------------------------------------------------------------------

CONJUNCT_DROP_MUTANTS: Tuple[DeviceMutant, ...] = (
    # --- Common (S01..S22) ---
    DeviceMutant(
        "S01_COM_DEV_SLOT_MASK_DROP_HIGH",
        "conjunct_drop",
        "§2.2",
        "Common",
        "Drop high-range device-specific feature slots `50..127` in `deviceSpecificFeatureSlotMask`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  ((1 <<< 24) - 1) ||| (((1 <<< 78) - 1) <<< 50)",
                "  ((1 <<< 24) - 1)",
            ),
        ),
    ),
    DeviceMutant(
        "S02_COM_TRANSPORT_RESERVED_DROP_SRIOV_CAP",
        "conjunct_drop",
        "§6.2",
        "Common",
        "Ignore `sriovCap` gate for `VIRTIO_F_SR_IOV` in `transportReservedFeaturesMask`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "    (if sriovCap then featureBit VIRTIO_F_SR_IOV else 0) |||",
                "    featureBit VIRTIO_F_SR_IOV |||",
            ),
        ),
    ),
    DeviceMutant(
        "S03_COM_TRANSPORT_RESERVED_ALLOW_PCI_ON_MMIO",
        "conjunct_drop",
        "§6",
        "Common",
        "Permit PCI-only reserved feature bits on MMIO in `transportReservedFeaturesMask`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  | .mmio => commonReserved",
                "  | .mmio => commonReserved ||| pciOnly",
            ),
        ),
    ),
    DeviceMutant(
        "S04_COM_PROFILE_OFFERED_DROP_VERSION1",
        "conjunct_drop",
        "§6.2",
        "Common",
        "Drop mandatory `VIRTIO_F_VERSION_1` check in `DeviceProfile.offeredFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  hasFeatureBit offered VIRTIO_F_VERSION_1 &&\n"
                "  p.featureMaskValid kind offered sriovCap &&",
                "  p.featureMaskValid kind offered sriovCap &&",
            ),
        ),
    ),
    DeviceMutant(
        "S05_COM_PROFILE_OFFERED_DROP_MASK",
        "conjunct_drop",
        "§2.2.2",
        "Common",
        "Drop `p.featureMaskValid` check in `DeviceProfile.offeredFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  hasFeatureBit offered VIRTIO_F_VERSION_1 &&\n"
                "  p.featureMaskValid kind offered sriovCap &&\n"
                "  featureDepsSatisfied offered (p.deviceFeatureDeps ++ extraDeps)",
                "  hasFeatureBit offered VIRTIO_F_VERSION_1 &&\n"
                "  featureDepsSatisfied offered (p.deviceFeatureDeps ++ extraDeps)",
            ),
        ),
    ),
    DeviceMutant(
        "S06_COM_PROFILE_OFFERED_DROP_DEPS",
        "conjunct_drop",
        "§2.2.2",
        "Common",
        "Drop `featureDepsSatisfied` check in `DeviceProfile.offeredFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  p.featureMaskValid kind offered sriovCap &&\n"
                "  featureDepsSatisfied offered (p.deviceFeatureDeps ++ extraDeps)",
                "  p.featureMaskValid kind offered sriovCap",
            ),
        ),
    ),
    DeviceMutant(
        "S07_COM_PROFILE_ACCEPTED_DROP_VERSION1",
        "conjunct_drop",
        "§6.1",
        "Common",
        "Drop mandatory `VIRTIO_F_VERSION_1` check in `DeviceProfile.acceptedFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  hasFeatureBit accepted VIRTIO_F_VERSION_1 &&\n"
                "  ((accepted &&& offered) == accepted) &&",
                "  ((accepted &&& offered) == accepted) &&",
            ),
        ),
    ),
    DeviceMutant(
        "S08_COM_PROFILE_ACCEPTED_DROP_SUBSET",
        "conjunct_drop",
        "§2.2.1",
        "Common",
        "Drop `accepted ⊆ offered` subset check in `DeviceProfile.acceptedFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  ((accepted &&& offered) == accepted) &&\n"
                "  p.featureMaskValid kind accepted sriovCap &&",
                "  p.featureMaskValid kind accepted sriovCap &&",
            ),
        ),
    ),
    DeviceMutant(
        "S09_COM_PROFILE_ACCEPTED_DROP_DEPS",
        "conjunct_drop",
        "§2.2.1",
        "Common",
        "Drop `featureDepsSatisfied` check in `DeviceProfile.acceptedFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  p.featureMaskValid kind accepted sriovCap &&\n"
                "  featureDepsSatisfied accepted (p.deviceFeatureDeps ++ extraDeps)",
                "  p.featureMaskValid kind accepted sriovCap",
            ),
        ),
    ),
    DeviceMutant(
        "S10_COM_QCOUNT_DROP_MIN_QUEUES",
        "conjunct_drop",
        "§5",
        "Common",
        "Drop `p.minQueues ≤ queueMaxSizes.length` check in `DeviceProfile.queueCountValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.minQueues ≤ queueMaxSizes.length) &&\n"
                "  decide (queueMaxSizes.length ≤ U16_MOD) &&",
                "  decide (queueMaxSizes.length ≤ U16_MOD) &&",
            ),
        ),
    ),
    DeviceMutant(
        "S11_COM_QCOUNT_DROP_U16_CAP",
        "conjunct_drop",
        "§2.6",
        "Common",
        "Drop `queueMaxSizes.length ≤ U16_MOD` cap in `DeviceProfile.queueCountValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.minQueues ≤ queueMaxSizes.length) &&\n"
                "  decide (queueMaxSizes.length ≤ U16_MOD) &&",
                "  decide (p.minQueues ≤ queueMaxSizes.length) &&",
            ),
        ),
    ),
    DeviceMutant(
        "S12_COM_QCOUNT_DROP_MAX_QUEUES",
        "conjunct_drop",
        "§5",
        "Common",
        "Drop `maxQueues` upper bound in `DeviceProfile.queueCountValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "   | some maxQ => decide (queueMaxSizes.length ≤ maxQ)) &&",
                "   | some _ => true) &&",
            ),
        ),
    ),
    DeviceMutant(
        "S13_COM_QCOUNT_DROP_NONZERO_REQ",
        "conjunct_drop",
        "§5",
        "Common",
        "Drop non-zero size check on required queues in `DeviceProfile.queueCountValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  (queueMaxSizes.take p.minQueues).all (fun sz => decide (0 < sz)) &&",
                "  true &&",
            ),
        ),
    ),
    DeviceMutant(
        "S14_COM_QCOUNT_DROP_MAX_SIZE",
        "conjunct_drop",
        "§2.7",
        "Common",
        "Drop `sz ≤ MAX_QUEUE_SIZE` cap in `DeviceProfile.queueCountValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  (queueMaxSizes.take p.minQueues).all (fun sz => decide (0 < sz)) &&\n"
                "  queueMaxSizes.all (fun sz => decide (sz ≤ MAX_QUEUE_SIZE))",
                "  (queueMaxSizes.take p.minQueues).all (fun sz => decide (0 < sz))",
            ),
        ),
    ),
    DeviceMutant(
        "S15_COM_PCICFG_DROP_NONZERO_DEVID",
        "conjunct_drop",
        "§5",
        "Common",
        "Drop `p.deviceId ≠ VIRTIO_DEV_ID_RESERVED` check in `DeviceProfile.pciConfigValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&\n"
                "  p.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&",
                "  p.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&",
            ),
        ),
    ),
    DeviceMutant(
        "S16_COM_PCICFG_DROP_SPLIT_POW2",
        "conjunct_drop",
        "§4.1.4.3.1",
        "Common",
        "Drop Split power-of-two default `queue_size` check in `DeviceProfile.pciConfigValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  cfg.queueMaxSizes.all (fun sz => (sz == 0) || offersPacked || isPowerOfTwo sz) &&",
                "  true &&",
            ),
        ),
    ),
    DeviceMutant(
        "S17_COM_PCICFG_DROP_NO_EXTRA_CFG",
        "conjunct_drop",
        "§2.5",
        "Common",
        "Drop `p.hasConfigSpace || cfg.configSpaceSize == 0` guard in `DeviceProfile.pciConfigValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.minConfigSpaceSize ≤ cfg.configSpaceSize) &&\n"
                "  (p.hasConfigSpace || (cfg.configSpaceSize == 0)) &&\n"
                "  pciNotifyCapWF",
                "  decide (p.minConfigSpaceSize ≤ cfg.configSpaceSize) &&\n"
                "  pciNotifyCapWF",
            ),
        ),
    ),
    DeviceMutant(
        "S18_COM_PCICFG_DROP_NOTIFY_CAP",
        "conjunct_drop",
        "§4.1.4.4.1",
        "Common",
        "Drop `pciNotifyCapWF` check in `DeviceProfile.pciConfigValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  pciNotifyCapWF (hasFeatureBit cfg.offeredFeatures VIRTIO_F_NOTIFICATION_DATA)\n"
                "    cfg.notifyCapOffset.toNat cfg.notifyCapLength.toNat cfg.notifyOffMultiplier.toNat (List.range cfg.queueMaxSizes.length) &&",
                "  true &&",
            ),
        ),
    ),
    DeviceMutant(
        "S19_COM_PCICFG_DROP_ADMIN_VQ",
        "conjunct_drop",
        "§6.2",
        "Common",
        "Drop `pciAdminVqConfigValid` check in `DeviceProfile.pciConfigValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  pciAdminVqConfigValid (hasFeatureBit cfg.offeredFeatures VIRTIO_F_ADMIN_VQ)\n"
                "    cfg.queueMaxSizes.length cfg.adminQueueIndex.toNat cfg.adminQueueNum.toNat",
                "  true",
            ),
        ),
    ),
    DeviceMutant(
        "S20_COM_MMIOCFG_DROP_DEVID_MATCH",
        "conjunct_drop",
        "§4.2.2",
        "Common",
        "Drop `cfg.deviceId = p.deviceId` check in `DeviceProfile.mmioConfigValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&\n"
                "  decide (cfg.deviceId.toNat = p.deviceId) &&",
                "  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&",
            ),
        ),
    ),
    DeviceMutant(
        "S21_COM_EXEC_CHAIN_DROP_CAP_CHECK",
        "conjunct_drop",
        "§2.7.8.2",
        "Common",
        "Drop `respBytes.length > writableCap` bounds guard in `execDeviceProtocolChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "      if respBytes.length > writableCap then\n"
                "        .faulted st mem (.responseExceedsWritableCapacity respBytes.length writableCap)",
                "      if false then\n"
                "        .faulted st mem (.responseExceedsWritableCapacity respBytes.length writableCap)",
            ),
        ),
    ),
    DeviceMutant(
        "S22_COM_EXEC_CHAIN_DROP_U32_CHECK",
        "conjunct_drop",
        "§2.7.8.2",
        "Common",
        "Drop `respBytes.length ≥ U32_MOD` overflow guard in `execDeviceProtocolChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "      else if respBytes.length ≥ U32_MOD then\n"
                "        .faulted st mem (.responseLengthOverflow32 respBytes.length)",
                "      else if false then\n"
                "        .faulted st mem (.responseLengthOverflow32 respBytes.length)",
            ),
        ),
    ),
    # --- Entropy (S23..S36) ---
    DeviceMutant(
        "S23_ENT_DRV_REQ_ALLOW_READABLE",
        "conjunct_drop",
        "§5.4.6.1",
        "Entropy",
        "Drop device-readable prohibition in `entropyDriverRequestCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  (if pol.zeroLenReadableIsViolation then readable.isEmpty else totalRangeBytes readable == 0) &&\n"
                "  decide (0 < totalRangeBytes writable)",
                "  decide (0 < totalRangeBytes writable)",
            ),
        ),
    ),
    DeviceMutant(
        "S24_ENT_DRV_REQ_ALLOW_ZERO_WCAP",
        "conjunct_drop",
        "§5.4.6.1",
        "Entropy",
        "Drop `0 < totalRangeBytes writable` check in `entropyDriverRequestCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  (if pol.zeroLenReadableIsViolation then readable.isEmpty else totalRangeBytes readable == 0) &&\n"
                "  decide (0 < totalRangeBytes writable)",
                "  (if pol.zeroLenReadableIsViolation then readable.isEmpty else totalRangeBytes readable == 0)",
            ),
        ),
    ),
    DeviceMutant(
        "S25_ENT_DEV_RESP_ALLOW_EMPTY",
        "conjunct_drop",
        "§5.4.6.2",
        "Entropy",
        "Drop `1 ≤ payloadLen` check in `entropyDeviceResponseCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  decide (1 ≤ payloadLen) &&\n"
                "  decide (payloadLen ≤ totalRangeBytes writable) &&",
                "  decide (payloadLen ≤ totalRangeBytes writable) &&",
            ),
        ),
    ),
    DeviceMutant(
        "S26_ENT_DEV_RESP_ALLOW_GT_CAP",
        "conjunct_drop",
        "§2.7.8.2",
        "Entropy",
        "Drop `payloadLen ≤ totalRangeBytes writable` check in `entropyDeviceResponseCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  decide (1 ≤ payloadLen) &&\n"
                "  decide (payloadLen ≤ totalRangeBytes writable) &&\n"
                "  decide (payloadLen < U32_MOD) &&",
                "  decide (1 ≤ payloadLen) &&\n"
                "  decide (payloadLen < U32_MOD) &&",
            ),
        ),
    ),
    DeviceMutant(
        "S27_ENT_DEV_RESP_ALLOW_OVERFLOW32",
        "conjunct_drop",
        "§2.7.8.2",
        "Entropy",
        "Drop `payloadLen < U32_MOD` check in `entropyDeviceResponseCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  decide (payloadLen < U32_MOD) &&\n"
                "  decide (reportedUsedLen = payloadLen)",
                "  decide (reportedUsedLen = payloadLen)",
            ),
        ),
    ),
    DeviceMutant(
        "S28_ENT_DEV_RESP_ALLOW_LEN_MISMATCH",
        "conjunct_drop",
        "§5.4.6.2",
        "Entropy",
        "Drop `reportedUsedLen = payloadLen` exact-length check in `entropyDeviceResponseCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  decide (payloadLen < U32_MOD) &&\n"
                "  decide (reportedUsedLen = payloadLen)",
                "  decide (payloadLen < U32_MOD)",
            ),
        ),
    ),
    DeviceMutant(
        "S29_ENT_CONSUME_IGNORE_USED_LEN",
        "conjunct_drop",
        "§5.4.6.1",
        "Entropy",
        "Ignore `reportedUsedLen` prefix truncation in `entropyDriverConsumeBytes` (consume trailing unwritten bytes)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "def entropyDriverConsumeBytes (writableBytes : List UInt8) (reportedUsedLen : Nat) : List UInt8 :=\n"
                "  writableBytes.take reportedUsedLen",
                "def entropyDriverConsumeBytes (writableBytes : List UInt8) (_reportedUsedLen : Nat) : List UInt8 :=\n"
                "  writableBytes",
            ),
        ),
    ),
    DeviceMutant(
        "S30_ENT_BATCH_SKIP_ALLOW_PARTIAL",
        "conjunct_drop",
        "§2.7.9",
        "Entropy",
        "Drop `bytesWritten = writableCap` full-fill guard in `entropyInOrderBatchSkipAllowed`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  decide (bytesWritten = writableCap) &&\n"
                "  decide (1 ≤ bytesWritten) &&",
                "  decide (1 ≤ bytesWritten) &&",
            ),
        ),
    ),
    DeviceMutant(
        "S31_ENT_HANDLE_ALLOW_QUEUE_1",
        "conjunct_drop",
        "§5.4.2",
        "Entropy",
        "Disable `qIdx != ENTROPY_REQUESTQ` rejection in `handleEntropyChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  if qIdx != ENTROPY_REQUESTQ then\n"
                "    .fault st (.unexpectedQueue qIdx)",
                "  if false then\n"
                "    .fault st (.unexpectedQueue qIdx)",
            ),
        ),
    ),
    DeviceMutant(
        "S32_ENT_HANDLE_IGNORE_READABLE_STRICT",
        "conjunct_drop",
        "§5.4.6.1",
        "Entropy",
        "Bypass `readableBad` policy dispatch in `handleEntropyChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "    if readableBad then\n"
                "      match cfg.policy.readablePolicy with",
                "    if false then\n"
                "      match cfg.policy.readablePolicy with",
            ),
        ),
    ),
    DeviceMutant(
        "S33_ENT_HANDLE_IGNORE_ZERO_WCAP",
        "conjunct_drop",
        "§5.4.6.2",
        "Entropy",
        "Bypass `writableCap == 0` guard in `handleEntropyChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "      if writableCap == 0 then\n"
                "        match cfg.policy.zeroCapPolicy with",
                "      if false then\n"
                "        match cfg.policy.zeroCapPolicy with",
            ),
        ),
    ),
    DeviceMutant(
        "S34_ENT_HANDLE_IGNORE_EMPTY_POOL",
        "conjunct_drop",
        "§5.4.6.2",
        "Entropy",
        "Bypass `cfg.pool.isEmpty || n == 0` empty-entropy fault guard in `handleEntropyChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "        if cfg.pool.isEmpty || n == 0 then\n"
                "          .fault s .emptyEntropySource",
                "        if false then\n"
                "          .fault s .emptyEntropySource",
            ),
        ),
    ),
    DeviceMutant(
        "S35_ENT_CLASSIFY_SKIP_ZERO_USED",
        "conjunct_drop",
        "§5.4.6.2",
        "Entropy",
        "Skip `reportedUsedLen == 0` error classification in `classifyEntropyRequestError`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  else if reportedUsedLen == 0 then\n"
                "    some .zeroUsedLen",
                "  else if false then\n"
                "    some .zeroUsedLen",
            ),
        ),
    ),
    DeviceMutant(
        "S36_ENT_EXPLICIT_MUTATE_MEM_ON_REJECT",
        "conjunct_drop",
        "§2.7.5.1",
        "Entropy",
        "Mutate guest `ByteMem` even on rejected request in `execEntropyExplicitFill`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "    { drvReqOk := drvOk, devRespOk := devOk, error := err, mem' := mem, received := [] }",
                "    { drvReqOk := drvOk, devRespOk := devOk, error := err, mem' := writeConsumerStream mem writable payload, received := [] }",
            ),
        ),
    ),
    # --- Bridged (S37..S46) ---
    DeviceMutant(
        "S37_BRG_PCI_COMPLETE_SPLIT_DROP_NEEDS_RESET",
        "conjunct_drop",
        "§2.1.2",
        "Bridged",
        "Drop local `st.needsReset` halt check in `stepPciDeviceCompleteSplit`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      | some (.split st) =>\n"
                "        if st.needsReset then\n"
                "          (ds, .blockedNotOperational)\n"
                "        else\n"
                "          match lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with\n"
                "          | none =>\n"
                "            -- §2.7: delegate unknown completion ID to Phase 1a so queue fault & DEVICE_NEEDS_RESET latch cleanly\n"
                "            let (b', out) := stepPciBridgedQueueOp",
                "      | some (.split st) =>\n"
                "        if false then\n"
                "          (ds, .blockedNotOperational)\n"
                "        else\n"
                "          match lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with\n"
                "          | none =>\n"
                "            -- §2.7: delegate unknown completion ID to Phase 1a so queue fault & DEVICE_NEEDS_RESET latch cleanly\n"
                "            let (b', out) := stepPciBridgedQueueOp",
            ),
        ),
    ),
    DeviceMutant(
        "S38_BRG_PCI_COMPLETE_SPLIT_DROP_IN_ORDER",
        "conjunct_drop",
        "§2.7.9",
        "Bridged",
        "Drop `VIRTIO_F_IN_ORDER` FIFO pre-check before `execDeviceProtocolChain` in `stepPciDeviceCompleteSplit`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "            if st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some headIdx) then\n"
                "              let (b', out) := stepPciBridgedQueueOp",
                "            if false then\n"
                "              let (b', out) := stepPciBridgedQueueOp",
            ),
        ),
    ),
    DeviceMutant(
        "S39_BRG_PCI_COMPLETE_PACKED_DROP_IN_ORDER",
        "conjunct_drop",
        "§2.8.8",
        "Bridged",
        "Drop `VIRTIO_F_IN_ORDER` FIFO pre-check before `execDeviceProtocolChain` in `stepPciDeviceCompletePacked`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "            if st.cfg.features.inOrder && (st.inFlight.head?.map PackedInFlightReq.bufferId != some bufferId) then\n"
                "              let (b', out) := stepPciBridgedQueueOp",
                "            if false then\n"
                "              let (b', out) := stepPciBridgedQueueOp",
            ),
        ),
    ),
    DeviceMutant(
        "S40_BRG_PCI_STEP_DROP_ZERO_CFG_GUARD",
        "conjunct_drop",
        "§2.5",
        "Bridged",
        "Disable 0-byte config-space `deviceUpdateConfig` rejection guard in `stepPciDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      if blockedZeroCfg then\n"
                "        match act with\n"
                "        | .device (.updateConfig offset newBytes) =>\n"
                "          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)\n"
                "        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback\n"
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepPciBridged",
                "      if false then\n"
                "        match act with\n"
                "        | .device (.updateConfig offset newBytes) =>\n"
                "          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)\n"
                "        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback\n"
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepPciBridged",
            ),
        ),
    ),
    DeviceMutant(
        "S41_BRG_PCI_STEP_DROP_PROFILE_FEAT_GUARD",
        "conjunct_drop",
        "§2.2",
        "Bridged",
        "Disable `DeviceProfile` `FEATURES_OK` guard in `stepPciDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepPciBridged",
                "      else if false then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepPciBridged",
            ),
        ),
    ),
    DeviceMutant(
        "S42_BRG_PCI_STEP_SKIP_ON_RESET",
        "conjunct_drop",
        "§2.4",
        "Bridged",
        "Skip `proto.onEvent .reset` hook on `device_status = 0` in `stepPciDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "            if (offset, width) == pciCommonAccess .deviceStatus && val == 0 then\n"
                "              proto.onEvent .reset ds.devState",
                "            if false then\n"
                "              proto.onEvent .reset ds.devState",
            ),
        ),
    ),
    DeviceMutant(
        "S43_BRG_MMIO_COMPLETE_SPLIT_DROP_NEEDS_RESET",
        "conjunct_drop",
        "§2.1.2",
        "Bridged",
        "Drop local `st.needsReset` halt check in `stepMmioDeviceCompleteSplit`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      | some (.split st) =>\n"
                "        if st.needsReset then\n"
                "          (ds, .blockedNotOperational)\n"
                "        else\n"
                "          match lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with\n"
                "          | none =>\n"
                "            -- §2.7: delegate unknown completion ID to Phase 1a so queue fault & DEVICE_NEEDS_RESET latch cleanly\n"
                "            let (b', out) := stepMmioBridgedQueueOp",
                "      | some (.split st) =>\n"
                "        if false then\n"
                "          (ds, .blockedNotOperational)\n"
                "        else\n"
                "          match lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with\n"
                "          | none =>\n"
                "            -- §2.7: delegate unknown completion ID to Phase 1a so queue fault & DEVICE_NEEDS_RESET latch cleanly\n"
                "            let (b', out) := stepMmioBridgedQueueOp",
            ),
        ),
    ),
    DeviceMutant(
        "S44_BRG_MMIO_STEP_DROP_ZERO_CFG_GUARD",
        "conjunct_drop",
        "§2.5",
        "Bridged",
        "Disable 0-byte config-space `deviceUpdateConfig` rejection guard in `stepMmioDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      if blockedZeroCfg then\n"
                "        match act with\n"
                "        | .device (.updateConfig offset newBytes) =>\n"
                "          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)\n"
                "        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback\n"
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepMmioBridged",
                "      if false then\n"
                "        match act with\n"
                "        | .device (.updateConfig offset newBytes) =>\n"
                "          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)\n"
                "        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback\n"
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepMmioBridged",
            ),
        ),
    ),
    DeviceMutant(
        "S45_BRG_MMIO_STEP_DROP_PROFILE_FEAT_GUARD",
        "conjunct_drop",
        "§2.2",
        "Bridged",
        "Disable `DeviceProfile` `FEATURES_OK` guard in `stepMmioDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepMmioBridged",
                "      else if false then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepMmioBridged",
            ),
        ),
    ),
    DeviceMutant(
        "S46_BRG_MMIO_STEP_SKIP_ON_RESET",
        "conjunct_drop",
        "§2.4",
        "Bridged",
        "Skip `proto.onEvent .reset` hook on `Status = 0` in `stepMmioDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "            if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then\n"
                "              proto.onEvent .reset ds.devState",
                "            if false then\n"
                "              proto.onEvent .reset ds.devState",
            ),
        ),
    ),
    # --- EntropyBridged (S47..S52) ---
    DeviceMutant(
        "S47_EBRG_PCI_EFILL_DROP_NEEDS_RESET",
        "conjunct_drop",
        "§2.1.2",
        "EntropyBridged",
        "Drop local `st.needsReset` halt check in `stepEntropyPciExplicitFill` (Split branch)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Runtime.lean",
                "      | some (.split st) =>\n"
                "        if st.needsReset then\n"
                "          (ds, .blockedNotOperational)\n"
                "        else if reqId ≥ U16_MOD then\n"
                "          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation\n"
                "          let (b', cfgIrq) := latchPciDeviceFault",
                "      | some (.split st) =>\n"
                "        if false then\n"
                "          (ds, .blockedNotOperational)\n"
                "        else if reqId ≥ U16_MOD then\n"
                "          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation\n"
                "          let (b', cfgIrq) := latchPciDeviceFault",
            ),
        ),
    ),
    DeviceMutant(
        "S48_EBRG_PCI_EFILL_DROP_U16_OVERFLOW",
        "conjunct_drop",
        "§2.7.8.2",
        "EntropyBridged",
        "Drop `reqId ≥ U16_MOD` non-truncating guard in `stepEntropyPciExplicitFill`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Runtime.lean",
                "        else if reqId ≥ U16_MOD then\n"
                "          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation\n"
                "          let (b', cfgIrq) := latchPciDeviceFault",
                "        else if false then\n"
                "          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation\n"
                "          let (b', cfgIrq) := latchPciDeviceFault",
            ),
        ),
    ),
    DeviceMutant(
        "S49_EBRG_PCI_EFILL_DROP_IN_ORDER",
        "conjunct_drop",
        "§2.7.9",
        "EntropyBridged",
        "Drop `VIRTIO_F_IN_ORDER` FIFO pre-check in `stepEntropyPciExplicitFill` (Split branch)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Runtime.lean",
                "            if st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some req.headIdx) then\n"
                "              let (b', out) := stepPciBridgedQueueOp",
                "            if false then\n"
                "              let (b', out) := stepPciBridgedQueueOp",
            ),
        ),
    ),
    DeviceMutant(
        "S50_EBRG_MMIO_EFILL_DROP_NEEDS_RESET",
        "conjunct_drop",
        "§2.1.2",
        "EntropyBridged",
        "Drop local `st.needsReset` halt check in `stepEntropyMmioExplicitFill` (Split branch)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Runtime.lean",
                "      | some (.split st) =>\n"
                "        if st.needsReset then\n"
                "          (ds, .blockedNotOperational)\n"
                "        else if reqId ≥ U16_MOD then\n"
                "          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation\n"
                "          let (b', cfgIrq) := latchMmioDeviceFault",
                "      | some (.split st) =>\n"
                "        if false then\n"
                "          (ds, .blockedNotOperational)\n"
                "        else if reqId ≥ U16_MOD then\n"
                "          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation\n"
                "          let (b', cfgIrq) := latchMmioDeviceFault",
            ),
        ),
    ),
    DeviceMutant(
        "S51_EBRG_MMIO_EFILL_DROP_U16_OVERFLOW",
        "conjunct_drop",
        "§2.7.8.2",
        "EntropyBridged",
        "Drop `reqId ≥ U16_MOD` non-truncating guard in `stepEntropyMmioExplicitFill`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Runtime.lean",
                "        else if reqId ≥ U16_MOD then\n"
                "          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation\n"
                "          let (b', cfgIrq) := latchMmioDeviceFault",
                "        else if false then\n"
                "          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation\n"
                "          let (b', cfgIrq) := latchMmioDeviceFault",
            ),
        ),
    ),
    DeviceMutant(
        "S52_EBRG_MMIO_EFILL_DROP_IN_ORDER",
        "conjunct_drop",
        "§2.8.8",
        "EntropyBridged",
        "Drop `VIRTIO_F_IN_ORDER` FIFO pre-check in `stepEntropyMmioExplicitFill` (Packed branch)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Runtime.lean",
                "            if st.cfg.features.inOrder && (st.inFlight.head?.map PackedInFlightReq.bufferId != some req.bufferId) then\n"
                "              let (b', out) := stepMmioBridgedQueueOp",
                "            if false then\n"
                "              let (b', out) := stepMmioBridgedQueueOp",
            ),
        ),
    ),
    # --- §5.3 Console & ConsoleBridged Conjunct Drops (S53..S66) ---
    DeviceMutant(
        "S53_CON_DEVICE_ADD_DROP_BOUNDS",
        "conjunct_drop",
        "§5.3.6.2.1",
        "Console",
        "Drop `pid.toNat < st.maxNrPorts` bound in `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
                "    true && !consolePortExists st.ports pid.toNat",
            ),
        ),
    ),
    DeviceMutant(
        "S54_CON_DEVICE_ADD_DROP_DUP_CHECK",
        "conjunct_drop",
        "§5.3.6.2.1",
        "Console",
        "Drop `!consolePortExists st.ports pid.toNat` duplicate-port guard in `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
                "    decide (pid.toNat < st.maxNrPorts) && true",
            ),
        ),
    ),
    DeviceMutant(
        "S55_CON_PORT_NAME_DROP_NUL_CHECK",
        "conjunct_drop",
        "§5.3.6.2",
        "Console",
        "Drop NUL-byte rejection in `decodeConsoleControlMsg?` for `PORT_NAME`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "        if tail.any (fun b => b == 0) then none else some (.portName hdr.id tail)",
                "        if false then none else some (.portName hdr.id tail)",
            ),
        ),
    ),
    DeviceMutant(
        "S56_CBRG_PCI_EMERG_DROP_FEAT_CHECK",
        "conjunct_drop",
        "§5.3.5.1",
        "ConsoleBridged",
        "Drop `VIRTIO_CONSOLE_F_EMERG_WRITE` feature gate in `stepConsolePciEmergWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Runtime.lean",
                "  else if !hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE then\n"
                "    (ds, .rejectedFeatureNotOffered)",
                "  else if false then\n"
                "    (ds, .rejectedFeatureNotOffered)",
            ),
        ),
    ),
    DeviceMutant(
        "S57_CON_DEVICE_ADD_DROP_DEV_READY",
        "conjunct_drop",
        "§5.3.5",
        "Console",
        "Drop `st.driverDeviceReady` gate on `DEVICE_ADD` in `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && true &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
            ),
        ),
    ),
    DeviceMutant(
        "S58_CON_DEVICE_ADD_DROP_MULTIPORT",
        "conjunct_drop",
        "§5.3.5",
        "Console",
        "Drop `st.multiport` gate on `DEVICE_ADD` in `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
                "  | .deviceAdd pid =>\n"
                "    true && st.driverDeviceReady &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
            ),
        ),
    ),
    DeviceMutant(
        "S59_CON_PORT_NAME_DROP_PORT_READY",
        "conjunct_drop",
        "§5.3.5",
        "Console",
        "Drop `PORT_READY` requirement on `PORT_NAME` in `consoleDeviceControlEmitCheck` (replace with existence-only check)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    consolePortDriverReady st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    consolePortExists st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))",
            ),
        ),
    ),
    DeviceMutant(
        "S60_CON_CONSOLE_PORT_DROP_PORT_READY",
        "conjunct_drop",
        "§5.3.5",
        "Console",
        "Drop `PORT_READY` requirement on `CONSOLE_PORT` in `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .consolePort pid _ => -- §5.3.5/§5.3.6.2: boolean console flag is unrestricted once port is driver-ready\n"
                "    st.multiport && st.driverDeviceReady && consolePortDriverReady st.ports pid.toNat",
                "  | .consolePort pid _ => -- §5.3.5/§5.3.6.2: boolean console flag is unrestricted once port is driver-ready\n"
                "    st.multiport && st.driverDeviceReady && consolePortExists st.ports pid.toNat",
            ),
        ),
    ),
    DeviceMutant(
        "S61_CON_RESIZE_DROP_IS_CONSOLE",
        "conjunct_drop",
        "§5.3.6.2",
        "Console",
        "Drop `p.isConsole` check on `RESIZE` in `consolePortIsReadyConsole`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "def consolePortIsReadyConsole (ports : List ConsolePortState) (portId : Nat) : Bool :=\n"
                "  match lookupConsolePort ports portId with\n"
                "  | some p => p.driverReady && p.isConsole\n"
                "  | none   => false",
                "def consolePortIsReadyConsole (ports : List ConsolePortState) (portId : Nat) : Bool :=\n"
                "  match lookupConsolePort ports portId with\n"
                "  | some p => p.driverReady\n"
                "  | none   => false",
            ),
        ),
    ),
    DeviceMutant(
        "S62_CON_DRV_PORT_OPEN_DROP_PORT_READY",
        "conjunct_drop",
        "§5.3.6.2",
        "Console",
        "Drop `p.driverReady` check on driver `PORT_OPEN` in `applyConsoleDriverControl`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "      | some p =>\n"
                "        if !p.driverReady then none",
                "      | some p =>\n"
                "        if false then none",
            ),
        ),
    ),
    DeviceMutant(
        "S63_CON_HANDLE_TX_DROP_ZERO_LEN_WRITABLE",
        "conjunct_drop",
        "§5.3.6.1",
        "Console",
        "Ignore zero-length device-writable descriptors (`hasWritableDesc`) in `handleConsoleChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "    let writableBad :=\n"
                "      if cfg.policy.zeroLenDirIsViolation then hasWritableDesc else writableCap > 0",
                "    let writableBad :=\n"
                "      writableCap > 0",
            ),
        ),
    ),
    DeviceMutant(
        "S64_CON_HANDLE_RX_DROP_HOST_OPEN",
        "conjunct_drop",
        "§5.3.6.2",
        "Console",
        "Drop `p.hostOpen` gate on `receiveq` data delivery in `handleConsoleChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "          if !(p.driverReady && p.hostOpen) then\n"
                "            .complete { st with requestsServed := st.requestsServed + 1 } []",
                "          if !p.driverReady then\n"
                "            .complete { st with requestsServed := st.requestsServed + 1 } []",
            ),
        ),
    ),
    DeviceMutant(
        "S65_CON_HANDLE_TX_DROP_GUEST_OPEN",
        "conjunct_drop",
        "§5.3.6.2",
        "Console",
        "Drop `p.guestOpen` gate on `transmitq` data consumption in `handleConsoleChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "          if !(p.driverReady && p.guestOpen) then\n"
                "            .complete { st with requestsServed := st.requestsServed + 1 } []",
                "          if !p.driverReady then\n"
                "            .complete { st with requestsServed := st.requestsServed + 1 } []",
            ),
        ),
    ),
    DeviceMutant(
        "S66_CBRG_MMIO_EMERG_DROP_FEAT_CHECK",
        "conjunct_drop",
        "§5.3.5.1",
        "ConsoleBridged",
        "Drop `VIRTIO_CONSOLE_F_EMERG_WRITE` feature gate in `stepConsoleMmioEmergWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Runtime.lean",
                "  else if !hasFeatureBit mmioCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE then\n"
                "    (ds, .rejectedFeatureNotOffered)",
                "  else if false then\n"
                "    (ds, .rejectedFeatureNotOffered)",
            ),
        ),
    ),
    DeviceMutant(
        "S67_CON_CONFIGURE_IGNORE_MULTIPORT_BIT",
        "conjunct_drop",
        "§5.3.3",
        "Console",
        "Drop negotiated `VIRTIO_CONSOLE_F_MULTIPORT` check in `configureConsoleFeatures`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  let mpActive := cfg.multiport && hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT",
                "  let mpActive := cfg.multiport",
            ),
        ),
    ),
    DeviceMutant(
        "S68_CBRG_MMIO_EMERG_DROP_PLACEHOLDER_CHECK",
        "conjunct_drop",
        "§4.2.2.2",
        "ConsoleBridged",
        "Drop `deviceId == MMIO_DEVICE_ID_PLACEHOLDER` check in `stepConsoleMmioEmergWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Runtime.lean",
                "  if mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then\n"
                "    (ds, .rejectedPlaceholderDevice)",
                "  if false then\n"
                "    (ds, .rejectedPlaceholderDevice)",
            ),
        ),
    ),
    DeviceMutant(
        "S69_CBRG_PCI_DROP_RO_CONFIG_GUARD",
        "conjunct_drop",
        "§5.3.4",
        "ConsoleBridged",
        "Drop read-only `cols`/`rows`/`max_nr_ports` config guard in `consoleOnConfigWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  else if cfgOff < consoleConfigLayout.offsetOf .emergWr (by decide) then\n"
                "    .rejectReadOnly",
                "  else if false then\n"
                "    .rejectReadOnly",
            ),
        ),
    ),
    DeviceMutant(
        "S70_COMMON_WF_DROP_MIN_QUEUES_POS",
        "conjunct_drop",
        "§2.6",
        "Common",
        "Drop `0 < p.minQueues` positivity check in `DeviceProfile.wellFormed`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&\n"
                "  decide (0 < p.minQueues) &&",
                "  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&\n"
                "  true &&",
            ),
        ),
    ),
    DeviceMutant(
        "S71_COMMON_EXEC_DROP_CANSTART_DEFER",
        "conjunct_drop",
        "§5",
        "Common",
        "Drop `proto.canStart` deferral check in `execDeviceProtocolChain`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  if !proto.canStart st qIdx then\n"
                "    .deferred st mem",
                "  if false then\n"
                "    .deferred st mem",
            ),
        ),
    ),
    DeviceMutant(
        "S72_COMMON_PCI_CFG_WRITE_DROP_SUSPEND_GUARD",
        "conjunct_drop",
        "§3.4.1",
        "Common",
        "Drop central `VIRTIO_STATUS_SUSPEND` guard on `.handled dev' none` in `stepPciDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "            | .handled dev' none =>\n"
                "              if statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND then\n"
                "                some (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)",
                "            | .handled dev' none =>\n"
                "              if false then\n"
                "                some (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)",
            ),
        ),
    ),
    DeviceMutant(
        "S73_COMMON_APPLY_QUEUE_MASK_NOOP",
        "conjunct_drop",
        "§3.1.1",
        "Common",
        "Make `applyQueueFeatureMask` leave disallowed queue slots enabled instead of zeroing `maxSize`/`size`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "def applyQueueFeatureMask (allow : Nat → Bool) (qs : List QueueSlotConfig) :\n"
                "    List QueueSlotConfig :=\n"
                "  qs.mapIdx fun idx q =>\n"
                "    if allow idx then q else { q with maxSize := 0, size := 0 }",
                "def applyQueueFeatureMask (allow : Nat → Bool) (qs : List QueueSlotConfig) :\n"
                "    List QueueSlotConfig :=\n"
                "  qs.mapIdx fun idx q =>\n"
                "    if allow idx then q else q",
            ),
        ),
    ),
)

PAIRED_CLAUSE_MUTANTS: Tuple[DeviceMutant, ...] = (
    # --- Common: Feature Validation Paired Bool + Prop (P01..P08) ---
    DeviceMutant(
        "P01_PAIR_OFFERED_DROP_VERSION1",
        "paired_clause",
        "§6.2",
        "Common",
        "Symmetrically drop `VIRTIO_F_VERSION_1` in BOTH `DeviceProfile.offeredFeaturesValid` and `{DeviceProfileOfferedFeaturesProp,EntropyOfferedFeaturesValid}`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  hasFeatureBit offered VIRTIO_F_VERSION_1 &&\n"
                "  p.featureMaskValid kind offered sriovCap &&",
                "  hasFeatureBit (offered ||| featureBit VIRTIO_F_VERSION_1) VIRTIO_F_VERSION_1 &&\n"
                "  p.featureMaskValid kind offered sriovCap &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  offers_version_1 : hasFeatureBit offered VIRTIO_F_VERSION_1 = true",
                "  offers_version_1 : hasFeatureBit (offered ||| featureBit VIRTIO_F_VERSION_1) VIRTIO_F_VERSION_1 = true",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  offers_version_1      : hasFeatureBit offered VIRTIO_F_VERSION_1 = true",
                "  offers_version_1      : hasFeatureBit (offered ||| featureBit VIRTIO_F_VERSION_1) VIRTIO_F_VERSION_1 = true",
            ),
        ),
    ),
    DeviceMutant(
        "P02_PAIR_TRANS_RESERVED_ALLOW_PCI_ON_MMIO",
        "paired_clause",
        "§6",
        "Common",
        "Symmetrically permit PCI-only reserved features on MMIO in `transportReservedFeaturesMask` (shared by BOTH Bool and Prop feature specs)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  | .mmio => commonReserved",
                "  | .mmio => commonReserved ||| pciOnly",
            ),
        ),
    ),
    DeviceMutant(
        "P03_PAIR_TRANS_RESERVED_DROP_SRIOV_CAP",
        "paired_clause",
        "§6.2",
        "Common",
        "Symmetrically ignore `sriovCap` in `transportReservedFeaturesMask` (shared by BOTH Bool and Prop feature specs)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "    (if sriovCap then featureBit VIRTIO_F_SR_IOV else 0) |||",
                "    featureBit VIRTIO_F_SR_IOV |||",
            ),
        ),
    ),
    DeviceMutant(
        "P04_PAIR_TRANS_RESERVED_ALLOW_DEV_BIT_0",
        "paired_clause",
        "§5.4.3",
        "Common",
        "Symmetrically include device-specific bit `0` in `transportReservedFeaturesMask` (shared by BOTH Bool and Prop feature specs)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "    featureBit VIRTIO_F_RING_RESET",
                "    featureBit VIRTIO_F_RING_RESET ||| 1",
            ),
        ),
    ),
    DeviceMutant(
        "P05_PAIR_TRANS_RESERVED_ALLOW_DEV_BIT_50",
        "paired_clause",
        "§5.4.3",
        "Common",
        "Symmetrically include high device-specific bit `50` in `transportReservedFeaturesMask` (shared by BOTH Bool and Prop feature specs)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "    featureBit VIRTIO_F_RING_RESET",
                "    featureBit VIRTIO_F_RING_RESET ||| featureBit 50",
            ),
        ),
    ),
    DeviceMutant(
        "P06_PAIR_TRANS_RESERVED_ALLOW_BIT_128",
        "paired_clause",
        "§2.2",
        "Common",
        "Symmetrically include reserved bit `128` in `transportReservedFeaturesMask` (shared by BOTH Bool and Prop feature specs)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "    featureBit VIRTIO_F_RING_RESET",
                "    featureBit VIRTIO_F_RING_RESET ||| featureBit 128",
            ),
        ),
    ),
    DeviceMutant(
        "P07_PAIR_ACCEPTED_DROP_VERSION1",
        "paired_clause",
        "§6.1",
        "Common",
        "Symmetrically drop `VIRTIO_F_VERSION_1` in BOTH `DeviceProfile.acceptedFeaturesValid` and `{DeviceProfileAcceptedFeaturesProp,EntropyAcceptedFeaturesValid}`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  hasFeatureBit accepted VIRTIO_F_VERSION_1 &&\n"
                "  ((accepted &&& offered) == accepted) &&",
                "  hasFeatureBit (accepted ||| featureBit VIRTIO_F_VERSION_1) VIRTIO_F_VERSION_1 &&\n"
                "  ((accepted &&& offered) == accepted) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  accepts_version_1 : hasFeatureBit accepted VIRTIO_F_VERSION_1 = true",
                "  accepts_version_1 : hasFeatureBit (accepted ||| featureBit VIRTIO_F_VERSION_1) VIRTIO_F_VERSION_1 = true",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  accepts_version_1     : hasFeatureBit accepted VIRTIO_F_VERSION_1 = true",
                "  accepts_version_1     : hasFeatureBit (accepted ||| featureBit VIRTIO_F_VERSION_1) VIRTIO_F_VERSION_1 = true",
            ),
        ),
    ),
    DeviceMutant(
        "P08_PAIR_ACCEPTED_DROP_SUBSET",
        "paired_clause",
        "§2.2.1",
        "Common",
        "Symmetrically drop `accepted ⊆ offered` in BOTH `DeviceProfile.acceptedFeaturesValid` and `{DeviceProfileAcceptedFeaturesProp,EntropyAcceptedFeaturesValid}`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  ((accepted &&& offered) == accepted) &&\n"
                "  p.featureMaskValid kind accepted sriovCap &&",
                "  ((accepted &&& (offered ||| accepted)) == accepted) &&\n"
                "  p.featureMaskValid kind accepted sriovCap &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  subset_of_offered : (accepted &&& offered) = accepted",
                "  subset_of_offered : (accepted &&& (offered ||| accepted)) = accepted",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  subset_of_offered     : (accepted &&& offered) = accepted",
                "  subset_of_offered     : (accepted &&& (offered ||| accepted)) = accepted",
            ),
        ),
    ),
    # --- Common: Queue Count Paired Bool + Prop (P09..P13) ---
    DeviceMutant(
        "P09_PAIR_QCOUNT_DROP_MIN_QUEUES",
        "paired_clause",
        "§5",
        "Common",
        "Symmetrically relax `p.minQueues ≤ queueMaxSizes.length` in BOTH `DeviceProfile.queueCountValid` and `DeviceProfileQueueCountProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.minQueues ≤ queueMaxSizes.length) &&",
                "  decide (0 ≤ queueMaxSizes.length) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  has_min_queues : p.minQueues ≤ queueMaxSizes.length",
                "  has_min_queues : 0 ≤ queueMaxSizes.length",
            ),
        ),
    ),
    DeviceMutant(
        "P10_PAIR_QCOUNT_DROP_U16_CAP",
        "paired_clause",
        "§2.6",
        "Common",
        "Symmetrically relax `queueMaxSizes.length ≤ U16_MOD` in BOTH `DeviceProfile.queueCountValid` and `DeviceProfileQueueCountProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (queueMaxSizes.length ≤ U16_MOD) &&",
                "  decide (0 ≤ U16_MOD) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  within_u16_cap : queueMaxSizes.length ≤ U16_MOD",
                "  within_u16_cap : 0 ≤ U16_MOD",
            ),
        ),
    ),
    DeviceMutant(
        "P11_PAIR_QCOUNT_DROP_MAX_QUEUES",
        "paired_clause",
        "§5",
        "Common",
        "Symmetrically relax `queueMaxSizes.length ≤ maxQ` to `≤ maxQ + 1` in BOTH `DeviceProfile.queueCountValid` and `DeviceProfileQueueCountProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "   | some maxQ => decide (queueMaxSizes.length ≤ maxQ)) &&",
                "   | some maxQ => decide (queueMaxSizes.length ≤ maxQ + 1)) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  within_max_queues : ∀ maxQ, p.maxQueues = some maxQ → queueMaxSizes.length ≤ maxQ",
                "  within_max_queues : ∀ maxQ, p.maxQueues = some maxQ → queueMaxSizes.length ≤ maxQ + 1",
            ),
        ),
    ),
    DeviceMutant(
        "P12_PAIR_QCOUNT_DROP_REQ_NONZERO",
        "paired_clause",
        "§5",
        "Common",
        "Symmetrically relax `0 < sz` to `0 ≤ sz` in BOTH `DeviceProfile.queueCountValid` and `DeviceProfileQueueCountProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  (queueMaxSizes.take p.minQueues).all (fun sz => decide (0 < sz)) &&",
                "  (queueMaxSizes.take p.minQueues).all (fun sz => decide (0 ≤ sz)) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "    ∀ (i : Nat), i < p.minQueues → ∀ sz, queueMaxSizes[i]? = some sz → 0 < sz",
                "    ∀ (i : Nat), i < p.minQueues → ∀ sz, queueMaxSizes[i]? = some sz → 0 ≤ sz",
            ),
        ),
    ),
    DeviceMutant(
        "P13_PAIR_QCOUNT_DROP_MAX_SIZE",
        "paired_clause",
        "§2.7",
        "Common",
        "Symmetrically relax `sz ≤ MAX_QUEUE_SIZE` in BOTH `DeviceProfile.queueCountValid` and `DeviceProfileQueueCountProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  queueMaxSizes.all (fun sz => decide (sz ≤ MAX_QUEUE_SIZE))",
                "  queueMaxSizes.all (fun sz => decide (0 ≤ sz))",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  all_queues_bounded : ∀ sz ∈ queueMaxSizes, sz ≤ MAX_QUEUE_SIZE",
                "  all_queues_bounded : ∀ sz ∈ queueMaxSizes, 0 ≤ sz",
            ),
        ),
    ),
    # --- Common: PCI & MMIO Config Paired Bool + Prop (P14..P21) ---
    DeviceMutant(
        "P14_PAIR_PCICFG_DROP_NONZERO_DEVID",
        "paired_clause",
        "§5",
        "Common",
        "Symmetrically relax `p.deviceId ≠ VIRTIO_DEV_ID_RESERVED` in BOTH `DeviceProfile.pciConfigValid` and `DeviceProfilePciConfigProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&\n"
                "  p.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&",
                "  decide (0 ≤ p.deviceId) &&\n"
                "  p.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  valid_device_id      : p.deviceId ≠ VIRTIO_DEV_ID_RESERVED",
                "  valid_device_id      : 0 ≤ p.deviceId",
            ),
        ),
    ),
    DeviceMutant(
        "P15_PAIR_PCICFG_DROP_SPLIT_POW2",
        "paired_clause",
        "§4.1.4.3.1",
        "Common",
        "Symmetrically relax `isPowerOfTwo sz` in BOTH `DeviceProfile.pciConfigValid` and `DeviceProfilePciConfigProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  cfg.queueMaxSizes.all (fun sz => (sz == 0) || offersPacked || isPowerOfTwo sz) &&",
                "  cfg.queueMaxSizes.all (fun sz => (sz == 0) || offersPacked || decide (0 ≤ sz)) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "      sz = 0 ∨ hasFeatureBit cfg.offeredFeatures VIRTIO_F_RING_PACKED = true ∨ isPowerOfTwo sz = true",
                "      sz = 0 ∨ hasFeatureBit cfg.offeredFeatures VIRTIO_F_RING_PACKED = true ∨ 0 ≤ sz",
            ),
        ),
    ),
    DeviceMutant(
        "P16_PAIR_PCICFG_DROP_MIN_CFG",
        "paired_clause",
        "§2.5",
        "Common",
        "Symmetrically relax `p.minConfigSpaceSize ≤ cfg.configSpaceSize` in BOTH `DeviceProfile.pciConfigValid` and `DeviceProfilePciConfigProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.minConfigSpaceSize ≤ cfg.configSpaceSize) &&\n"
                "  (p.hasConfigSpace || (cfg.configSpaceSize == 0)) &&\n"
                "  pciNotifyCapWF",
                "  decide (0 ≤ cfg.configSpaceSize) &&\n"
                "  (p.hasConfigSpace || (cfg.configSpaceSize == 0)) &&\n"
                "  pciNotifyCapWF",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  config_min_size      : p.minConfigSpaceSize ≤ cfg.configSpaceSize",
                "  config_min_size      : 0 ≤ cfg.configSpaceSize",
            ),
        ),
    ),
    DeviceMutant(
        "P17_PAIR_PCICFG_DROP_NO_EXTRA_CFG",
        "paired_clause",
        "§2.5",
        "Common",
        "Symmetrically relax `cfg.configSpaceSize == 0` in BOTH `DeviceProfile.pciConfigValid` and `DeviceProfilePciConfigProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  (p.hasConfigSpace || (cfg.configSpaceSize == 0)) &&\n"
                "  pciNotifyCapWF",
                "  (p.hasConfigSpace || decide (0 ≤ cfg.configSpaceSize)) &&\n"
                "  pciNotifyCapWF",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  no_extra_config      : p.hasConfigSpace = true ∨ cfg.configSpaceSize = 0",
                "  no_extra_config      : p.hasConfigSpace = true ∨ 0 ≤ cfg.configSpaceSize",
            ),
        ),
    ),
    DeviceMutant(
        "P18_PAIR_MMIOCFG_DROP_NONZERO_DEVID",
        "paired_clause",
        "§4.2.2",
        "Common",
        "Symmetrically relax `p.deviceId ≠ VIRTIO_DEV_ID_RESERVED` in BOTH `DeviceProfile.mmioConfigValid` and `DeviceProfileMmioConfigProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&\n"
                "  decide (cfg.deviceId.toNat = p.deviceId) &&",
                "  decide (0 ≤ p.deviceId) &&\n"
                "  decide (cfg.deviceId.toNat = p.deviceId) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  valid_device_id  : p.deviceId ≠ VIRTIO_DEV_ID_RESERVED",
                "  valid_device_id  : 0 ≤ p.deviceId",
            ),
        ),
    ),
    DeviceMutant(
        "P19_PAIR_MMIOCFG_DROP_DEVID_MATCH",
        "paired_clause",
        "§4.2.2",
        "Common",
        "Symmetrically relax `cfg.deviceId = p.deviceId` in BOTH `DeviceProfile.mmioConfigValid` and `DeviceProfileMmioConfigProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (cfg.deviceId.toNat = p.deviceId) &&",
                "  decide (0 ≤ cfg.deviceId.toNat) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  device_id_match  : cfg.deviceId.toNat = p.deviceId",
                "  device_id_match  : 0 ≤ cfg.deviceId.toNat",
            ),
        ),
    ),
    DeviceMutant(
        "P20_PAIR_MMIOCFG_DROP_MIN_CFG",
        "paired_clause",
        "§2.5",
        "Common",
        "Symmetrically relax `p.minConfigSpaceSize ≤ cfg.configSpaceSize` in BOTH `DeviceProfile.mmioConfigValid` and `DeviceProfileMmioConfigProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  p.queueCountValid cfg.queueMaxSizes &&\n"
                "  decide (p.minConfigSpaceSize ≤ cfg.configSpaceSize) &&\n"
                "  (p.hasConfigSpace || (cfg.configSpaceSize == 0))",
                "  p.queueCountValid cfg.queueMaxSizes &&\n"
                "  decide (0 ≤ cfg.configSpaceSize) &&\n"
                "  (p.hasConfigSpace || (cfg.configSpaceSize == 0))",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  config_min_size  : p.minConfigSpaceSize ≤ cfg.configSpaceSize",
                "  config_min_size  : 0 ≤ cfg.configSpaceSize",
            ),
        ),
    ),
    DeviceMutant(
        "P21_PAIR_MMIOCFG_DROP_NO_EXTRA_CFG",
        "paired_clause",
        "§2.5",
        "Common",
        "Symmetrically relax `cfg.configSpaceSize == 0` in BOTH `DeviceProfile.mmioConfigValid` and `DeviceProfileMmioConfigProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  decide (p.minConfigSpaceSize ≤ cfg.configSpaceSize) &&\n"
                "  (p.hasConfigSpace || (cfg.configSpaceSize == 0))\n\n"
                "end DeviceProfile",
                "  decide (p.minConfigSpaceSize ≤ cfg.configSpaceSize) &&\n"
                "  (p.hasConfigSpace || ((cfg.configSpaceSize &&& cfg.configSpaceSize) == cfg.configSpaceSize))\n\n"
                "end DeviceProfile",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  no_extra_config  : p.hasConfigSpace = true ∨ cfg.configSpaceSize = 0",
                "  no_extra_config  : p.hasConfigSpace = true ∨ (cfg.configSpaceSize &&& cfg.configSpaceSize) = cfg.configSpaceSize",
            ),
        ),
    ),
    # --- Entropy: Paired Bool + Prop & Profile Constants (P22..P26) ---
    DeviceMutant(
        "P22_PAIR_ENT_BATCH_SKIP_ALLOW_PARTIAL",
        "paired_clause",
        "§2.7.9",
        "Entropy",
        "Symmetrically relax `bytesWritten = writableCap` to `bytesWritten ≤ writableCap` in BOTH `entropyInOrderBatchSkipAllowed` and `EntropyInOrderBatchSkipOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  decide (bytesWritten = writableCap) &&\n"
                "  decide (1 ≤ bytesWritten) &&",
                "  decide (bytesWritten ≤ writableCap) &&\n"
                "  decide (1 ≤ bytesWritten) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  complete_fill     : bytesWritten = writableCap",
                "  complete_fill     : bytesWritten ≤ writableCap",
            ),
        ),
    ),
    DeviceMutant(
        "P23_PAIR_ENT_DEVID_CONST_RELAX",
        "paired_clause",
        "§5.4.1",
        "Entropy",
        "Symmetrically change `VIRTIO_DEV_ID_ENTROPY` from `4` to `0` across executable & declarative Entropy specs",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "def VIRTIO_DEV_ID_ENTROPY : Nat := 4",
                "def VIRTIO_DEV_ID_ENTROPY : Nat := 0",
            ),
        ),
    ),
    DeviceMutant(
        "P24_PAIR_ENT_REQUESTQ_CONST_RELAX",
        "paired_clause",
        "§5.4.2",
        "Entropy",
        "Symmetrically change `ENTROPY_REQUESTQ` from `0` to `1` across executable & declarative Entropy specs",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "def ENTROPY_REQUESTQ : Nat := 0",
                "def ENTROPY_REQUESTQ : Nat := 1",
            ),
        ),
    ),
    DeviceMutant(
        "P25_PAIR_ENT_NUM_QUEUES_CONST_RELAX",
        "paired_clause",
        "§5.4.2",
        "Entropy",
        "Symmetrically change `ENTROPY_NUM_QUEUES` from `1` to `2` across executable & declarative Entropy specs",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "def ENTROPY_NUM_QUEUES : Nat := 1",
                "def ENTROPY_NUM_QUEUES : Nat := 2",
            ),
        ),
    ),
    DeviceMutant(
        "P26_PAIR_ENT_HAS_CFG_SPACE_TRUE",
        "paired_clause",
        "§5.4.4",
        "Entropy",
        "Symmetrically set `entropyProfile.hasConfigSpace := true` across executable & declarative Entropy specs",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "    minConfigSpaceSize    := 0\n"
                "    hasConfigSpace        := false }",
                "    minConfigSpaceSize    := 0\n"
                "    hasConfigSpace        := true }",
            ),
        ),
    ),
    # --- §5.3 Console Paired Bool + Prop Relaxations (P27..P34) ---
    DeviceMutant(
        "P27_PAIR_CON_DEVICE_ADD_DROP_BOUNDS",
        "paired_clause",
        "§5.3.6.2.1",
        "Console",
        "Symmetrically drop `pid.toNat < st.maxNrPorts` in BOTH `ConsoleDeviceControlEmitValid` and `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    pid.toNat < st.maxNrPorts ∧ consolePortExists st.ports pid.toNat = false",
                "  | .deviceAdd pid =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    consolePortExists st.ports pid.toNat = false",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    !consolePortExists st.ports pid.toNat",
            ),
        ),
    ),
    DeviceMutant(
        "P28_PAIR_CON_DEVICE_ADD_DROP_DUP",
        "paired_clause",
        "§5.3.6.2.1",
        "Console",
        "Symmetrically drop duplicate-port check in BOTH `ConsoleDeviceControlEmitValid` and `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    pid.toNat < st.maxNrPorts ∧ consolePortExists st.ports pid.toNat = false",
                "  | .deviceAdd pid =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    pid.toNat < st.maxNrPorts",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    decide (pid.toNat < st.maxNrPorts)",
            ),
        ),
    ),
    DeviceMutant(
        "P29_PAIR_CON_DEVICE_ADD_DROP_DEV_READY",
        "paired_clause",
        "§5.3.5",
        "Console",
        "Symmetrically drop `st.driverDeviceReady` gate on `DEVICE_ADD` in BOTH `ConsoleDeviceControlEmitValid` and `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    pid.toNat < st.maxNrPorts ∧ consolePortExists st.ports pid.toNat = false",
                "  | .deviceAdd pid =>\n"
                "    st.multiport = true ∧\n"
                "    pid.toNat < st.maxNrPorts ∧ consolePortExists st.ports pid.toNat = false",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
                "  | .deviceAdd pid =>\n"
                "    st.multiport &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
            ),
        ),
    ),
    DeviceMutant(
        "P30_PAIR_CON_PORT_NAME_DROP_PORT_READY",
        "paired_clause",
        "§5.3.5",
        "Console",
        "Symmetrically weaken `PORT_NAME` from `PORT_READY` to existence-only in BOTH `ConsoleDeviceControlEmitValid` and `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    (∃ p, lookupConsolePort st.ports pid.toNat = some p ∧ p.driverReady = true) ∧\n"
                "    (∀ b ∈ nameBytes, b ≠ 0)",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    consolePortExists st.ports pid.toNat = true ∧\n"
                "    (∀ b ∈ nameBytes, b ≠ 0)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    consolePortDriverReady st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    consolePortExists st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))",
            ),
        ),
    ),
    DeviceMutant(
        "P31_PAIR_CON_PORT_NAME_DROP_NUL",
        "paired_clause",
        "§5.3.6.2",
        "Console",
        "Symmetrically drop NUL-byte prohibition on `PORT_NAME` in BOTH `ConsoleDeviceControlEmitValid` and `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    (∃ p, lookupConsolePort st.ports pid.toNat = some p ∧ p.driverReady = true) ∧\n"
                "    (∀ b ∈ nameBytes, b ≠ 0)",
                "  | .portName pid _ =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    (∃ p, lookupConsolePort st.ports pid.toNat = some p ∧ p.driverReady = true)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    consolePortDriverReady st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))",
                "  | .portName pid _ =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    consolePortDriverReady st.ports pid.toNat",
            ),
        ),
    ),
    DeviceMutant(
        "P32_PAIR_CON_DEVICE_REMOVE_DROP_EXISTS",
        "paired_clause",
        "§5.3.6.2.1",
        "Console",
        "Symmetrically drop port-existence check on `DEVICE_REMOVE` in BOTH `ConsoleDeviceControlEmitValid` and `consoleDeviceControlEmitCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceRemove pid =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true ∧\n"
                "    consolePortExists st.ports pid.toNat = true",
                "  | .deviceRemove _ =>\n"
                "    st.multiport = true ∧ st.driverDeviceReady = true",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceRemove pid =>\n"
                "    st.multiport && st.driverDeviceReady && consolePortExists st.ports pid.toNat",
                "  | .deviceRemove _ =>\n"
                "    st.multiport && st.driverDeviceReady",
            ),
        ),
    ),
    DeviceMutant(
        "P33_PAIR_CON_ALLOW_UNDEF_BIT3",
        "paired_clause",
        "§5.3.3",
        "Console",
        "Symmetrically permit undefined device-specific bit `3` in `consoleDefinedFeaturesMask` (shared by Bool and Prop feature specs)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  featureBit VIRTIO_CONSOLE_F_EMERG_WRITE",
                "  featureBit VIRTIO_CONSOLE_F_EMERG_WRITE ||| featureBit 3",
            ),
        ),
    ),
    DeviceMutant(
        "P34_PAIR_CON_RX_REQ_ALLOW_ZERO_WCAP",
        "paired_clause",
        "§5.3.6.1",
        "Console",
        "Symmetrically weaken `0 < totalRangeBytes writable` to `0 ≤ totalRangeBytes writable` in BOTH `ConsoleReceiveqRequestValid` and `consoleReceiveqRequestCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  has_writable_cap : 0 < totalRangeBytes writable",
                "  has_writable_cap : 0 ≤ totalRangeBytes writable",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  decide (0 < totalRangeBytes writable)",
                "  decide (0 ≤ totalRangeBytes writable)",
            ),
        ),
    ),
)

ORACLE_SCENARIO_MUTANTS: Tuple[DeviceMutant, ...] = (
    # --- DEVICE_ENTROPY_CONFIG (M01..M05) ---
    DeviceMutant(
        "M01_ORACLE_ENT_WRONG_DEVID",
        "oracle_scenario",
        "§5.4.1",
        "Entropy",
        "Executable oracle relaxation: report wrong Entropy Device ID (`0` instead of `4`)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "def VIRTIO_DEV_ID_ENTROPY : Nat := 4",
                "def VIRTIO_DEV_ID_ENTROPY : Nat := 0",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m01_cfg_devid",
    ),
    DeviceMutant(
        "M02_ORACLE_ENT_ALLOW_DEV_BIT_0",
        "oracle_scenario",
        "§5.4.3",
        "Entropy",
        "Executable oracle relaxation: permit undefined device-specific bit `0` in `entropyProfile`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "    definedDeviceFeatures := 0",
                "    definedDeviceFeatures := 1",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m02_cfg_dev_bit0",
    ),
    DeviceMutant(
        "M03_ORACLE_ENT_MMIO_ALLOW_PCI_ONLY",
        "oracle_scenario",
        "§6",
        "Common",
        "Executable oracle relaxation: permit PCI-only feature bits on MMIO in `transportReservedFeaturesMask`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "  | .mmio => commonReserved",
                "  | .mmio => commonReserved ||| pciOnly",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m03_cfg_mmio_pci_only",
    ),
    DeviceMutant(
        "M04_ORACLE_ENT_PCI_IGNORE_SRIOV_CAP",
        "oracle_scenario",
        "§6.2",
        "Common",
        "Executable oracle relaxation: permit `VIRTIO_F_SR_IOV` on PCI when `sriovCap = false`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Framework.lean",
                "    (if sriovCap then featureBit VIRTIO_F_SR_IOV else 0) |||",
                "    featureBit VIRTIO_F_SR_IOV |||",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m04_cfg_sriov_no_cap",
    ),
    DeviceMutant(
        "M05_ORACLE_ENT_NONZERO_CFG_SPACE",
        "oracle_scenario",
        "§5.4.4",
        "Entropy",
        "Executable oracle relaxation: expose 4-byte device config space instead of 0 bytes in `entropyProfile`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "    minConfigSpaceSize    := 0\n"
                "    hasConfigSpace        := false }",
                "    minConfigSpaceSize    := 4\n"
                "    hasConfigSpace        := true }",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m05_cfg_zero_space",
    ),
    # --- DEVICE_ENTROPY_REQUEST (M06..M12) ---
    DeviceMutant(
        "M06_ORACLE_REQ_ALLOW_READABLE",
        "oracle_scenario",
        "§5.4.6.1",
        "Entropy",
        "Executable oracle relaxation: accept device-readable descriptor on `requestq`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  if readableBad then\n"
                "    some .readableForbidden",
                "  if false then\n"
                "    some .readableForbidden",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  (if pol.zeroLenReadableIsViolation then readable.isEmpty else totalRangeBytes readable == 0) &&\n"
                "  decide (0 < totalRangeBytes writable)",
                "  decide (0 < totalRangeBytes writable)",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m06_req_readable",
    ),
    DeviceMutant(
        "M07_ORACLE_REQ_IGNORE_ZERO_LEN_READABLE",
        "oracle_scenario",
        "§5.4.6.1",
        "Entropy",
        "Executable oracle relaxation: default `EntropyPolicy.zeroLenReadableIsViolation` to `false`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  zeroLenReadableIsViolation : Bool := true",
                "  zeroLenReadableIsViolation : Bool := false",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m07_req_zero_len_read",
    ),
    DeviceMutant(
        "M08_ORACLE_REQ_ALLOW_ZERO_WCAP",
        "oracle_scenario",
        "§5.4.6.1",
        "Entropy",
        "Executable oracle relaxation: accept zero-writable-capacity chain in `entropyDriverRequestCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  (if pol.zeroLenReadableIsViolation then readable.isEmpty else totalRangeBytes readable == 0) &&\n"
                "  decide (0 < totalRangeBytes writable)",
                "  (if pol.zeroLenReadableIsViolation then readable.isEmpty else totalRangeBytes readable == 0)",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m08_req_zero_wcap",
    ),
    DeviceMutant(
        "M09_ORACLE_REQ_ALLOW_EMPTY_ENTROPY",
        "oracle_scenario",
        "§5.4.6.2",
        "Entropy",
        "Executable oracle relaxation: accept empty 0-byte device entropy payload",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  else if payloadLen == 0 then\n"
                "    some .emptyEntropy",
                "  else if false then\n"
                "    some .emptyEntropy",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  decide (1 ≤ payloadLen) &&\n"
                "  decide (payloadLen ≤ totalRangeBytes writable) &&",
                "  decide (payloadLen ≤ totalRangeBytes writable) &&",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m09_req_empty_entropy",
    ),
    DeviceMutant(
        "M10_ORACLE_REQ_ALLOW_USED_LEN_GT_CAP",
        "oracle_scenario",
        "§2.7.8.2",
        "Entropy",
        "Executable oracle relaxation: allow `reportedUsedLen > writableCap` in `classifyEntropyRequestError`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  else if reportedUsedLen > wCap || payloadLen > wCap then\n"
                "    some .usedLenExceedsCap",
                "  else if false then\n"
                "    some .usedLenExceedsCap",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m10_req_used_gt_cap",
    ),
    DeviceMutant(
        "M11_ORACLE_REQ_ALLOW_USED_LEN_MISMATCH",
        "oracle_scenario",
        "§5.4.6.2",
        "Entropy",
        "Executable oracle relaxation: allow `reportedUsedLen != payload.length` in `entropyDeviceResponseCheck` & classifier",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  else if reportedUsedLen != payloadLen then\n"
                "    some .usedLenMismatchWritten",
                "  else if false then\n"
                "    some .usedLenMismatchWritten",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "  decide (payloadLen < U32_MOD) &&\n"
                "  decide (reportedUsedLen = payloadLen)",
                "  decide (payloadLen < U32_MOD)",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m11_req_len_mismatch",
    ),
    DeviceMutant(
        "M12_ORACLE_REQ_MUTATE_MEM_ON_REJECT",
        "oracle_scenario",
        "§2.7.5.1",
        "Entropy",
        "Executable oracle relaxation: write guest `ByteMem` even when `execEntropyExplicitFill` rejects",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "    { drvReqOk := drvOk, devRespOk := devOk, error := err, mem' := mem, received := [] }",
                "    { drvReqOk := drvOk, devRespOk := devOk, error := err, mem' := writeConsumerStream mem writable payload, received := [] }",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m12_req_reject_mem_clean",
    ),
    # --- DEVICE_ENTROPY_TRACE (M13..M21) ---
    DeviceMutant(
        "M13_ORACLE_TRACE_PCI_ALLOW_EMPTY_UC",
        "oracle_scenario",
        "§2.5",
        "Bridged",
        "Executable oracle relaxation: allow 0-byte `UC:0:-` on PCI Entropy config space (`blockedZeroCfg := false`)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      if blockedZeroCfg then\n"
                "        match act with\n"
                "        | .device (.updateConfig offset newBytes) =>\n"
                "          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)\n"
                "        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback\n"
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepPciBridged",
                "      if false then\n"
                "        match act with\n"
                "        | .device (.updateConfig offset newBytes) =>\n"
                "          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)\n"
                "        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback\n"
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepPciBridged",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m13_trace_pci_empty_uc",
    ),
    DeviceMutant(
        "M14_ORACLE_TRACE_MMIO_ALLOW_EMPTY_UC",
        "oracle_scenario",
        "§2.5",
        "Bridged",
        "Executable oracle relaxation: allow 0-byte `UC:0:-` on MMIO Entropy config space (`blockedZeroCfg := false`)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      if blockedZeroCfg then\n"
                "        match act with\n"
                "        | .device (.updateConfig offset newBytes) =>\n"
                "          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)\n"
                "        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback\n"
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepMmioBridged",
                "      if false then\n"
                "        match act with\n"
                "        | .device (.updateConfig offset newBytes) =>\n"
                "          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)\n"
                "        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback\n"
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepMmioBridged",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m14_trace_mmio_empty_uc",
    ),
    DeviceMutant(
        "M15_ORACLE_TRACE_PCI_ALLOW_DEV_FEAT_FOK",
        "oracle_scenario",
        "§5.4.3",
        "Bridged",
        "Executable oracle relaxation: disable `DeviceProfile` `FEATURES_OK` guard on PCI Entropy traces",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepPciBridged",
                "      else if false then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepPciBridged",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m15_trace_pci_dev_feat_fok",
    ),
    DeviceMutant(
        "M16_ORACLE_TRACE_MMIO_ALLOW_DEV_FEAT_FOK",
        "oracle_scenario",
        "§5.4.3",
        "Bridged",
        "Executable oracle relaxation: disable `DeviceProfile` `FEATURES_OK` guard on MMIO Entropy traces",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "      else if blockedProfileFeatures then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepMmioBridged",
                "      else if false then\n"
                "        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)\n"
                "      else\n"
                "        let (b', tOut, kOut) := stepMmioBridged",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m16_trace_mmio_dev_feat_fok",
    ),
    DeviceMutant(
        "M17_ORACLE_TRACE_PCI_SKIP_ON_RESET",
        "oracle_scenario",
        "§2.4",
        "Bridged",
        "Executable oracle relaxation: skip `proto.onEvent .reset` on PCI `device_status = 0`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "            if (offset, width) == pciCommonAccess .deviceStatus && val == 0 then\n"
                "              proto.onEvent .reset ds.devState",
                "            if false then\n"
                "              proto.onEvent .reset ds.devState",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m17_trace_pci_reset",
    ),
    DeviceMutant(
        "M18_ORACLE_TRACE_MMIO_SKIP_ON_RESET",
        "oracle_scenario",
        "§2.4",
        "Bridged",
        "Executable oracle relaxation: skip `proto.onEvent .reset` on MMIO `Status = 0`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Runtime.lean",
                "            if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then\n"
                "              proto.onEvent .reset ds.devState",
                "            if false then\n"
                "              proto.onEvent .reset ds.devState",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m18_trace_mmio_reset",
    ),
    DeviceMutant(
        "M19_ORACLE_TRACE_IGNORE_MAX_CHUNK",
        "oracle_scenario",
        "§5.4.6.2",
        "Entropy",
        "Executable oracle relaxation: ignore `maxChunk` cap in `entropyTargetFillLen`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Protocol.lean",
                "    | some k => min writableCap k",
                "    | some _ => writableCap",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m19_trace_max_chunk",
    ),
    DeviceMutant(
        "M20_ORACLE_TRACE_PCI_EFILL_ALLOW_OOO",
        "oracle_scenario",
        "§2.7.9",
        "EntropyBridged",
        "Executable oracle relaxation: drop `VIRTIO_F_IN_ORDER` FIFO pre-check in `stepEntropyPciExplicitFill`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Runtime.lean",
                "            if st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some req.headIdx) then\n"
                "              let (b', out) := stepPciBridgedQueueOp",
                "            if false then\n"
                "              let (b', out) := stepPciBridgedQueueOp",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m20_trace_pci_ooo",
    ),
    DeviceMutant(
        "M21_ORACLE_TRACE_MMIO_EFILL_ALLOW_OOO",
        "oracle_scenario",
        "§2.8.8",
        "EntropyBridged",
        "Executable oracle relaxation: drop `VIRTIO_F_IN_ORDER` FIFO pre-check in `stepEntropyMmioExplicitFill` (Packed)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Entropy/Runtime.lean",
                "            if st.cfg.features.inOrder && (st.inFlight.head?.map PackedInFlightReq.bufferId != some req.bufferId) then\n"
                "              let (b', out) := stepMmioBridgedQueueOp",
                "            if false then\n"
                "              let (b', out) := stepMmioBridgedQueueOp",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m21_trace_mmio_ooo",
    ),
    # --- LeanVirtio/Oracle/Device/Eval.lean Fail-Closed Parser/Range Guards (M22..M24) ---
    DeviceMutant(
        "M22_ORACLE_EVAL_DROP_EXEC_RANGE_CAP",
        "oracle_scenario",
        "§5.4.6",
        "OracleEval",
        "Executable oracle evaluator relaxation: drop readable-byte term from 65536-byte `exec` memory-size range cap in `LeanVirtio/Oracle/Device/Eval.lean`",
        (
            SpecEdit(
                "LeanVirtio/Oracle/Device/Eval.lean",
                "    else if totalRangeBytes readable + wCap > 65536 then\n"
                "      .error .range",
                "    else if wCap > 65536 then\n"
                "      .error .range",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m22_eval_exec_range_cap",
    ),
    DeviceMutant(
        "M23_ORACLE_EVAL_ALLOW_ZERO_QMAX",
        "oracle_scenario",
        "§2.6",
        "OracleEval",
        "Executable oracle evaluator relaxation: allow `qMax == 0` in `DEVICE_ENTROPY_TRACE` parser",
        (
            SpecEdit(
                "LeanVirtio/Oracle/Device/Eval.lean",
                "  if qMax == 0 || qMax > MAX_QUEUE_SIZE then\n"
                "    .error .range",
                "  if qMax > MAX_QUEUE_SIZE then\n"
                "    .error .range",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m23_eval_zero_qmax",
    ),
    DeviceMutant(
        "M24_ORACLE_EVAL_ALLOW_CFG_WIDTH_256",
        "oracle_scenario",
        "§2.5",
        "OracleEval",
        "Executable oracle evaluator relaxation: drop `w ≥ 256` width range guard in `parseEntropyCfgStepsM`",
        (
            SpecEdit(
                "LeanVirtio/Oracle/Device/Eval.lean",
                "        if w ≥ 256 then .error .range else .ok (.readLE off w)",
                "        if false then .error .range else .ok (.readLE off w)",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m24_eval_cfg_width_256",
    ),
    # --- DEVICE_CONSOLE_* Executable Oracle Scenario Mutants (M25..M32) ---
    DeviceMutant(
        "M25_ORACLE_CON_WRONG_DEVID",
        "oracle_scenario",
        "§5.3.1",
        "Console",
        "Executable oracle relaxation: report wrong Console Device ID (`0` instead of `3`)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "def VIRTIO_DEV_ID_CONSOLE : Nat := 3",
                "def VIRTIO_DEV_ID_CONSOLE : Nat := 0",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m25_con_cfg_devid",
    ),
    DeviceMutant(
        "M26_ORACLE_CON_ALLOW_UNDEF_BIT3",
        "oracle_scenario",
        "§5.3.3",
        "Console",
        "Executable oracle relaxation: permit undefined Console feature bit `3`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  featureBit VIRTIO_CONSOLE_F_EMERG_WRITE",
                "  featureBit VIRTIO_CONSOLE_F_EMERG_WRITE ||| featureBit 3",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m26_con_cfg_undef_bit3",
    ),
    DeviceMutant(
        "M27_ORACLE_CON_ALLOW_ADD_BEFORE_DEV_READY",
        "oracle_scenario",
        "§5.3.5",
        "Console",
        "Executable oracle relaxation: allow `DEVICE_ADD` before driver `DEVICE_READY(1)`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
                "  | .deviceAdd pid =>\n"
                "    st.multiport && true &&\n"
                "    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m27_con_ctrl_add_before_dev_ready",
    ),
    DeviceMutant(
        "M28_ORACLE_CON_ALLOW_PORT_NAME_BEFORE_PORT_READY",
        "oracle_scenario",
        "§5.3.5",
        "Console",
        "Executable oracle relaxation: allow `PORT_NAME` before driver `PORT_READY(1)`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    consolePortDriverReady st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))",
                "  | .portName pid nameBytes =>\n"
                "    st.multiport && st.driverDeviceReady &&\n"
                "    consolePortExists st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m28_con_ctrl_name_before_port_ready",
    ),
    DeviceMutant(
        "M29_ORACLE_CON_ALLOW_RESIZE_NON_CONSOLE",
        "oracle_scenario",
        "§5.3.6.2",
        "Console",
        "Executable oracle relaxation: allow `RESIZE` on non-console port",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "  | some p => p.driverReady && p.isConsole",
                "  | some p => p.driverReady",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m29_con_ctrl_resize_non_console",
    ),
    DeviceMutant(
        "M30_ORACLE_CON_ALLOW_PORT_NAME_NUL",
        "oracle_scenario",
        "§5.3.6.2",
        "Console",
        "Executable oracle relaxation: allow NUL byte in `PORT_NAME` emission",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "    consolePortDriverReady st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))",
                "    consolePortDriverReady st.ports pid.toNat && true",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m30_con_ctrl_name_nul",
    ),
    DeviceMutant(
        "M31_ORACLE_CON_PCI_EMERG_NO_FEAT",
        "oracle_scenario",
        "§5.3.5.1",
        "ConsoleBridged",
        "Executable oracle relaxation: accept `emerg_wr` on PCI without `VIRTIO_CONSOLE_F_EMERG_WRITE`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Runtime.lean",
                "  else if !hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE then\n"
                "    (ds, .rejectedFeatureNotOffered)",
                "  else if false then\n"
                "    (ds, .rejectedFeatureNotOffered)",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m31_con_trace_pci_emerg_no_feat",
    ),
    DeviceMutant(
        "M32_ORACLE_CON_TX_ALLOW_WRITABLE",
        "oracle_scenario",
        "§5.3.6.1",
        "Console",
        "Executable oracle relaxation: allow device-writable buffers on Console `transmitq`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Device/Console/Protocol.lean",
                "    | .transmitq portId =>\n"
                "      if writableBad then",
                "    | .transmitq portId =>\n"
                "      if false then",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m32_con_trace_pci_tx_writable",
    ),
)

MUTANTS: Tuple[DeviceMutant, ...] = (
    CONJUNCT_DROP_MUTANTS + PAIRED_CLAUSE_MUTANTS + ORACLE_SCENARIO_MUTANTS
)


def get_mutants_by_id(mutants: Sequence[DeviceMutant] = MUTANTS) -> Dict[str, DeviceMutant]:
    return {m.mutant_id: m for m in mutants}


def lean_env() -> Dict[str, str]:
    env = os.environ.copy()
    home = Path.home()
    env["PATH"] = f"{home / '.elan' / 'bin'}:{home / '.cargo' / 'bin'}:{env.get('PATH', '')}"
    return env


# ---------------------------------------------------------------------------
# Lean Comment/String Stripping & Declaration Span Parser (`module`-aware)
# ---------------------------------------------------------------------------

_LEAN_TOP_TOKEN_RE = re.compile(r'/-|--|"')
_LEAN_STR_END_RE = re.compile(r'(?:\\.|[^"\\])*"', re.DOTALL)
_LEAN_BLOCK_TOKEN_RE = re.compile(r"/-|-/")


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean line comments, nested block comments, and string literals while preserving line count."""
    out: List[str] = []
    pos = 0
    n = len(source)
    block_depth = 0

    while pos < n:
        if block_depth == 0:
            match = _LEAN_TOP_TOKEN_RE.search(source, pos)
            if match is None:
                out.append(source[pos:])
                break
            start, end = match.span()
            if start > pos:
                out.append(source[pos:start])
            tok = match.group(0)
            if tok == "/-":
                block_depth = 1
                pos = end
            elif tok == "--":
                nl = source.find("\n", end)
                if nl == -1:
                    break
                pos = nl
            else:
                sm = _LEAN_STR_END_RE.match(source, end)
                if sm is None:
                    break
                nl = source.count("\n", start, sm.end())
                out.append('""' + ("\n" * nl))
                pos = sm.end()
        else:
            match = _LEAN_BLOCK_TOKEN_RE.search(source, pos)
            if match is None:
                nl = source.count("\n", pos)
                if nl:
                    out.append("\n" * nl)
                break
            start, end = match.span()
            nl = source.count("\n", pos, start)
            if nl:
                out.append("\n" * nl)
            if match.group(0) == "/-":
                block_depth += 1
            else:
                block_depth -= 1
            pos = end

    return "".join(out)


_TOP_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+|meta\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:(def|abbrev|structure|inductive|theorem|lemma|instance)\s+([A-Za-z0-9_'.?!«»]+)|(example)\b)"
)
_BOUNDARY_RE = re.compile(
    r"^(?:module\b|(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+)?section\b|"
    r"(?:public\s+|meta\s+)*import\s+|namespace\s+|end\b|open\s+|set_option\s+|"
    r"attribute\s+|#check\b|#eval\b|#print\b)"
)
_IMPORT_LINE_RE = re.compile(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)\s*$")


def _extract_preceding_docstring(raw_lines: Sequence[str], decl_line_idx: int) -> str:
    """Return `/-- ... -/` docstring immediately preceding `decl_line_idx` (0-based), if any."""
    idx = decl_line_idx - 1
    while idx >= 0 and (
        not raw_lines[idx].strip() or raw_lines[idx].lstrip().startswith("@[")
    ):
        idx -= 1
    if idx < 0 or not raw_lines[idx].rstrip().endswith("-/"):
        return ""
    end_idx = idx
    while idx >= 0:
        if "/--" in raw_lines[idx]:
            return "\n".join(raw_lines[idx : end_idx + 1])
        if "/-" in raw_lines[idx]:
            return ""
        idx -= 1
    return ""


def extract_lean_declarations(lean_root: Path, rel_path: str) -> List[DeclSpan]:
    """Parse top-level Lean declarations (including Lean 4 `module` syntax) with 1-based spans."""
    fpath = _spec_src_root(lean_root) / rel_path.removeprefix("spec/")
    if not fpath.is_file():
        return []
    raw_src = fpath.read_text(encoding="utf-8")
    stripped_src = strip_lean_comments_and_strings(raw_src)
    raw_lines = raw_src.splitlines()
    strip_lines = stripped_src.splitlines()
    while len(strip_lines) < len(raw_lines):
        strip_lines.append("")

    starts: List[Tuple[int, str, str, str]] = []
    scope_stack: List[Tuple[str, str]] = []
    for idx, sline in enumerate(strip_lines):
        s_trim = sline.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.«»]+)\s*$", s_trim)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            continue
        m_sec = re.match(
            r"^(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+)?section(?:\s+([A-Za-z0-9_.«»]+))?\s*$",
            s_trim,
        )
        if m_sec:
            scope_stack.append(("section", m_sec.group(1) or ""))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.«»]+))?\s*$", s_trim)
        if m_end and scope_stack:
            scope_stack.pop()
            continue
        m = _TOP_DECL_RE.match(sline)
        if m:
            if m.group(3) == "example":
                kind = "theorem"
                raw_name = f"example_L{idx + 1}"
            else:
                kind = "theorem" if m.group(1) == "lemma" else m.group(1)
                raw_name = m.group(2)
            ns_parts = [seg for bkind, seg in scope_stack if bkind == "namespace" and seg]
            qual_name = ".".join([*ns_parts, raw_name]) if ns_parts else raw_name
            starts.append((idx, kind, raw_name, qual_name))

    spans: List[DeclSpan] = []
    for pos, (start_idx, kind, name, qual_name) in enumerate(starts):
        next_start = starts[pos + 1][0] if pos + 1 < len(starts) else len(raw_lines)
        end_idx = next_start - 1
        for scan in range(start_idx + 1, next_start):
            if _BOUNDARY_RE.match(strip_lines[scan]):
                end_idx = scan - 1
                break
        while end_idx > start_idx and not strip_lines[end_idx].strip():
            end_idx -= 1

        full_slice = "\n".join(raw_lines[start_idx : end_idx + 1])
        stripped_slice = "\n".join(strip_lines[start_idx : end_idx + 1])
        header_text = _extract_decl_header(stripped_slice, kind)
        doc = _extract_preceding_docstring(raw_lines, start_idx)
        spans.append(
            DeclSpan(
                kind=kind,
                name=name,
                qualified_name=qual_name,
                rel_path=rel_path,
                line_start=start_idx + 1,
                line_end=end_idx + 1,
                header_text=header_text,
                full_text=full_slice,
                stripped_text=stripped_slice,
                docstring=doc,
            )
        )
    return spans


_IDENT_CHARS: Set[str] = set("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'")


def _extract_decl_header(stripped_decl: str, kind: str) -> str:
    """Extract the full signature/type portion of a declaration prior to its body `:=`, `where`,
    or equation-compiler `|` arm (skipping `let`/`have` `:=` bindings and `match`/`fun` arms)."""
    if kind in {"structure", "inductive"}:
        m = re.search(r"\bwhere\b", stripped_decl)
        return stripped_decl[: m.start()].strip() if m else stripped_decl.strip()

    depth = 0
    pending_let = 0
    saw_match_or_fun = False
    i = 0
    n = len(stripped_decl)
    while i < n:
        ch = stripped_decl[i]
        if ch in "([{⟨":
            depth += 1
            i += 1
            continue
        if ch in ")]}⟩":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if ch == "|" and not saw_match_or_fun and pending_let == 0:
                line_start = stripped_decl.rfind("\n", 0, i) + 1
                if stripped_decl[line_start:i].strip() == "" and (
                    i + 1 == n or stripped_decl[i + 1] != "|"
                ):
                    return stripped_decl[:line_start].strip()
            if stripped_decl[i : i + 2] == ":=":
                if pending_let > 0:
                    pending_let -= 1
                    i += 2
                    continue
                return stripped_decl[:i].strip()
            prev_ok = (i == 0) or (stripped_decl[i - 1] not in _IDENT_CHARS)
            if prev_ok:
                matched_kw = False
                for kw in ("let", "have"):
                    if stripped_decl.startswith(kw, i) and (
                        i + len(kw) == n or stripped_decl[i + len(kw)] not in _IDENT_CHARS
                    ):
                        pending_let += 1
                        i += len(kw)
                        matched_kw = True
                        break
                if matched_kw:
                    continue
                for kw in ("match", "fun"):
                    if stripped_decl.startswith(kw, i) and (
                        i + len(kw) == n or stripped_decl[i + len(kw)] not in _IDENT_CHARS
                    ):
                        saw_match_or_fun = True
                        i += len(kw)
                        matched_kw = True
                        break
                if matched_kw:
                    continue
                if stripped_decl.startswith("where", i) and (
                    i + 5 == n or stripped_decl[i + 5] not in _IDENT_CHARS
                ):
                    if pending_let == 0:
                        return stripped_decl[:i].strip()
                    i += 5
                    continue
        i += 1
    return stripped_decl.strip()


# ---------------------------------------------------------------------------
# Theorem Classification (`iff` vs Semantic Consequence vs Positive/Negative Witness)
# ---------------------------------------------------------------------------

_POS_WITNESS_NAME_RE = re.compile(
    r"(?:^|\.)(?:pos_|nonvacuity_|witness_.*(?:accept|valid|ok|pos|reachable|live|roundtrip)|.*_pos_witness$)",
    re.IGNORECASE,
)
_NEG_WITNESS_NAME_RE = re.compile(
    r"(?:^|\.)(?:neg_|witness_.*(?:reject|invalid|err|fault|fail|neg|forbid|ban)|.*_neg_witness$)",
    re.IGNORECASE,
)


def is_positive_witness_name(name: str) -> bool:
    short = name.rsplit(".", 1)[-1]
    return bool(_POS_WITNESS_NAME_RE.search(short)) and not is_negative_witness_name(name)


def is_negative_witness_name(name: str) -> bool:
    short = name.rsplit(".", 1)[-1]
    return bool(_NEG_WITNESS_NAME_RE.search(short))


def is_iff_theorem(decl: DeclSpan) -> bool:
    hdr = decl.header_text
    if ":" not in hdr:
        return False
    concl = hdr.split(":", 1)[1]
    if "↔" not in concl and "<->" not in concl:
        return False
    if _count_top_level_conjuncts(concl) > 1 or _has_top_level_implication(concl):
        return False
    return True


# ---------------------------------------------------------------------------
# Family 4: Static + Kernel-Reflection Spec & Witness Hygiene Auditor ((a)-(e))
# ---------------------------------------------------------------------------

def _uses_new_device_layout(lean_root: Path) -> bool:
    src_root = _spec_src_root(lean_root)
    return (src_root / "LeanVirtio" / "Spec" / "Device").is_dir()


def _device_spec_rel_paths(lean_root: Path) -> List[str]:
    src_root = _spec_src_root(lean_root)
    if _uses_new_device_layout(lean_root):
        ddir = src_root / DEVICE_REL_DIR
        return [p.relative_to(src_root).as_posix() for p in sorted(ddir.rglob("*.lean"))]
    ddir = src_root / "LeanVirtio" / "Device"
    if not ddir.is_dir():
        return []
    return [
        p.relative_to(src_root).as_posix()
        for p in sorted(ddir.glob("*.lean"))
        if p.name != "Proofs.lean"
    ]


def _device_proof_rel_paths(lean_root: Path) -> List[str]:
    src_root = _spec_src_root(lean_root)
    if _uses_new_device_layout(lean_root):
        out: List[str] = []
        for d in (
            src_root / DEVICE_PROOFS_REL_DIR,
            src_root / "LeanVirtio" / "Proofs" / "Witnesses" / "Device",
        ):
            if d.is_dir():
                out.extend(p.relative_to(src_root).as_posix() for p in sorted(d.rglob("*.lean")))
        return sorted(set(out))
    pdir = src_root / "LeanVirtio" / "Device" / "Proofs"
    if not pdir.is_dir():
        return []
    return [p.relative_to(src_root).as_posix() for p in sorted(pdir.rglob("*.lean"))]


def _oracle_device_rel_paths(lean_root: Path) -> List[str]:
    src_root = _spec_src_root(lean_root)
    odir = src_root / "LeanVirtio" / "Oracle" / "Device"
    if not odir.is_dir():
        odir = src_root / "Oracle" / "Device"
    rels: List[str] = []
    if odir.is_dir():
        rels.extend(p.relative_to(src_root).as_posix() for p in sorted(odir.rglob("*.lean")))
    for extra in ("LeanVirtio/Oracle/Main.lean", "Oracle/Main.lean"):
        if (src_root / extra).is_file():
            rels.append(extra)
    return rels


def _word_occurrences(ident: str, text: str) -> int:
    short = ident.rsplit(".", 1)[-1]
    pat = re.compile(rf"(?<![A-Za-z0-9_'?!]){re.escape(short)}(?![A-Za-z0-9_'?!])")
    return len(pat.findall(text))


def check_dead_and_duplicate_helpers(
    lean_root: Path,
    export_data: Optional[Dict[str, Any]] = None,
) -> Tuple[List[str], Dict[str, Any]]:
    """Family 4(a): Enforce zero dead/unreferenced definitions or types (via reverse reachability
    from `Device/Proofs/**` and `Oracle/**`) and zero duplicate/shadowed helpers in
    `LeanVirtio/Device/*.lean`."""
    errors: List[str] = []
    spec_rels = _device_spec_rel_paths(lean_root)
    proof_rels = _device_proof_rel_paths(lean_root)
    oracle_rels = _oracle_device_rel_paths(lean_root)

    spec_decls: List[DeclSpan] = []
    for rel in spec_rels:
        spec_decls.extend(extract_lean_declarations(lean_root, rel))

    src_root = _spec_src_root(lean_root)
    proof_stripped_all = "\n".join(
        strip_lean_comments_and_strings((src_root / r).read_text(encoding="utf-8"))
        for r in proof_rels
        if (src_root / r).is_file()
    )
    oracle_stripped_all = "\n".join(
        strip_lean_comments_and_strings((src_root / r).read_text(encoding="utf-8"))
        for r in oracle_rels
        if (src_root / r).is_file()
    )

    proof_decls: List[DeclSpan] = []
    for rel in proof_rels:
        proof_decls.extend(extract_lean_declarations(lean_root, rel))
    proof_headers_all = "\n".join(d.header_text for d in proof_decls if d.kind == "theorem")

    kernel_used_by_proofs: Set[str] = set()
    kernel_spec_deps_by_decl: Dict[str, Set[str]] = {}
    if export_data is not None:
        for d in export_data.get("declarations", ()):
            mod = str(d.get("module", ""))
            deps = set(d.get("typeDeps", ())) | set(d.get("valueDeps", ()))
            is_d_proof = (
                mod.startswith("LeanVirtio.Device.Proofs")
                or mod.startswith("LeanVirtio.Proofs.Device")
                or mod.startswith("LeanVirtio.Proofs.Witnesses.Device")
            )
            is_d_spec = (
                mod.startswith("LeanVirtio.Spec.Device.")
                or (mod.startswith("LeanVirtio.Device.") and not mod.startswith("LeanVirtio.Device.Proofs"))
            )
            if is_d_proof:
                for dep in deps:
                    kernel_used_by_proofs.add(dep.rsplit(".", 1)[-1])
                    kernel_used_by_proofs.add(dep)
            elif is_d_spec:
                own_name = str(d.get("name", ""))
                own_short = own_name.rsplit(".", 1)[-1]
                bucket = kernel_spec_deps_by_decl.setdefault(own_short, set())
                for dep in deps:
                    dep_short = dep.rsplit(".", 1)[-1]
                    if dep_short != own_short:
                        bucket.add(dep_short)
                        bucket.add(dep)

    seen_names: Dict[str, str] = {}
    tracked_decls = [d for d in spec_decls if d.kind in {"def", "abbrev", "structure", "inductive"}]
    fn_decls = [d for d in spec_decls if d.kind in {"def", "abbrev"}]

    for d in tracked_decls:
        short = d.name.rsplit(".", 1)[-1]
        if d.kind in {"def", "abbrev"} and short in CORE_SHARED_SYMBOLS_NO_SHADOW:
            errors.append(
                f"4(a) DuplicateCoreHelper: `{d.rel_path}:{d.line_start}` redefines `{d.name}` "
                f"which already exists in `LeanVirtio.Core` / `LeanVirtio.Virtqueue` / `LeanVirtio.Transport`"
            )
        if d.qualified_name in seen_names:
            errors.append(
                f"4(a) DuplicateDeviceDef: `{d.qualified_name}` defined in both "
                f"`{seen_names[d.qualified_name]}` and `{d.rel_path}:{d.line_start}`"
            )
        seen_names[d.qualified_name] = f"{d.rel_path}:{d.line_start}"

    live_indices: Set[int] = set()
    for idx, d in enumerate(tracked_decls):
        short = d.name.rsplit(".", 1)[-1]
        used_in_proofs_any = (
            short in kernel_used_by_proofs
            or d.qualified_name in kernel_used_by_proofs
            or _word_occurrences(short, proof_stripped_all) > 0
        )
        used_in_oracle = _word_occurrences(short, oracle_stripped_all) > 0
        if used_in_proofs_any or used_in_oracle:
            live_indices.add(idx)

    changed = True
    while changed:
        changed = False
        live_texts = [tracked_decls[i].stripped_text for i in live_indices]
        live_kernel_deps: Set[str] = set()
        for i in live_indices:
            short_i = tracked_decls[i].name.rsplit(".", 1)[-1]
            live_kernel_deps |= kernel_spec_deps_by_decl.get(short_i, set())
        for idx, d in enumerate(tracked_decls):
            if idx in live_indices:
                continue
            short = d.name.rsplit(".", 1)[-1]
            if (
                short in live_kernel_deps
                or d.qualified_name in live_kernel_deps
                or any(_word_occurrences(short, txt) > 0 for txt in live_texts)
            ):
                live_indices.add(idx)
                changed = True

    dead_helpers: List[str] = []
    dead_types: List[str] = []
    unverified_roots: List[str] = []
    live_spec_texts_by_idx = {i: tracked_decls[i].stripped_text for i in live_indices}

    for idx, d in enumerate(tracked_decls):
        short = d.name.rsplit(".", 1)[-1]
        if idx not in live_indices:
            loc = f"{d.rel_path}:{d.line_start}:{d.name}"
            if d.kind in {"def", "abbrev"}:
                dead_helpers.append(loc)
                errors.append(
                    f"4(a) DeadHelper: `{d.rel_path}:{d.line_start}` definition `{d.name}` is unreachable "
                    f"from `Device/Proofs/` and `Oracle/`"
                )
            else:
                dead_types.append(loc)
                errors.append(
                    f"4(a) DeadTypeDecl: `{d.rel_path}:{d.line_start}` {d.kind} `{d.name}` is unreachable "
                    f"from `Device/Proofs/` and `Oracle/`"
                )
            continue

        if d.kind in {"def", "abbrev"}:
            called_by_other_live_spec = any(
                other_idx != idx
                and (
                    short in kernel_spec_deps_by_decl.get(tracked_decls[other_idx].name.rsplit(".", 1)[-1], set())
                    or _word_occurrences(short, txt) > 0
                )
                for other_idx, txt in live_spec_texts_by_idx.items()
            )
            used_in_proof_stmt = _word_occurrences(short, proof_headers_all) > 0
            if not called_by_other_live_spec and not used_in_proof_stmt:
                unverified_roots.append(f"{d.rel_path}:{d.line_start}:{d.name}")
                errors.append(
                    f"4(a) UnverifiedTopSpecDef: `{d.rel_path}:{d.line_start}` root definition `{d.name}` "
                    f"is not called by any downstream spec function and appears in zero theorem statements in `Device/Proofs/`"
                )

    return errors, {
        "spec_def_count": len(fn_decls),
        "spec_type_count": len(tracked_decls) - len(fn_decls),
        "dead_helpers": dead_helpers,
        "dead_types": dead_types,
        "unverified_roots": unverified_roots,
    }


_ARM_START_RE = re.compile(r"^(\s*)\|(?![|])\s*(.*)$")
_CTOR_WILDCARD_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_.])_[A-Za-z0-9_']*")
_WILDCARD_JUSTIFICATION_RE = re.compile(
    r"(?:§\d+|ignore|reserved|read-only|write-only|RO\b|WO\b|catch-all|other\s+reg|"
    r"unimplemented|unavailable|otherwise|no-op|unused|wildcard|mismatch|inactive|"
    r"discard|empty|out-of-bounds|unknown|invalid|reject|error|fallback|unreachable|preserve|propagate)",
    re.IGNORECASE,
)


def _extract_comment_text(lines: Sequence[str]) -> str:
    """Return only comment portions (`-- ...` and `/- ... -/`) from `lines`."""
    chunks: List[str] = []
    in_block = 0
    for ln in lines:
        if in_block > 0:
            chunks.append(ln)
            in_block += ln.count("/-") - ln.count("-/")
            if in_block < 0:
                in_block = 0
            continue
        if "/-" in ln:
            idx = ln.find("/-")
            chunks.append(ln[idx:])
            in_block = ln.count("/-") - ln.count("-/")
            if in_block < 0:
                in_block = 0
            continue
        if "--" in ln:
            chunks.append(ln[ln.find("--") :])
    return "\n".join(chunks)


def check_wildcard_binders(lean_root: Path) -> Tuple[List[str], Dict[str, Any]]:
    """Family 4(b): Enforce zero undocumented `_` wildcard pattern binders in `LeanVirtio/Device/*.lean`."""
    errors: List[str] = []
    spec_rels = _device_spec_rel_paths(lean_root)
    total_wildcards = 0
    undocumented: List[str] = []

    src_root = _spec_src_root(lean_root)
    for rel in spec_rels:
        decls = extract_lean_declarations(lean_root, rel)
        raw_text = (src_root / rel).read_text(encoding="utf-8")
        raw_lines = raw_text.splitlines()
        strip_lines = strip_lean_comments_and_strings(raw_text).splitlines()
        while len(strip_lines) < len(raw_lines):
            strip_lines.append("")

        for d in decls:
            if d.kind not in {"def", "abbrev"}:
                continue
            hdr_params = d.header_text
            for m_unused in re.finditer(r"\(\s*(_[A-Za-z0-9_']*)\s*:", hdr_params):
                tok = m_unused.group(1)
                total_wildcards += 1
                comment_ctx = d.docstring + "\n" + _extract_comment_text(
                    raw_lines[max(0, d.line_start - 1) : min(len(raw_lines), d.line_start + 5)]
                )
                if not _WILDCARD_JUSTIFICATION_RE.search(comment_ctx):
                    loc = f"{rel}:{d.line_start}:{d.name}({tok})"
                    undocumented.append(loc)
                    errors.append(
                        f"4(b) UndocumentedWildcardParam: `{rel}:{d.line_start}` in `{d.name}` "
                        f"ignores parameter `{tok}` without an OASIS `§x.y` or rationale comment"
                    )

            line_no = d.line_start
            while line_no <= d.line_end:
                sline = strip_lines[line_no - 1]
                m_start = _ARM_START_RE.match(sline)
                if not m_start:
                    line_no += 1
                    continue
                arm_start_line = line_no
                arm_end_line = line_no
                buf = m_start.group(2)
                while "=>" not in buf and arm_end_line < d.line_end:
                    nxt = strip_lines[arm_end_line]
                    if not nxt.lstrip().startswith("|") and not nxt.startswith("  "):
                        break
                    arm_end_line += 1
                    buf = buf + " " + nxt.strip()
                if "=>" not in buf:
                    line_no = arm_end_line + 1
                    continue
                pat = buf.split("=>", 1)[0].strip()
                wilds = _CTOR_WILDCARD_TOKEN_RE.findall(pat)
                if wilds:
                    total_wildcards += len(wilds)
                    lo = max(d.line_start - 1, arm_start_line - 4)
                    hi = min(len(raw_lines), arm_end_line + 1)
                    comment_ctx = _extract_comment_text(raw_lines[lo:hi])
                    justified = bool(comment_ctx.strip()) and bool(_WILDCARD_JUSTIFICATION_RE.search(comment_ctx))
                    if not justified:
                        loc = f"{rel}:{arm_start_line}:{d.name}:{pat}"
                        undocumented.append(loc)
                        errors.append(
                            f"4(b) UndocumentedWildcardArm: `{rel}:{arm_start_line}` in `{d.name}` pattern "
                            f"`| {pat} =>` contains wildcard(s) {wilds} without a local `-- §x.y ...` / ignore rationale comment"
                        )
                line_no = arm_end_line + 1

    return errors, {
        "wildcard_binder_count": total_wildcards,
        "undocumented_wildcards": undocumented,
    }


_CHECKER_IDENT_PAT = r"(?:[A-Za-z0-9_'.]*(?:Check|Ok|Valid|Legal|Allowed)|(?:check|valid|can|is)[A-Z][A-Za-z0-9_'.]*)"

_FORBIDDEN_LEAN_HYGIENE_PATTERNS: Tuple[Tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*axiom\b", re.MULTILINE), "custom axiom"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bbv_decide\b"), "bv_decide"),
)


def _count_top_level_conjuncts(stmt: str) -> int:
    depth = 0
    count = 1
    for ch in stmt:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif ch == "∧" and depth == 0:
            count += 1
    return count


def _has_top_level_implication(stmt_after_colon: str) -> bool:
    """Return True if `stmt_after_colon` has a top-level `→` or `->` hypothesis (outside parens and `let` bindings)."""
    depth = 0
    pending_let = 0
    i = 0
    n = len(stmt_after_colon)
    while i < n:
        ch = stmt_after_colon[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0:
            prev_ok = (i == 0) or (stmt_after_colon[i - 1] not in _IDENT_CHARS)
            if prev_ok and stmt_after_colon.startswith("let", i) and (
                i + 3 == n or stmt_after_colon[i + 3] not in _IDENT_CHARS
            ):
                pending_let += 1
                i += 3
                continue
            if stmt_after_colon[i : i + 2] == ":=" and pending_let > 0:
                pending_let -= 1
                i += 2
                continue
            if pending_let == 0:
                if ch == "→":
                    return True
                if stmt_after_colon[i : i + 2] == "->":
                    return True
        i += 1
    return False


def check_witnesses_and_vacuity(
    lean_root: Path,
    export_data: Optional[Dict[str, Any]] = None,
) -> Tuple[List[str], Dict[str, Any]]:
    """Family 4(c): Enforce paired pure positive + single-violation negative witnesses,
    `iff` + consequence coverage, anti-tautology, and transition inhabitation across
    `LeanVirtio/Device/**`."""
    errors: List[str] = []

    src_root = _spec_src_root(lean_root)
    new_layout = _uses_new_device_layout(lean_root)
    if new_layout:
        spec_mods = EXPECTED_SPEC_MODULES
        proof_mods = EXPECTED_PROOF_MODULES
        spec_umb_rel = "LeanVirtio/Spec/Device.lean"
        proof_umb_rel = "LeanVirtio/Proofs/Device.lean"
        def _spec_mod_full(m: str) -> str:
            return f"LeanVirtio.{m}"
        def _proof_mod_full(m: str) -> str:
            return f"LeanVirtio.{m}"
        def _spec_mod_rel(m: str) -> str:
            return "LeanVirtio/" + m.replace(".", "/") + ".lean"
        def _proof_mod_rel(m: str) -> str:
            return "LeanVirtio/" + m.replace(".", "/") + ".lean"
    else:
        spec_mods = ("Common", "Entropy", "Console", "Bridged", "EntropyBridged", "ConsoleBridged")
        proof_mods = ("Common", "Entropy", "Console", "Bridged", "EntropyBridged", "ConsoleBridged", "Witnesses", "ConsoleWitnesses")
        spec_umb_rel = "LeanVirtio/Device.lean"
        proof_umb_rel = "LeanVirtio/Device/Proofs.lean"
        if not (src_root / "LeanVirtio/Device").is_dir():
            return ["4(c) MissingDeviceDir: `LeanVirtio/Spec/Device/` directory does not exist"], {}
        def _spec_mod_full(m: str) -> str:
            return f"LeanVirtio.Device.{m}"
        def _proof_mod_full(m: str) -> str:
            return f"LeanVirtio.Device.Proofs.{m}"
        def _spec_mod_rel(m: str) -> str:
            return f"LeanVirtio/Device/{m}.lean"
        def _proof_mod_rel(m: str) -> str:
            return f"LeanVirtio/Device/Proofs/{m}.lean"

    for mod in spec_mods:
        rel = _spec_mod_rel(mod)
        if not (src_root / rel).is_file():
            errors.append(f"4(c) MissingSpecModule: expected `{rel}`")

    if not (src_root / spec_umb_rel).is_file():
        errors.append(f"4(c) MissingUmbrella: expected `{spec_umb_rel}`")
    else:
        d_umb_txt = strip_lean_comments_and_strings(
            (src_root / spec_umb_rel).read_text(encoding="utf-8")
        )
        for mod in spec_mods:
            full_m = _spec_mod_full(mod)
            if not re.search(rf"\bimport\s+(?:all\s+)?{re.escape(full_m)}\b", d_umb_txt):
                errors.append(
                    f"4(c) UnimportedSpecModule: `{spec_umb_rel}` does not import `{full_m}`"
                )

    if not (src_root / proof_umb_rel).is_file():
        errors.append(f"4(c) MissingProofsUmbrella: expected `{proof_umb_rel}`")
    else:
        umb_txt = strip_lean_comments_and_strings(
            (src_root / proof_umb_rel).read_text(encoding="utf-8")
        )
        for mod in proof_mods:
            full_m = _proof_mod_full(mod)
            if not re.search(rf"\bimport\s+(?:all\s+)?{re.escape(full_m)}\b", umb_txt):
                errors.append(
                    f"4(c) UnimportedProofModule: `{proof_umb_rel}` does not import `{full_m}`"
                )

    all_device_lean = sorted(set(
        ([spec_umb_rel] if (src_root / spec_umb_rel).is_file() else [])
        + ([proof_umb_rel] if (src_root / proof_umb_rel).is_file() else [])
        + _device_spec_rel_paths(lean_root)
        + _device_proof_rel_paths(lean_root)
    ))
    for rel in all_device_lean:
        stripped = strip_lean_comments_and_strings((src_root / rel).read_text(encoding="utf-8"))
        for pat, desc in _FORBIDDEN_LEAN_HYGIENE_PATTERNS:
            for m in pat.finditer(stripped):
                ln = stripped[: m.start()].count("\n") + 1
                errors.append(f"4(c) ForbiddenToken ({desc}): `{rel}:{ln}`")

    # Anti-Biconditional-Illusion check: forbid declarative `Prop` defs delegating directly to executable defs.
    for rel in _device_spec_rel_paths(lean_root):
        decls_in_spec = extract_lean_declarations(lean_root, rel)
        exec_fn_names = [
            d.name.rsplit(".", 1)[-1]
            for d in decls_in_spec
            if d.kind == "def" and not re.search(r":\s*Prop\s*$", d.header_text)
        ]
        for d in decls_in_spec:
            if d.kind != "def" or not re.search(r":\s*Prop\s*$", d.header_text):
                continue
            body_after_assign = d.stripped_text.split(":=", 1)[1].strip() if ":=" in d.stripped_text else ""
            for efn in exec_fn_names:
                if re.match(rf"^{re.escape(efn)}\b[^∧∨\n]*=", body_after_assign):
                    errors.append(
                        f"4(c) TautologicalPropDelegation: `{rel}:{d.line_start}` declarative `Prop` "
                        f"`{d.name}` delegates directly to executable `{efn} ... = ...`"
                    )

    if export_data is not None:
        allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
        exported_mods = set(export_data.get("modules", ()))
        for mod in spec_mods:
            full_mod = _spec_mod_full(mod)
            if (src_root / _spec_mod_rel(mod)).is_file() and full_mod not in exported_mods:
                errors.append(
                    f"4(c) MissingKernelExportModule: `{full_mod}` missing from `trace_export` output "
                    f"(verify `LeanVirtio.lean` imports it)"
                )
        for d in export_data.get("declarations", ()):
            mod = str(d.get("module", ""))
            if not (
                mod.startswith("LeanVirtio.Device")
                or mod.startswith("LeanVirtio.Spec.Device")
                or mod.startswith("LeanVirtio.Proofs.Device")
                or mod.startswith("LeanVirtio.Proofs.Witnesses.Device")
            ):
                continue
            nm = d.get("name", "")
            bad_ax = [a for a in d.get("axioms", ()) if a not in allowed_axioms]
            if bad_ax:
                errors.append(f"4(c) KernelAxiomLeak: `{nm}` ({mod}) depends on disallowed axioms {bad_ax}")
            if d.get("usesNativeDecide"):
                errors.append(f"4(c) KernelNativeDecide: `{nm}` ({mod}) uses `native_decide` or `bv_decide`")
            if d.get("isPartial") or d.get("isUnsafe") or d.get("isExtern") or d.get("implementedBy"):
                errors.append(f"4(c) KernelUnsafeOrPartial: `{nm}` ({mod}) violates total pure kernel hygiene")

    pp_by_short: Dict[str, str] = {}
    if export_data is not None:
        for d in export_data.get("declarations", ()):
            mod = str(d.get("module", ""))
            if (
                mod.startswith("LeanVirtio.Device")
                or mod.startswith("LeanVirtio.Spec.Device")
                or mod.startswith("LeanVirtio.Proofs.Device")
                or mod.startswith("LeanVirtio.Proofs.Witnesses.Device")
            ) and d.get("ppType"):
                pp_by_short[str(d["name"]).rsplit(".", 1)[-1]] = str(d["ppType"])

    pos_witnesses_total: List[str] = []
    neg_witnesses_total: List[str] = []
    iff_theorems_total: List[str] = []
    consequence_theorems_total: List[str] = []
    inhabited_positive_text: List[str] = []

    decl_proof_mods = DECLARATIVE_PROOF_MODULES if new_layout else ("Common", "Entropy", "Console")
    cons_proof_mods = CONSEQUENCE_PROOF_MODULES if new_layout else ("Common", "Entropy", "Console", "Bridged", "EntropyBridged", "ConsoleBridged")
    wit_proof_mods = WITNESS_PROOF_MODULES if new_layout else ("Witnesses", "ConsoleWitnesses")
    for mod in proof_mods:
        rel = _proof_mod_rel(mod)
        if not (src_root / rel).is_file():
            errors.append(f"4(c) MissingProofModule: expected `{rel}`")
            continue
        decls = [d for d in extract_lean_declarations(lean_root, rel) if d.kind == "theorem"]
        mod_pos: List[DeclSpan] = []
        mod_neg: List[DeclSpan] = []
        mod_iff: List[DeclSpan] = []
        mod_conseq: List[DeclSpan] = []

        for thm in decls:
            stmt_rhs = thm.header_text.split(":", 1)[1].strip() if ":" in thm.header_text else thm.header_text
            pp_stmt = pp_by_short.get(thm.name.rsplit(".", 1)[-1], stmt_rhs)

            if re.search(r"\bFalse\s*(?:→|->)", stmt_rhs) or re.search(r":\s*False\s*\)", thm.header_text):
                errors.append(
                    f"4(c) VacuousFalsePremise: `{rel}:{thm.line_start}` theorem `{thm.name}` has a `False` premise"
                )
            if re.search(r"(?:→|->|:)\s*True\s*$", stmt_rhs):
                errors.append(
                    f"4(c) TrivialTrueConclusion: `{rel}:{thm.line_start}` theorem `{thm.name}` proves trivial `True`"
                )

            if is_positive_witness_name(thm.name):
                mod_pos.append(thm)
                pos_witnesses_total.append(f"{mod}.{thm.name}")
                inhabited_positive_text.append(stmt_rhs + "\n" + pp_stmt)
                if _has_top_level_implication(stmt_rhs):
                    errors.append(
                        f"4(c) ConditionalPositiveWitness: `{rel}:{thm.line_start}` positive witness `{thm.name}` "
                        f"must be an unconditional closed ground witness (no `→` premise)"
                    )
                if (
                    re.search(r"=\s*(?:Except)?\.error\b", stmt_rhs)
                    or re.search(r"=\s*(?:[A-Za-z0-9_.]*\.)?(?:rejected|faulted|deviceFaulted|queueFaulted|entropyFaulted)\b", stmt_rhs)
                    or "¬" in stmt_rhs
                    or re.search(rf"\b{_CHECKER_IDENT_PAT}\b[^∧\n]*(?<!:)=\s*false\b", stmt_rhs)
                ):
                    errors.append(
                        f"4(c) PositiveWitnessPolarity: `{rel}:{thm.line_start}` positive witness `{thm.name}` "
                        f"bundles negative/error assertions"
                    )
            elif is_negative_witness_name(thm.name):
                mod_neg.append(thm)
                neg_witnesses_total.append(f"{mod}.{thm.name}")
                if _has_top_level_implication(stmt_rhs):
                    errors.append(
                        f"4(c) ConditionalNegativeWitness: `{rel}:{thm.line_start}` negative witness `{thm.name}` "
                        f"must be an unconditional closed ground witness"
                    )
                if (
                    re.search(r"=\s*(?:Except)?\.ok\b", stmt_rhs)
                    or ".isOk = true" in stmt_rhs
                    or re.search(rf"\b{_CHECKER_IDENT_PAT}\b[^∧\n]*(?<!:)=\s*true\b", stmt_rhs)
                ):
                    errors.append(
                        f"4(c) NegativeWitnessPolarity: `{rel}:{thm.line_start}` negative witness `{thm.name}` "
                        f"bundles positive-acceptance assertions alongside rejection"
                    )
                if _count_top_level_conjuncts(stmt_rhs) > 16:
                    errors.append(
                        f"4(c) BundledMultiClauseNegativeWitness: `{rel}:{thm.line_start}` `{thm.name}` "
                        f"bundles >16 top-level conjuncts; split into focused negative witnesses"
                    )
            elif is_iff_theorem(thm):
                mod_iff.append(thm)
                iff_theorems_total.append(f"{mod}.{thm.name}")
            else:
                mod_conseq.append(thm)
                consequence_theorems_total.append(f"{mod}.{thm.name}")

        if mod in wit_proof_mods:
            if not mod_pos:
                errors.append(f"4(c) MissingPositiveWitnesses: `{rel}` has 0 positive acceptance witnesses (`pos_*`)")
            if not mod_neg:
                errors.append(f"4(c) MissingNegativeWitnesses: `{rel}` has 0 single-clause negative witnesses (`neg_*`)")
        if mod in DECLARATIVE_PROOF_MODULES and not mod_iff:
            errors.append(f"4(c) MissingIffEquivalence: `{rel}` has 0 `exec ↔ decl` (`*_iff*`) equivalence theorems")
        if mod in CONSEQUENCE_PROOF_MODULES and not mod_conseq:
            errors.append(
                f"4(c) MissingConsequenceTheorems: `{rel}` has 0 downstream semantic consequence theorems"
            )

    if not pos_witnesses_total:
        errors.append("4(c) MissingPositiveWitnesses: `Device/Proofs/` has 0 positive witnesses (`pos_*`)")
    if not neg_witnesses_total:
        errors.append("4(c) MissingNegativeWitnesses: `Device/Proofs/` has 0 negative witnesses (`neg_*`)")

    # Every `step*` / `run*` / `exec*` transition function in `LeanVirtio/Device/*.lean` must be
    # constructively inhabited (directly or via a wrapping caller) by at least one `pos_*` witness.
    all_pos_corpus = "\n".join(inhabited_positive_text)
    spec_all_decls = [
        d
        for rel in _device_spec_rel_paths(lean_root)
        for d in extract_lean_declarations(lean_root, rel)
        if d.kind == "def"
    ]
    spec_step_decls = [
        d
        for d in spec_all_decls
        if re.match(r"^(?:step|run|exec)(?:[A-Z_]|$)", d.name.rsplit(".", 1)[-1])
    ]
    directly_inhabited: Set[str] = {
        d.name.rsplit(".", 1)[-1]
        for d in spec_step_decls
        if _word_occurrences(d.name.rsplit(".", 1)[-1], all_pos_corpus) > 0
    }
    inhabited_set: Set[str] = set(directly_inhabited)
    step_by_short = {d.name.rsplit(".", 1)[-1]: d for d in spec_step_decls}
    changed = True
    while changed:
        changed = False
        for caller_name in list(inhabited_set):
            caller_decl = step_by_short.get(caller_name)
            if caller_decl is None:
                continue
            for callee_name in step_by_short:
                if callee_name not in inhabited_set and _word_occurrences(callee_name, caller_decl.stripped_text) > 0:
                    inhabited_set.add(callee_name)
                    changed = True

    uninhabited_transitions: List[str] = []
    for step_fn in sorted(step_by_short):
        if step_fn not in inhabited_set:
            uninhabited_transitions.append(step_fn)
            errors.append(
                f"4(c) UninhabitedTransitionPrecondition: transition `{step_fn}` has zero unconditional "
                f"positive reachability witnesses in `Device/Proofs/` (vacuity hazard)"
            )

    return errors, {
        "positive_witness_count": len(pos_witnesses_total),
        "negative_witness_count": len(neg_witnesses_total),
        "iff_theorem_count": len(iff_theorems_total),
        "consequence_theorem_count": len(consequence_theorems_total),
        "inhabited_transition_count": len(inhabited_set),
        "total_transition_count": len(step_by_short),
        "uninhabited_transitions": uninhabited_transitions,
    }


def check_device_polarity_coverage(lean_root: Path) -> Tuple[List[str], Dict[str, Any]]:
    """Family 4(d): Verify all 12 OASIS §6 reserved feature bits are modeled in `Device/Common.lean`,
    and verify dual-polarity coverage across transports (PCI/MMIO), ring formats (Split/Packed),
    Entropy fill modes (full/partial/faulted), and feature acceptance vs rejection in `Device/Proofs/**`."""
    errors: List[str] = []
    src_root = _spec_src_root(lean_root)
    common_path = src_root / "LeanVirtio" / "Spec" / "Device" / "Framework.lean"
    if not common_path.is_file():
        common_path = src_root / "LeanVirtio" / "Device" / "Common.lean"
    if not common_path.is_file():
        return ["4(d) MissingFrameworkSpec: `LeanVirtio/Spec/Device/Framework.lean` does not exist"], {}

    common_corpus = strip_lean_comments_and_strings(common_path.read_text(encoding="utf-8"))
    proof_rels = _device_proof_rel_paths(lean_root)
    proof_corpus = "\n".join(
        strip_lean_comments_and_strings((src_root / r).read_text(encoding="utf-8"))
        for r in proof_rels
        if (src_root / r).is_file()
    )

    missing_reserved: List[str] = []
    for oasis_name, bit_idx in OASIS_RESERVED_FEATURE_BITS:
        if _word_occurrences(oasis_name, common_corpus) == 0:
            missing_reserved.append(f"{oasis_name}({bit_idx})")
            errors.append(
                f"4(d) MissingReservedFeatureBit: `{oasis_name}` (bit {bit_idx}) not modeled in `Device/Common.lean`"
            )

    # Separate positive & negative witness texts for dual-polarity transport/ring/fill coverage
    pos_texts: List[str] = []
    neg_texts: List[str] = []
    for rel in proof_rels:
        for d in extract_lean_declarations(lean_root, rel):
            if d.kind != "theorem":
                continue
            if is_positive_witness_name(d.name):
                pos_texts.append(d.stripped_text)
            elif is_negative_witness_name(d.name):
                neg_texts.append(d.stripped_text)
    pos_corpus = "\n".join(pos_texts)
    neg_corpus = "\n".join(neg_texts)

    polarity_gaps: List[str] = []

    def _req_axis(tag: str, ok: bool, msg: str) -> None:
        if not ok:
            polarity_gaps.append(tag)
            errors.append(f"4(d) DevicePolarityGap ({tag}): {msg}")

    # 1. Dual-polarity transport coverage (PCI & MMIO in both pos_* and neg_*)
    _req_axis(
        "transport:pci:pos",
        bool(re.search(r"\b(?:stepEntropyPci|runEntropyPciTrace|stepPciDevice|mkEntropyPciConfig|\.pci)\b", pos_corpus)),
        "PCI transport is not exercised in any `pos_*` witness",
    )
    _req_axis(
        "transport:pci:neg",
        bool(re.search(r"\b(?:stepEntropyPci|runEntropyPciTrace|stepPciDevice|mkEntropyPciConfig|\.pci)\b", neg_corpus)),
        "PCI transport is not exercised in any `neg_*` witness",
    )
    _req_axis(
        "transport:mmio:pos",
        bool(re.search(r"\b(?:stepEntropyMmio|runEntropyMmioTrace|stepMmioDevice|mkEntropyMmioConfig|\.mmio)\b", pos_corpus)),
        "MMIO transport is not exercised in any `pos_*` witness",
    )
    _req_axis(
        "transport:mmio:neg",
        bool(re.search(r"\b(?:stepEntropyMmio|runEntropyMmioTrace|stepMmioDevice|mkEntropyMmioConfig|\.mmio)\b", neg_corpus)),
        "MMIO transport is not exercised in any `neg_*` witness",
    )

    # 2. Dual-polarity ring-format coverage (Split & Packed in pos_* and neg_*)
    _req_axis(
        "ring:split:pos",
        bool(re.search(r"\b(?:popSplit|completeSplit|serveSplit|completedSplit|servedSplit)\b", pos_corpus)),
        "Split ring execution is not exercised in any `pos_*` witness",
    )
    _req_axis(
        "ring:packed:pos",
        bool(re.search(r"\b(?:popPacked|completePacked|servePacked|completedPacked|servedPacked)\b", pos_corpus)),
        "Packed ring execution is not exercised in any `pos_*` witness",
    )
    _req_axis(
        "ring:split:neg",
        bool(re.search(r"\b(?:popSplit|completeSplit|serveSplit)\b", neg_corpus)),
        "Split ring fault/rejection is not exercised in any `neg_*` witness",
    )
    _req_axis(
        "ring:packed:neg",
        bool(
            re.search(r"\b(?:VIRTIO_F_RING_PACKED|popPacked|completePacked|servePacked)\b", neg_corpus)
            or (
                re.search(r"\b(?:stepPciDeviceCompletePacked|stepMmioDeviceCompletePacked|completePacked)\b", proof_corpus)
                and re.search(r"\b(?:queueFaulted|deviceFaulted|blockedNotOperational)\b", proof_corpus)
            )
        ),
        "Packed ring/feature rejection is not exercised across `Device/Proofs/`",
    )

    # 3. Dual-polarity Entropy feature & reset coverage across Device/Proofs/**
    for feat_axis in (
        "VIRTIO_F_VERSION_1",
        "VIRTIO_F_RING_PACKED",
        "VIRTIO_F_IN_ORDER",
        "VIRTIO_F_SR_IOV",
        "VIRTIO_F_ADMIN_VQ",
        "VIRTIO_F_NOTIF_CONFIG_DATA",
        "VIRTIO_F_NOTIFICATION_DATA",
        "VIRTIO_F_SUSPEND",
    ):
        _req_axis(
            f"feature:{feat_axis}:pos",
            _word_occurrences(feat_axis, pos_corpus) > 0 or _word_occurrences(feat_axis, proof_corpus) > 0,
            f"feature `{feat_axis}` is not exercised in `Device/Proofs/`",
        )
        _req_axis(
            f"feature:{feat_axis}:neg",
            _word_occurrences(feat_axis, neg_corpus) > 0 or _word_occurrences(feat_axis, proof_corpus) > 1,
            f"feature `{feat_axis}` lacks negative/dual-polarity coverage in `Device/Proofs/`",
        )
    _req_axis(
        "feature:VIRTIO_F_RING_RESET:pos",
        _word_occurrences("VIRTIO_F_RING_RESET", proof_corpus) > 0,
        "feature `VIRTIO_F_RING_RESET` is not exercised in `Device/Proofs/`",
    )
    _req_axis(
        "feature:VIRTIO_F_INDIRECT_DESC:pos",
        _word_occurrences("VIRTIO_F_INDIRECT_DESC", proof_corpus) > 0,
        "feature `VIRTIO_F_INDIRECT_DESC` is not exercised in `Device/Proofs/`",
    )

    _req_axis(
        "fill:partial",
        "maxChunk" in proof_corpus and "some" in proof_corpus,
        "partial entropy fill (`maxChunk := some ...`) not covered in `Device/Proofs/`",
    )
    _req_axis(
        "fill:fault_readable",
        "forbiddenReadableBuffers" in proof_corpus or "readableForbidden" in proof_corpus,
        "device-readable buffer rejection (§5.4.6.1) not covered in `Device/Proofs/`",
    )
    _req_axis(
        "fill:fault_zero_cap",
        "zeroWritableCapacity" in proof_corpus or "zeroWritableCap" in proof_corpus,
        "zero-writable-capacity rejection (§5.4.6.2) not covered in `Device/Proofs/`",
    )
    _req_axis(
        "fill:fault_empty_entropy",
        "emptyEntropySource" in proof_corpus or "emptyEntropy" in proof_corpus,
        "empty-entropy-source rejection (§5.4.6.2) not covered in `Device/Proofs/`",
    )

    # 4. Dual-polarity §5.3 Console coverage across Device/Proofs/Console*
    con_pos_texts: List[str] = []
    con_neg_texts: List[str] = []
    for rel in proof_rels:
        for d in extract_lean_declarations(lean_root, rel):
            if d.kind != "theorem":
                continue
            if d.name.startswith("pos_console_"):
                con_pos_texts.append(d.stripped_text)
            elif d.name.startswith("neg_console_"):
                con_neg_texts.append(d.stripped_text)
    con_pos_corpus = "\n".join(con_pos_texts)
    con_neg_corpus = "\n".join(con_neg_texts)
    _req_axis(
        "console:pos_and_neg_witnesses",
        bool(con_pos_corpus) and bool(con_neg_corpus),
        "Console lacks paired `pos_console_*` and `neg_console_*` witnesses in `Device/Proofs/`",
    )
    if (src_root / "LeanVirtio/Spec/Device/Console/Protocol.lean").is_file() and (
        "ConsoleDeviceControlEmitValid" in (src_root / "LeanVirtio/Spec/Device/Console/Protocol.lean").read_text(encoding="utf-8")
    ):
        for con_axis, pat, desc in (
            ("console:transport:pci:pos", r"\b(?:stepConsolePci|mkConsolePciConfig)\b", "Console PCI pos witness"),
            ("console:transport:pci:neg", r"\b(?:stepConsolePciEmergWrite|mkConsolePciConfig|consoleOfferedFeaturesCheck\s+\.pci)\b", "Console PCI neg witness"),
            ("console:transport:mmio:pos", r"\b(?:stepConsoleMmio|mkConsoleMmioConfig)\b", "Console MMIO pos witness"),
            ("console:transport:mmio:neg", r"\b(?:stepConsoleMmioEmergWrite|mkConsoleMmioConfig|consoleOfferedFeaturesCheck\s+\.mmio)\b", "Console MMIO neg witness"),
            ("console:feature:F_SIZE", r"\bVIRTIO_CONSOLE_F_SIZE\b", "Console F_SIZE coverage"),
            ("console:feature:F_MULTIPORT", r"\bVIRTIO_CONSOLE_F_MULTIPORT\b", "Console F_MULTIPORT coverage"),
            ("console:feature:F_EMERG_WRITE", r"\bVIRTIO_CONSOLE_F_EMERG_WRITE\b", "Console F_EMERG_WRITE coverage"),
            ("console:fault:writable_forbidden", r"\bforbiddenWritableBuffers\b", "Console transmitq writable rejection"),
            ("console:handshake:device_ready_neg", r"\bdeviceReady\b", "Console DEVICE_READY ordering negative witness"),
            ("console:handshake:port_ready_neg", r"\bportReady\b", "Console PORT_READY ordering negative witness"),
            ("console:handshake:resize_console_neg", r"\bresize\b", "Console RESIZE console-port negative witness"),
        ):
            corpus = con_pos_corpus if con_axis.endswith(":pos") else (
                con_neg_corpus if con_axis.endswith(":neg") or con_axis.endswith("_neg") or "fault:" in con_axis else proof_corpus
            )
            _req_axis(con_axis, bool(re.search(pat, corpus)), f"missing {desc} in `Device/Proofs/`")

    return errors, {
        "missing_reserved_bits": missing_reserved,
        "polarity_gaps": polarity_gaps,
    }


def check_split_and_overlay_compat(lean_root: Path) -> Tuple[List[str], Dict[str, Any]]:
    """Family 4(e): Verify Apache 2.0 headers, Lean 4 `module` syntax, and
    top-level import structure across `LeanVirtio/Device` and `Oracle/Device`."""
    errors: List[str] = []
    checks_run: List[str] = []

    # Verify every `.lean` file in `LeanVirtio/Device.lean`, `LeanVirtio/Device/**`, and
    # `Oracle/Device/**` has Apache 2.0 header, Lean 4 `module` declaration, and >= 1 import.
    src_root = _spec_src_root(lean_root)
    if _uses_new_device_layout(lean_root):
        candidate_dirs = [
            src_root / "LeanVirtio" / "Spec" / "Device",
            src_root / "LeanVirtio" / "Proofs" / "Device",
            src_root / "LeanVirtio" / "Proofs" / "Witnesses" / "Device",
            src_root / "LeanVirtio" / "Oracle" / "Device",
        ]
        candidate_files: List[Path] = [
            p for p in (
                src_root / "LeanVirtio" / "Spec" / "Device.lean",
                src_root / "LeanVirtio" / "Proofs" / "Device.lean",
            ) if p.is_file()
        ]
    else:
        candidate_dirs = [src_root / "LeanVirtio" / "Device", src_root / "Oracle" / "Device"]
        candidate_files = []
        if (src_root / "LeanVirtio" / "Device.lean").is_file():
            candidate_files.append(src_root / "LeanVirtio" / "Device.lean")
    for cdir in candidate_dirs:
        if cdir.is_dir():
            candidate_files.extend(sorted(cdir.rglob("*.lean")))

    for lf in candidate_files:
        rel = lf.relative_to(src_root).as_posix()
        txt = lf.read_text(encoding="utf-8")
        lines = txt.splitlines()
        if "Copyright 2026 Google LLC" not in txt[:300]:
            errors.append(f"4(e) MissingGoogleApacheHeader: `{rel}` lacks `Copyright 2026 Google LLC` header")
        if not any(ln.strip() == "module" for ln in lines):
            errors.append(f"4(e) MissingModuleKeyword: `{rel}` lacks Lean 4 `module` declaration")
        if not any(_IMPORT_LINE_RE.match(ln) for ln in lines):
            errors.append(
                f"4(e) MissingTopLevelImport: `{rel}` has zero `(public|meta)? import ...` lines "
                f"(required by Lean 4 `module` system)"
            )
    checks_run.append("lean_header_module_and_import_shape")

    return errors, {"compat_checks_run": checks_run}


def _load_or_build_export_json(lean_root: Path) -> Optional[Dict[str, Any]]:
    """Run `trace_export` into an isolated `/tmp` JSON file (never writing inside the repo)
    when `.lake/build/bin/trace_export` exists."""
    export_bin = lean_root / ".lake" / "build" / "bin" / "trace_export"
    if not export_bin.is_file():
        return None
    with tempfile.TemporaryDirectory(prefix="lv_device_export_") as tmp:
        out_json = Path(tmp) / "export.json"
        proc = subprocess.run(
            ["lake", "env", str(export_bin), "--out", str(out_json)],
            cwd=str(lean_root),
            env=lean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0 or not out_json.is_file():
            return None
        return json.loads(out_json.read_text(encoding="utf-8"))


def audit_device_hygiene(
    lean_root: Path = LEAN_VIRTIO_DIR,
    *,
    use_kernel_export: bool = True,
    check_repo_gates: bool = True,
) -> Dict[str, Any]:
    """Run all Family 4 Static + Kernel-Reflection Spec & Witness Hygiene checks `(a)`-`(e)`."""
    export_data = _load_or_build_export_json(lean_root) if use_kernel_export else None

    errs_a, meta_a = check_dead_and_duplicate_helpers(lean_root, export_data)
    errs_b, meta_b = check_wildcard_binders(lean_root)
    errs_c, meta_c = check_witnesses_and_vacuity(lean_root, export_data)
    errs_d, meta_d = check_device_polarity_coverage(lean_root)
    errs_e, meta_e = check_split_and_overlay_compat(lean_root) if check_repo_gates else ([], {"compat_checks_run": []})

    all_errors = errs_a + errs_b + errs_c + errs_d + errs_e
    return {
        "clean": len(all_errors) == 0,
        "error_count": len(all_errors),
        "errors": all_errors,
        "kernel_export_loaded": export_data is not None,
        "dead_helper_audit": meta_a,
        "wildcard_audit": meta_b,
        "witness_and_vacuity_audit": meta_c,
        "polarity_coverage_audit": meta_d,
        "split_and_overlay_compat": meta_e,
    }


# ---------------------------------------------------------------------------
# Families 1, 2, & 3: Out-of-Tree AST Mutation Runner (`S*`, `P*`, `M*`)
# ---------------------------------------------------------------------------

def _inject_warning_as_error_false_preserving_lines(txt: str) -> str:
    """In an isolated `/tmp` mutant copy only, place `set_option warningAsError false` onto an
    existing blank line right after the last `(public|meta)? import ...` (preserving exact
    1-based line numbers in Lean 4 `module` files) so unused-variable warnings never masquerade
    as theorem kills."""
    if "set_option warningAsError false" in txt:
        return txt
    lines = txt.splitlines()
    last_imp = -1
    for idx, ln in enumerate(lines):
        if _IMPORT_LINE_RE.match(ln):
            last_imp = idx
    if last_imp >= 0:
        for scan in range(last_imp + 1, min(len(lines), last_imp + 6)):
            if lines[scan].strip() == "":
                lines[scan] = "set_option warningAsError false"
                return "\n".join(lines) + ("\n" if txt.endswith("\n") else "")
        lines.insert(last_imp + 1, "set_option warningAsError false")
        return "\n".join(lines) + ("\n" if txt.endswith("\n") else "")
    return "set_option warningAsError false\n" + txt


def apply_edits(base_dir: Path, edits: Tuple[SpecEdit, ...]) -> None:
    src_root = _spec_src_root(base_dir)
    now = time.time() + 5.0
    touched: Set[Path] = set()
    for ed in edits:
        path = src_root / ed.rel_path
        txt = path.read_text(encoding="utf-8")
        if ed.old not in txt:
            raise RuntimeError(f"Edit target not found in {ed.rel_path}:\n{ed.old!r}")
        new_txt = txt.replace(ed.old, ed.new) if ed.count == 0 else txt.replace(ed.old, ed.new, ed.count)
        if new_txt == txt:
            raise RuntimeError(f"Edit produced no change in {ed.rel_path}")
        path.write_text(new_txt, encoding="utf-8")
        touched.add(path)
    for path in touched:
        relaxed = _inject_warning_as_error_false_preserving_lines(path.read_text(encoding="utf-8"))
        path.write_text(relaxed, encoding="utf-8")
        os.utime(path, (now, now))


def _mutant_targets_device_spec(mutant: DeviceMutant) -> bool:
    return any(ed.rel_path.startswith(("LeanVirtio/Spec/Device/", "LeanVirtio/Device/")) for ed in mutant.edits)


def validate_all_mutants_apply(
    lean_root: Path = LEAN_VIRTIO_DIR,
    mutants: Sequence[DeviceMutant] = MUTANTS,
) -> int:
    """Verify syntactically in memory that every registered mutant applies cleanly."""
    seen_ids: Set[str] = set()
    file_cache: Dict[str, str] = {}
    valid_categories = {"conjunct_drop", "paired_clause", "oracle_scenario"}

    for m in mutants:
        if m.mutant_id in seen_ids:
            raise RuntimeError(f"Duplicate mutant_id: {m.mutant_id}")
        seen_ids.add(m.mutant_id)
        if m.category not in valid_categories:
            raise RuntimeError(f"{m.mutant_id}: unknown category {m.category!r}")
        if not m.edits:
            raise RuntimeError(f"{m.mutant_id}: empty edits tuple")

        staged: Dict[str, str] = {}
        for ed in m.edits:
            is_dev_spec = ed.rel_path.startswith(("LeanVirtio/Spec/Device/", "LeanVirtio/Device/")) and "/Proofs/" not in ed.rel_path
            is_oracle_eval = ed.rel_path in {"LeanVirtio/Oracle/Device/Eval.lean", "Oracle/Device/Eval.lean"} and m.category == "oracle_scenario"
            if not (is_dev_spec or is_oracle_eval):
                raise RuntimeError(
                    f"{m.mutant_id}: mutant edit must target a Device spec module "
                    f"(or LeanVirtio/Oracle/Device/Eval.lean for oracle_scenario), got {ed.rel_path!r}"
                )
            if ed.rel_path not in staged:
                if ed.rel_path not in file_cache:
                    fpath = _spec_src_root(lean_root) / ed.rel_path
                    if not fpath.is_file():
                        raise FileNotFoundError(f"{m.mutant_id}: missing target file {fpath}")
                    file_cache[ed.rel_path] = fpath.read_text(encoding="utf-8")
                staged[ed.rel_path] = file_cache[ed.rel_path]
            txt = staged[ed.rel_path]
            if ed.old not in txt:
                raise RuntimeError(f"{m.mutant_id}: edit target not found in {ed.rel_path}:\n{ed.old!r}")
            new_txt = txt.replace(ed.old, ed.new) if ed.count == 0 else txt.replace(ed.old, ed.new, ed.count)
            if new_txt == txt:
                raise RuntimeError(f"{m.mutant_id}: edit produced no change in {ed.rel_path}")
            staged[ed.rel_path] = new_txt

    return len(mutants)


_LEAN_ERR_LOC_RE = re.compile(
    r"^(?:error:\s*([^\s:]+\.lean):(\d+):(\d+):\s*(.*)|([^\s:]+\.lean):(\d+):(\d+):\s*error:\s*(.*))$"
)


def _classify_lean_errors(
    dst_root: Path,
    combined_output: str,
) -> Dict[str, Any]:
    """Map Lean compiler errors to enclosing declarations, separating broken non-theorems
    from `*_iff` vs downstream consequence kills."""
    spans_cache: Dict[str, List[DeclSpan]] = {}
    broken_non_theorems: List[str] = []
    broken_iff_theorems: List[str] = []
    killing_consequence_theorems: List[str] = []
    unmapped_errors: List[str] = []
    first_error: Optional[str] = None

    for raw_ln in combined_output.splitlines():
        s_ln = raw_ln.strip()
        if "error:" in s_ln and "build failed" not in s_ln and first_error is None:
            first_error = s_ln
        m = _LEAN_ERR_LOC_RE.match(s_ln)
        if not m:
            continue
        if m.group(1) is not None:
            raw_path, line_s, _col_s, msg = m.group(1), m.group(2), m.group(3), m.group(4)
        else:
            raw_path, line_s, _col_s, msg = m.group(5), m.group(6), m.group(7), m.group(8)
        line_no = int(line_s)
        p = Path(raw_path)
        if p.is_absolute():
            try:
                rel = p.resolve().relative_to(dst_root.resolve()).as_posix()
            except ValueError:
                rel = p.as_posix()
        else:
            rel = p.as_posix().lstrip("./")
        rel = rel.removeprefix("spec/")

        if rel not in spans_cache:
            spans_cache[rel] = extract_lean_declarations(dst_root, rel)

        enclosing = next(
            (sp for sp in spans_cache[rel] if sp.line_start <= line_no <= sp.line_end),
            None,
        )
        if enclosing is None and "/Proofs/" in rel:
            preceding_thms = [
                sp for sp in spans_cache[rel] if sp.kind == "theorem" and sp.line_start <= line_no
            ]
            if preceding_thms:
                enclosing = preceding_thms[-1]

        if enclosing is None:
            tag = f"{rel}:{line_no}:{msg[:80]}"
            if tag not in unmapped_errors:
                unmapped_errors.append(tag)
            if "/Proofs/" in rel:
                if tag not in killing_consequence_theorems:
                    killing_consequence_theorems.append(tag)
            elif tag not in broken_non_theorems:
                broken_non_theorems.append(tag)
        elif enclosing.kind != "theorem":
            tag = f"{rel}:{enclosing.name}({enclosing.kind})"
            if "/Proofs/" in rel:
                if tag not in killing_consequence_theorems:
                    killing_consequence_theorems.append(tag)
            elif tag not in broken_non_theorems:
                broken_non_theorems.append(tag)
        elif is_iff_theorem(enclosing):
            tag = f"{rel}:{enclosing.name}"
            if tag not in broken_iff_theorems:
                broken_iff_theorems.append(tag)
        else:
            tag = f"{rel}:{enclosing.name}"
            if tag not in killing_consequence_theorems:
                killing_consequence_theorems.append(tag)

    return {
        "first_lean_error": first_error,
        "broken_non_theorems": broken_non_theorems,
        "broken_iff_theorems": broken_iff_theorems,
        "killing_consequence_theorems": killing_consequence_theorems,
        "unmapped_errors": unmapped_errors,
    }


def _prepare_oracle_only_copy(dst: Path, touched_spec_rels: Sequence[str]) -> None:
    """In an isolated `/tmp` copy ONLY (when `LeanVirtio.Device` had an inline theorem fail),
    relax `warningAsError` and stub only inline `theorem` bodies in touched spec files so
    `lean_virtio_oracle` compiles native code."""
    now = time.time() + 10.0
    src_dst = _spec_src_root(dst)
    ddir = src_dst / DEVICE_REL_DIR
    all_spec_rels = (
        [p.relative_to(src_dst).as_posix() for p in sorted(ddir.glob("*.lean")) if p.name != "Proofs.lean"]
        if ddir.is_dir()
        else list(touched_spec_rels)
    )
    for rel in set(touched_spec_rels) | set(all_spec_rels):
        sp = src_dst / rel
        if not sp.is_file():
            continue
        s_txt = _inject_warning_as_error_false_preserving_lines(sp.read_text(encoding="utf-8"))
        lines = s_txt.splitlines()
        out_lines: List[str] = []
        i = 0
        while i < len(lines):
            if re.match(
                r"^(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+)*(?:theorem|lemma)\s+",
                lines[i].lstrip(),
            ):
                sig_lines = [lines[i]]
                i += 1
                while i < len(lines) and ":=" not in sig_lines[-1]:
                    sig_lines.append(lines[i])
                    i += 1
                before_assign = "\n".join(sig_lines).split(":=", 1)[0]
                out_lines.append(before_assign + ":= by sorry")
                while i < len(lines) and (lines[i] == "" or lines[i].startswith("  ")):
                    i += 1
                out_lines.append("")
                continue
            out_lines.append(lines[i])
            i += 1
        sp.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
        os.utime(sp, (now, now))


def build_single_violation_device_scenarios() -> List[Tuple[str, str]]:
    """Surgical 1-to-1 single-violation & boundary scenarios paired with `M01`..`M24`
    across all 3 `DEVICE_ENTROPY_*` opcodes to guarantee zero multi-violation scenario masking."""
    return [
        # DEVICE_ENTROPY_CONFIG (M01..M05)
        ("sv_m01_cfg_devid", "DEVICE_ENTROPY_CONFIG|pci|0|0x100000000|0x100000000|NONE"),
        ("sv_m02_cfg_dev_bit0", "DEVICE_ENTROPY_CONFIG|pci|0|0x100000001|0x100000001|NONE"),
        ("sv_m03_cfg_mmio_pci_only", "DEVICE_ENTROPY_CONFIG|mmio|0|0x8100000000|0x100000000|NONE"),
        ("sv_m04_cfg_sriov_no_cap", "DEVICE_ENTROPY_CONFIG|pci|0|0x2100000000|0x2100000000|NONE"),
        ("sv_m05_cfg_zero_space", "DEVICE_ENTROPY_CONFIG|pci|0|0x100000000|0x100000000|R:0:4"),
        # DEVICE_ENTROPY_REQUEST (M06..M12)
        ("sv_m06_req_readable", "DEVICE_ENTROPY_REQUEST|0x10000,4|0x20000,8|deadbeef|4"),
        ("sv_m07_req_zero_len_read", "DEVICE_ENTROPY_REQUEST|0x10000,0|0x20000,8|aa|1"),
        ("sv_m08_req_zero_wcap", "DEVICE_ENTROPY_REQUEST|-|0x20000,0|aa|1"),
        ("sv_m09_req_empty_entropy", "DEVICE_ENTROPY_REQUEST|-|0x20000,8|-|0"),
        ("sv_m10_req_used_gt_cap", "DEVICE_ENTROPY_REQUEST|-|0x20000,4|aabbccdd|5"),
        ("sv_m11_req_len_mismatch", "DEVICE_ENTROPY_REQUEST|-|0x20000,8|aabbcc|2"),
        ("sv_m12_req_reject_mem_clean", "DEVICE_ENTROPY_REQUEST|0x20000,4|0x20000,8|deadbeef|4|exec"),
        # DEVICE_ENTROPY_TRACE (M13..M21)
        (
            "sv_m13_trace_pci_empty_uc",
            "DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x1000000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;"
            "WC:0x14:1:15;UC:0:-;ISR",
        ),
        (
            "sv_m14_trace_mmio_empty_uc",
            "DEVICE_ENTROPY_TRACE|mmio|0x100000000|16|0,0x1000000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;"
            "W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;"
            "W:0x70:4:15;UC:0:-;R:0xFC:4;R:0x60:4",
        ),
        (
            "sv_m15_trace_pci_dev_feat_fok",
            "DEVICE_ENTROPY_TRACE|pci|0x100000001|16|0,0x1000000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:0;WC:0x0C:4:1;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11",
        ),
        (
            "sv_m16_trace_mmio_dev_feat_fok",
            "DEVICE_ENTROPY_TRACE|mmio|0x4000100000000|16|0,0x1000000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x40001;W:0x70:4:11",
        ),
        (
            "sv_m17_trace_pci_reset",
            "DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x1000000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;"
            "WC:0x14:1:15;ESERVE_S:0:1:0:0x20000:8:2:0:0;WC:0x14:1:0",
        ),
        (
            "sv_m18_trace_mmio_reset",
            "DEVICE_ENTROPY_TRACE|mmio|0x100000000|16|0,0x1000000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;"
            "W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;"
            "W:0x70:4:15;ESERVE_S:0:1:0:0x20000:8:2:0:0;W:0x70:4:0",
        ),
        (
            "sv_m19_trace_max_chunk",
            "DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x1000000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;"
            "WC:0x14:1:15;ESERVE_S:0:1:0:0x20000:16:2:0:0|0:0:0:4",
        ),
        (
            "sv_m20_trace_pci_ooo",
            "DEVICE_ENTROPY_TRACE|pci|0x900000000|16|0,0x1000000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:9;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;"
            "WC:0x14:1:15;EPOP_S:0:1:0:0x20000:8:2;EPOP_S:0:2:1:0x21000:8:2;EFILL:1:-:0",
        ),
        (
            "sv_m21_trace_mmio_ooo",
            "DEVICE_ENTROPY_TRACE|mmio|0xd00000000|16|0,0x1000000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0xd;W:0x70:4:11;"
            "W:0x38:4:5;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x2010;W:0x44:4:1;"
            "W:0x70:4:15;EPOP_P:0:0:0x20000:8:10:0x82;EPOP_P:0:1:0x21000:8:11:0x82;EFILL:11:-:0",
        ),
        # LeanVirtio/Oracle/Device/Eval.lean Parser & Range Guards (M22..M24)
        ("sv_m22_eval_exec_range_cap", "DEVICE_ENTROPY_REQUEST|0x10000,70000|0x20000,4|aa|1|exec"),
        ("sv_m23_eval_zero_qmax", "DEVICE_ENTROPY_TRACE|pci|0x100000000|0|0,0x10000|NONE"),
        ("sv_m24_eval_cfg_width_256", "DEVICE_ENTROPY_CONFIG|pci|0|0x100000000|0x100000000|R:0:256"),
        # DEVICE_CONSOLE_* 1-to-1 Single-Violation Scenarios (M25..M32)
        ("sv_m25_con_cfg_devid", "DEVICE_CONSOLE_CONFIG|pci|0|0|1|0x100000000|0x100000000|80|25|0"),
        ("sv_m26_con_cfg_undef_bit3", "DEVICE_CONSOLE_CONFIG|pci|0|0|1|0x100000008|0x100000008|80|25|0"),
        ("sv_m27_con_ctrl_add_before_dev_ready", "DEVICE_CONSOLE_CONTROL|2|DADD:0"),
        ("sv_m28_con_ctrl_name_before_port_ready", "DEVICE_CONSOLE_CONTROL|2|GDEV:1;DADD:0;DNAME:0:74747930"),
        ("sv_m29_con_ctrl_resize_non_console", "DEVICE_CONSOLE_CONTROL|2|GDEV:1;DADD:0;GPORT:0:1;DRES:0:80:25"),
        ("sv_m30_con_ctrl_name_nul", "DEVICE_CONSOLE_CONTROL|2|GDEV:1;DADD:0;GPORT:0:1;DNAME:0:610062"),
        ("sv_m31_con_trace_pci_emerg_no_feat", "DEVICE_CONSOLE_TRACE|pci|0|1|0x100000000|16|0,0x1000000|EMERG:8:4:0x41"),
        (
            "sv_m32_con_trace_pci_tx_writable",
            "DEVICE_CONSOLE_TRACE|pci|0|1|0x100000000|16|0,0x1000000|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x16:2:1;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;"
            "WC:0x14:1:15;ESERVE_S:1:1:0:0x20000:8:2:0:0",
        ),
    ]


def discover_device_scenarios(
    lean_root: Path = LEAN_VIRTIO_DIR,
    extra_scenarios: Optional[Sequence[Tuple[str, str]]] = None,
) -> List[Tuple[str, str]]:
    """Collect `(scenario_name, oracle_stdin_line)` pairs across:
      1. Caller-supplied `extra_scenarios`;
      2. Built-in 1-to-1 single-violation scenarios (`build_single_violation_device_scenarios()`)
         when `LeanVirtio/Oracle/Device/Eval.lean` exists;
      3. Static JSON device vector suites under `tests/oracle/vectors/*device*.json`.
    """
    collected: List[Tuple[str, str]] = []
    seen_names: Set[str] = set()

    def _add(nm: str, cmd: str) -> None:
        clean_cmd = cmd.strip()
        if not clean_cmd:
            return
        key = nm if nm not in seen_names else f"{nm}__{len(collected)}"
        seen_names.add(key)
        collected.append((key, clean_cmd))

    if extra_scenarios:
        for nm, cmd in extra_scenarios:
            _add(nm, cmd)

    src_root = _spec_src_root(lean_root)
    if (src_root / "LeanVirtio" / "Oracle" / "Device" / "Eval.lean").is_file() or (src_root / "Oracle" / "Device" / "Eval.lean").is_file():
        for nm, cmd in build_single_violation_device_scenarios():
            _add(nm, cmd)

    vec_dir = lean_root / "tests" / "oracle" / "vectors"
    if not vec_dir.is_dir():
        vec_dir = src_root / "vectors"
    if vec_dir.is_dir():
        for vf in sorted(vec_dir.glob("*device*.json")):
            try:
                vdoc = json.loads(vf.read_text(encoding="utf-8"))
                for idx, v in enumerate(vdoc.get("vectors", ())):
                    raw_cmd = v.get("command") or v.get("line") or v.get("cmd") or v.get("oracle_line")
                    if isinstance(raw_cmd, str):
                        vid = str(v.get("id") or v.get("name") or idx)
                        _add(f"{vf.stem}:{vid}", raw_cmd)
            except Exception:  # noqa: BLE001
                pass

    return collected


def evaluate_mutant(
    mutant: DeviceMutant,
    scenarios: Sequence[Tuple[str, str]],
    baseline_scenarios: Sequence[str],
    lean_root: Path = LEAN_VIRTIO_DIR,
    spec_target: str = "+LeanVirtio.Spec.Device",
    proofs_target: str = "+LeanVirtio.Proofs.Device",
    oracle_target: str = "lean_virtio_oracle",
) -> Dict[str, Any]:
    """Evaluate a single `DeviceMutant` in an isolated `/tmp` copy of `lean_root`."""
    env = lean_env()
    t0 = time.time()
    targets_spec = _mutant_targets_device_spec(mutant)

    with tempfile.TemporaryDirectory(prefix=f"lv_dmut_{mutant.mutant_id}_") as tmp:
        dst = Path(tmp) / "lean-virtio"

        def _ignore_copy(cur_dir: str, names: List[str]) -> Set[str]:
            rel = Path(cur_dir).resolve().relative_to(lean_root.resolve()).as_posix()
            ignored: Set[str] = set()
            for n in names:
                if n in {".git", ".beam", "__pycache__", "dist", "target"}:
                    ignored.add(n)
                elif rel == "." and n in {"third_party", "viewer", "docs"}:
                    ignored.add(n)
                elif rel == "trace" and n == "build":
                    ignored.add(n)
                elif rel == ".lake/build" and n == "bin":
                    ignored.add(n)
                elif rel == ".lake/build/ir" and (n == "Tooling" or n.startswith("TraceExport")):
                    ignored.add(n)
            return ignored

        shutil.copytree(lean_root, dst, ignore=_ignore_copy)
        apply_edits(dst, mutant.edits)

        # Stage 1 & 2: Spec & Proof compilation (for mutants editing `LeanVirtio/Device/`).
        if targets_spec:
            r_spec = subprocess.run(
                ["lake", "build", spec_target],
                cwd=dst,
                env=env,
                capture_output=True,
                text=True,
            )
            spec_ok = r_spec.returncode == 0
            if spec_ok:
                r_proofs = subprocess.run(
                    ["lake", "build", proofs_target],
                    cwd=dst,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                proofs_ok = r_proofs.returncode == 0
                combined_out = r_proofs.stdout + "\n" + r_proofs.stderr
            else:
                proofs_ok = False
                combined_out = r_spec.stdout + "\n" + r_spec.stderr
        else:
            spec_ok = True
            proofs_ok = True
            combined_out = ""

        err_info = _classify_lean_errors(dst, combined_out)
        well_typed_mutant = len(err_info["broken_non_theorems"]) == 0
        killed_by_theorems = targets_spec and (not proofs_ok) and well_typed_mutant
        killed_by_consequence = (
            targets_spec
            and spec_ok
            and well_typed_mutant
            and len(err_info["killing_consequence_theorems"]) > 0
        )
        paired_iff_preserved = len(err_info["broken_iff_theorems"]) == 0

        # Stage 3: Executable `lean_virtio_oracle` scenario kill check.
        or_built = False
        or_build_err: Optional[str] = None
        scen_kills: List[str] = []
        selftest_killed = False
        expected_tag_killed = True

        if mutant.executable_oracle:
            if targets_spec and not spec_ok:
                _prepare_oracle_only_copy(dst, [ed.rel_path for ed in mutant.edits])
            r_or = subprocess.run(
                ["lake", "build", oracle_target],
                cwd=dst,
                env=env,
                capture_output=True,
                text=True,
            )
            or_bin = dst / ".lake" / "build" / "bin" / "lean_virtio_oracle"
            or_built = r_or.returncode == 0 and or_bin.is_file()
            if not or_built:
                or_build_err = (r_or.stdout + "\n" + r_or.stderr)[-400:]
                if not targets_spec:
                    well_typed_mutant = False
            else:
                r_self = subprocess.run(
                    [str(or_bin), "--self-test"],
                    cwd=dst,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                selftest_killed = r_self.returncode != 0
                if scenarios:
                    stdin_payload = "\n".join(cmd for _, cmd in scenarios) + "\n"
                    proc = subprocess.run(
                        [str(or_bin)],
                        input=stdin_payload,
                        text=True,
                        capture_output=True,
                        check=False,
                    )
                    if proc.returncode == 0:
                        mut_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
                        for (nm, _), base_ln, mut_ln in zip(scenarios, baseline_scenarios, mut_lines):
                            if mut_ln != base_ln:
                                scen_kills.append(nm)
                    else:
                        scen_kills.append("<oracle_nonzero_exit>")
                if mutant.expected_scenario_tag is not None:
                    expected_tag_killed = any(
                        mutant.expected_scenario_tag in k for k in scen_kills
                    )

        return {
            "mutant_id": mutant.mutant_id,
            "category": mutant.category,
            "clause_ref": mutant.clause_ref,
            "target_module": mutant.target_module,
            "targets_device_spec": targets_spec,
            "description": mutant.description,
            "executable_oracle": mutant.executable_oracle,
            "expected_scenario_tag": mutant.expected_scenario_tag,
            "algebraically_redundant": mutant.algebraically_redundant,
            "spec_compiled": spec_ok,
            "proofs_compiled": proofs_ok,
            "well_typed_mutant": well_typed_mutant,
            "killed_by_theorems": killed_by_theorems,
            "killed_by_consequence": killed_by_consequence,
            "paired_iff_preserved": paired_iff_preserved,
            "broken_non_theorems": err_info["broken_non_theorems"],
            "broken_iff_theorems": err_info["broken_iff_theorems"],
            "killing_consequence_theorems": err_info["killing_consequence_theorems"],
            "first_lean_error": err_info["first_lean_error"],
            "oracle_built": or_built,
            "oracle_build_err": or_build_err,
            "selftest_killed": selftest_killed,
            "scenario_kill_count": len(scen_kills),
            "scenario_kills_sample": scen_kills[:8],
            "expected_tag_killed": expected_tag_killed,
            "elapsed_sec": round(time.time() - t0, 2),
        }


def run_mutation_suite(
    mutant_ids: Optional[Sequence[str]] = None,
    *,
    mutants: Sequence[DeviceMutant] = MUTANTS,
    extra_scenarios: Optional[Sequence[Tuple[str, str]]] = None,
    workers: int = 8,
    lean_root: Path = LEAN_VIRTIO_DIR,
    spec_target: str = "+LeanVirtio.Spec.Device",
    proofs_target: str = "+LeanVirtio.Proofs.Device",
    oracle_target: str = "lean_virtio_oracle",
) -> Dict[str, Any]:
    """Validate and execute all selected `DeviceMutant`s in parallel `/tmp` sandboxes."""
    validate_all_mutants_apply(lean_root, mutants)
    by_id = get_mutants_by_id(mutants)
    selected = [by_id[mid] for mid in mutant_ids] if mutant_ids else list(mutants)

    scenarios = discover_device_scenarios(lean_root, extra_scenarios)
    baseline_scenarios: List[str] = []
    any_exec = any(m.executable_oracle for m in selected)
    if any_exec:
        oracle_bin = lean_root / ".lake" / "build" / "bin" / "lean_virtio_oracle"
        if not oracle_bin.is_file():
            raise FileNotFoundError(f"Missing compiled oracle binary at {oracle_bin}")
        if scenarios:
            proc = subprocess.run(
                [str(oracle_bin)],
                input="\n".join(cmd for _, cmd in scenarios) + "\n",
                text=True,
                capture_output=True,
                check=True,
            )
            baseline_scenarios = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
            if len(baseline_scenarios) != len(scenarios):
                raise RuntimeError(
                    f"Baseline oracle output line count ({len(baseline_scenarios)}) != scenario count ({len(scenarios)})"
                )

    t0 = time.time()
    rows: List[Dict[str, Any]] = []
    if selected:
        with ProcessPoolExecutor(max_workers=max(1, min(workers, len(selected)))) as pool:
            futs = {
                pool.submit(
                    evaluate_mutant,
                    m,
                    scenarios,
                    baseline_scenarios,
                    lean_root,
                    spec_target,
                    proofs_target,
                    oracle_target,
                ): m.mutant_id
                for m in selected
            }
            for fut in as_completed(futs):
                rows.append(fut.result())

    order = [m.mutant_id for m in selected]
    rows.sort(key=lambda r: order.index(r["mutant_id"]))

    redundant = [r["mutant_id"] for r in rows if r["algebraically_redundant"]]
    malformed_mutants = [r["mutant_id"] for r in rows if not r["well_typed_mutant"]]
    theorem_survivals = [
        r["mutant_id"]
        for r in rows
        if r["targets_device_spec"] and not r["algebraically_redundant"] and not r["killed_by_theorems"]
    ]
    paired_rows = [r for r in rows if r["category"] == "paired_clause"]
    paired_asymmetric = [r["mutant_id"] for r in paired_rows if not r["paired_iff_preserved"]]
    paired_consequence_survivals = [
        r["mutant_id"] for r in paired_rows if not r["killed_by_consequence"]
    ]

    exec_rows = [r for r in rows if r["executable_oracle"] and not r["algebraically_redundant"]]
    oracle_build_failures = [r["mutant_id"] for r in exec_rows if not r["oracle_built"]]
    scenario_survivals = [
        r["mutant_id"]
        for r in exec_rows
        if r["oracle_built"] and r["scenario_kill_count"] == 0 and not r["selftest_killed"]
    ]
    masked_scenario_mutants = [
        r["mutant_id"]
        for r in exec_rows
        if r["oracle_built"] and not r["expected_tag_killed"]
    ]

    return {
        "total_mutants": len(rows),
        "conjunct_drop_count": sum(1 for r in rows if r["category"] == "conjunct_drop"),
        "paired_clause_count": len(paired_rows),
        "oracle_scenario_count": sum(1 for r in rows if r["category"] == "oracle_scenario"),
        "scenario_count": len(scenarios),
        "algebraically_redundant_mutants": redundant,
        "malformed_mutants": malformed_mutants,
        "theorem_survivals": theorem_survivals,
        "paired_asymmetric_mutants": paired_asymmetric,
        "paired_consequence_survivals": paired_consequence_survivals,
        "oracle_build_failures": oracle_build_failures,
        "scenario_survivals": scenario_survivals,
        "masked_scenario_mutants": masked_scenario_mutants,
        "all_passed": (
            not redundant
            and not malformed_mutants
            and not theorem_survivals
            and not paired_asymmetric
            and not paired_consequence_survivals
            and not oracle_build_failures
            and not scenario_survivals
            and not masked_scenario_mutants
        ),
        "wall_sec": round(time.time() - t0, 2),
        "results": rows,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hygiene-only", action="store_true", help="Run Family 4 Static + Kernel Hygiene Auditor only")
    parser.add_argument("--validate-only", action="store_true", help="Validate mutant anchors and run hygiene check")
    parser.add_argument("--mutants", nargs="*", default=None, help="Specific mutant IDs to evaluate")
    parser.add_argument("--workers", type=int, default=8, help="Parallel worker processes")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report path")
    args = parser.parse_args(argv)

    hygiene = audit_device_hygiene(LEAN_VIRTIO_DIR)
    print(
        f"Device hygiene audit: {'PASS' if hygiene['clean'] else 'FAIL'} "
        f"({hygiene['error_count']} issue(s), kernel_export={hygiene['kernel_export_loaded']})"
    )
    for err in hygiene["errors"]:
        print(f"  [HYGIENE] {err}")

    if args.hygiene_only:
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(json.dumps({"hygiene": hygiene}, indent=2) + "\n", encoding="utf-8")
        return 0 if hygiene["clean"] else 1

    if args.validate_only:
        n = validate_all_mutants_apply(LEAN_VIRTIO_DIR, MUTANTS)
        print(f"Validated {n} Device spec mutants cleanly.")
        return 0 if hygiene["clean"] and n > 0 else 1

    mut_report = run_mutation_suite(mutant_ids=args.mutants, workers=args.workers)
    combined = {"hygiene": hygiene, "mutation": mut_report}
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(combined, indent=2) + "\n", encoding="utf-8")

    print(
        f"Device mutation audit ({mut_report['total_mutants']} mutants: "
        f"S={mut_report['conjunct_drop_count']}, P={mut_report['paired_clause_count']}, "
        f"M={mut_report['oracle_scenario_count']}) in {mut_report['wall_sec']}s:\n"
        f"  Theorem survivals            : {mut_report['theorem_survivals']}\n"
        f"  Malformed (non-thm) mutants  : {mut_report['malformed_mutants']}\n"
        f"  Redundant conjuncts          : {mut_report['algebraically_redundant_mutants']}\n"
        f"  Paired *_iff broken (asym)   : {mut_report['paired_asymmetric_mutants']}\n"
        f"  Paired consequence survivals : {mut_report['paired_consequence_survivals']}\n"
        f"  Oracle build failures        : {mut_report['oracle_build_failures']}\n"
        f"  Oracle scenario survivals    : {mut_report['scenario_survivals']}\n"
        f"  Masked scenario mutants      : {mut_report['masked_scenario_mutants']}"
    )
    return 0 if hygiene["clean"] and mut_report["all_passed"] and mut_report["total_mutants"] > 0 else 1


if __name__ == "__main__":
    sys.exit(main())
