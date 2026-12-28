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

"""Out-of-tree Lean 4 specification-weakness, AST mutation, and kernel hygiene suite for `LeanVirtio/Transport/`.

Executes strictly in isolated `/tmp` sandboxes (never modifying tracked files)
across four complementary specification-assurance axes for Lean 4 `module`-system files:

  1. `conjunct_drop` (`S*`):
     Systematic single-conjunct and single-guard drops across
     `LeanVirtio/Transport/{Lifecycle,ConfigSpace,Bridge,BridgedRuntime,Pci,Mmio}.lean`.
     Every `S*` mutant must elaborate cleanly as a well-typed Lean specification edit
     (zero syntax/elaboration breakage on `def`/`structure`/`inductive`), be killed by
     `LeanVirtio/Transport/Proofs/`, and have zero algebraically redundant survivals.

  2. `paired_clause` (`P*`):
     Simultaneous symmetric relaxations of paired executable (`Bool`/`Except`/`Option`/step)
     and declarative (`Prop`/`inductive`) predicates so `*_iff` biconditional equivalence
     theorems remain provable. Every `P*` mutant must compile `LeanVirtio.Transport`,
     leave paired `*_iff` equivalence theorems unbroken, and be killed by at least one
     independent downstream semantic consequence / invariant theorem in `LeanVirtio/Transport/Proofs/`.

  3. `oracle_scenario` (`M*`):
     Executable specification relaxations evaluated against a freshly compiled `/tmp`
     `lean_virtio_oracle` across isolated 1-to-1 single-violation transport scenarios
     and JSON vectors, catching multi-violation scenario masking where two guards fire
     on the same negative input.

  4. Static + Kernel-Reflection (`trace_export`) Spec & Witness Hygiene Auditor (`audit_transport_hygiene`):
       (a) zero dead/unreferenced definitions or types (transitive reachability from proofs/oracle,
           catching dead helpers/inductives such as an unused `ActiveQueueRuntime`) and zero
           duplicate/shadowed core helpers;
       (b) zero undocumented `_` wildcard pattern binders or unused `_param` headers in
           spec state transitions and decoders;
       (c) paired pure positive acceptance witnesses (`pos_*`) + minimal single-violation
           negative witnesses (`neg_*`) covering every `step*`/`run*` transition (`0` `False ->`
           vacuity, `0` tautological `Prop` delegation), plus `>= 1` top-level `↔` theorem and
           `>= 1` downstream consequence theorem per declarative proof module;
       (d) all 12 OASIS §6 reserved feature bits modeled and tested in BOTH `true` and `false`
           polarities across `LeanVirtio/Transport/Proofs/**`;
       (e) zero `sorry`/`admit`/custom axioms/`native_decide`/`bv_decide`,
           Apache 2.0 headers, and Lean 4 `module`/import hygiene.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
import importlib.util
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

TRANSPORT_REL_DIR = Path("LeanVirtio/Spec/Transport")
LIFECYCLE_REL_DIR = Path("LeanVirtio/Spec/Lifecycle")
TRANSPORT_PROOFS_REL_DIR = Path("LeanVirtio/Proofs/Transport")

EXPECTED_SPEC_MODULES: Tuple[str, ...] = (
    "Spec.Features",
    "Spec.Lifecycle.Status",
    "Spec.Lifecycle.StateMachine",
    "Spec.Lifecycle.ConfigSpace",
    "Spec.Transport.QueueSlot",
    "Spec.Transport.Pci",
    "Spec.Transport.Mmio",
    "Spec.Transport.Runtime",
)

EXPECTED_PROOF_MODULES: Tuple[str, ...] = (
    "Proofs.Lifecycle",
    "Proofs.Transport.Pci",
    "Proofs.Transport.Mmio",
    "Proofs.Witnesses.Transport",
    "Proofs.Transport.Runtime",
)

# Proof modules corresponding to spec files with independent declarative `Prop`/`inductive` specs
# (must each contain >= 1 top-level `↔` equivalence theorem and >= 1 downstream consequence theorem).
DECLARATIVE_PROOF_MODULES: Tuple[str, ...] = (
    "Proofs.Lifecycle",
    "Proofs.Transport.Pci",
    "Proofs.Transport.Mmio",
    "Proofs.Transport.Runtime",
)

# Dedicated witness modules that must each contain both `pos_*` and `neg_*` witnesses.
WITNESS_PROOF_MODULES: Tuple[str, ...] = (
    "Proofs.Witnesses.Transport",
    "Proofs.Transport.Runtime",
)

OASIS_RESERVED_FEATURE_CONCEPTS: Tuple[Tuple[str, int, Tuple[str, ...]], ...] = (
    ("VIRTIO_F_INDIRECT_DESC", 28, ("indirectDesc", "INDIRECT_DESC", "indirect_desc")),
    ("VIRTIO_F_EVENT_IDX", 29, ("eventIdx", "EVENT_IDX", "event_idx")),
    ("VIRTIO_F_VERSION_1", 32, ("version1", "VERSION_1", "version_1")),
    ("VIRTIO_F_ACCESS_PLATFORM", 33, ("accessPlatform", "ACCESS_PLATFORM", "access_platform")),
    ("VIRTIO_F_RING_PACKED", 34, ("ringPacked", "RING_PACKED", "ring_packed")),
    ("VIRTIO_F_IN_ORDER", 35, ("inOrder", "IN_ORDER", "in_order")),
    ("VIRTIO_F_ORDER_PLATFORM", 36, ("orderPlatform", "ORDER_PLATFORM", "order_platform")),
    ("VIRTIO_F_SR_IOV", 37, ("srIov", "SR_IOV", "sr_iov")),
    ("VIRTIO_F_NOTIFICATION_DATA", 38, ("notificationData", "NOTIFICATION_DATA", "notification_data")),
    ("VIRTIO_F_NOTIF_CONFIG_DATA", 39, ("notifConfigData", "NOTIF_CONFIG_DATA", "notif_config_data")),
    ("VIRTIO_F_RING_RESET", 40, ("ringReset", "RING_RESET", "ring_reset")),
    ("VIRTIO_F_ADMIN_VQ", 41, ("adminVq", "ADMIN_VQ", "admin_vq")),
    ("VIRTIO_F_SUSPEND", 43, ("suspend", "SUSPEND")),
)

CORE_SHARED_SYMBOLS_NO_SHADOW: Set[str] = {
    "isPowerOfTwo",
    "MAX_QUEUE_SIZE",
    "U16_MOD",
    "U32_MOD",
    "U64_MOD",
    "packedKickPayloadReachable",
}


@dataclass(frozen=True)
class SpecEdit:
    rel_path: str
    old: str
    new: str
    count: int = 1  # 0 means replace all occurrences


@dataclass(frozen=True)
class TransportMutant:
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
# Mutant Catalog (Family 1: 66 S*, Family 2: 32 P*, Family 3: 26 M* = 124 total)
# Anchored against unified `LeanVirtio/Transport/*.lean` (`module` architecture).
# ---------------------------------------------------------------------------

CONJUNCT_DROP_MUTANTS: Tuple[TransportMutant, ...] = (
    # --- Lifecycle (S01..S18) ---
    TransportMutant(
        "S01_LIFE_STATUS_VALID_DROP_LT256",
        "conjunct_drop",
        "§2.1",
        "Lifecycle",
        "Drop `newStatus ≥ 256` bound in `validateStatusWrite` (allowing 32-bit high status bits)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "  else if newStatus ≥ 256 then\n    .rejected (.undefinedBits newStatus)",
                "  else if false then\n    .rejected (.undefinedBits newStatus)",
            ),
        ),
    ),
    TransportMutant(
        "S02_LIFE_STATUS_VALID_ALLOW_RESERVED_BITS",
        "conjunct_drop",
        "§2.1",
        "Lifecycle",
        "Drop `VIRTIO_STATUS_KNOWN_MASK` reserved-bit check in `statusValidBits`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "  (status &&& VIRTIO_STATUS_KNOWN_MASK) == status",
                "  true",
            ),
        ),
    ),
    TransportMutant(
        "S03_LIFE_VALIDATE_ALLOW_FORGE_NEEDS_RESET",
        "conjunct_drop",
        "§2.1.1",
        "Lifecycle",
        "Allow driver to forge `DEVICE_NEEDS_RESET` (bit 6) in `validateStatusWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if !statusHasBit curStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET &&\n"
                "        statusHasBit newB VIRTIO_STATUS_DEVICE_NEEDS_RESET then",
                "    else if false then",
            ),
        ),
    ),
    TransportMutant(
        "S04_LIFE_VALIDATE_ALLOW_BIT_CLEARING",
        "conjunct_drop",
        "§2.1.1",
        "Lifecycle",
        "Allow driver to clear already-set non-zero status bits in `validateStatusWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if (newB &&& curStatus) != curStatus then\n      .rejected (.clearedBit curStatus newB)",
                "    else if false then\n      .rejected (.clearedBit curStatus newB)",
            ),
        ),
    ),
    TransportMutant(
        "S05_LIFE_VALIDATE_ALLOW_CONTINUE_AFTER_FAILED",
        "conjunct_drop",
        "§2.1.1",
        "Lifecycle",
        "Allow status transitions after `FAILED (128)` without reset in `validateStatusWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if statusHasBit curStatus VIRTIO_STATUS_FAILED then\n      .rejected (.failedRequiresReset curStatus newB)",
                "    else if false then\n      .rejected (.failedRequiresReset curStatus newB)",
            ),
        ),
    ),
    TransportMutant(
        "S06_LIFE_VALIDATE_ALLOW_FORWARD_AFTER_NEEDS_RESET",
        "conjunct_drop",
        "§2.1.1",
        "Lifecycle",
        "Disable `needsResetRequiresReset` rejection in `validateStatusWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if statusHasBit curStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET then\n      .rejected (.needsResetRequiresReset curStatus newB)",
                "    else if false then\n      .rejected (.needsResetRequiresReset curStatus newB)",
            ),
        ),
    ),
    TransportMutant(
        "S07_LIFE_VALIDATE_BYPASS_FEATURES_ACCEPTABLE",
        "conjunct_drop",
        "§2.2.2",
        "Lifecycle",
        "Accept `FEATURES_OK` unconditionally without checking `featuresAcceptable` in `validateStatusWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "      if featuresAcceptable then\n        .advanced STATUS_INIT_FEATURES_OK",
                "      if true then\n        .advanced STATUS_INIT_FEATURES_OK",
            ),
        ),
    ),
    TransportMutant(
        "S08_LIFE_FEAT_ALLOWED_DROP_SRIOV_CAP_GATE",
        "conjunct_drop",
        "§6.2",
        "Lifecycle",
        "Allow `VIRTIO_F_SR_IOV` even when `sriovCap = false` in `allowedFeaturesMask`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "    (if sriovCap then featureBit VIRTIO_F_SR_IOV else 0) |||",
                "    featureBit VIRTIO_F_SR_IOV |||",
            ),
        ),
    ),
    TransportMutant(
        "S09_LIFE_FEAT_ALLOWED_ALLOW_PCI_ONLY_ON_MMIO",
        "conjunct_drop",
        "§6",
        "Lifecycle",
        "Allow PCI-only reserved features (`SR_IOV`, `NOTIF_CONFIG_DATA`, `ADMIN_VQ`) on MMIO in `allowedFeaturesMask`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  | .mmio => devLow ||| commonReserved ||| devHigh",
                "  | .mmio => devLow ||| commonReserved ||| pciOnly ||| devHigh",
            ),
        ),
    ),
    TransportMutant(
        "S10_LIFE_FEAT_OFFERED_DROP_VERSION1",
        "conjunct_drop",
        "§6.2",
        "Lifecycle",
        "Drop mandatory `VIRTIO_F_VERSION_1` check in `deviceOfferedFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  hasFeatureBit offered VIRTIO_F_VERSION_1 &&\n  featureMaskTransportValid kind offered sriovCap &&",
                "  featureMaskTransportValid kind offered sriovCap &&",
            ),
        ),
    ),
    TransportMutant(
        "S11_LIFE_FEAT_ACCEPTED_DROP_SUBSET",
        "conjunct_drop",
        "§2.2.1",
        "Lifecycle",
        "Drop `accepted ⊆ offered` check in `driverAcceptedFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  ((accepted &&& offered) == accepted) &&\n",
                "",
            ),
        ),
    ),
    TransportMutant(
        "S12_LIFE_FEAT_ACCEPTED_DROP_DEPS",
        "conjunct_drop",
        "§2.2.1",
        "Lifecycle",
        "Drop `featureDepsSatisfied` check in `driverAcceptedFeaturesValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  featureMaskTransportValid kind accepted sriovCap &&\n  featureDepsSatisfied accepted deps",
                "  featureMaskTransportValid kind accepted sriovCap",
            ),
        ),
    ),
    TransportMutant(
        "S13_LIFE_STEP_ALLOW_POST_LOCK_FEAT_WRITE",
        "conjunct_drop",
        "§3.1.1",
        "Lifecycle",
        "Allow driver feature writes after `featuresLocked` in `stepLifecycle`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "    if !canWriteDriverFeatures st.status || st.featuresLocked then\n      .rejected (.featureWriteNotAllowed st.status) st",
                "    if false then\n      .rejected (.featureWriteNotAllowed st.status) st",
            ),
        ),
    ),
    TransportMutant(
        "S14_LIFE_NEEDS_RESET_DROP_CFG_NOTIFY",
        "conjunct_drop",
        "§2.1.2",
        "Lifecycle",
        "Omit config-change notification when `DEVICE_NEEDS_RESET` is raised under `DRIVER_OK` in `stepLifecycle`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "    let notifyCfg := st.configChangePending || statusHasBit st.status VIRTIO_STATUS_DRIVER_OK",
                "    let notifyCfg := st.configChangePending",
            ),
        ),
    ),
    TransportMutant(
        "S15_LIFE_NOTIFY_IGNORE_NOTIF_CONFIG_DATA",
        "conjunct_drop",
        "§4.1.5.2.1",
        "Lifecycle",
        "Ignore `VIRTIO_F_NOTIF_CONFIG_DATA` in `expectedNotifyToken`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "  if notifConfigData then queueNotifConfigData else vqIndex",
                "  vqIndex",
            ),
        ),
    ),
    TransportMutant(
        "S16_LIFE_NOTIFY_PACKED_DROP_15BIT_MASK",
        "conjunct_drop",
        "§2.9",
        "Lifecycle",
        "Shift Packed `nextOff` slice to `31:17` in `decodeDriverNotify` (`BitVec 15` enforces width)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "      .ok (.packedWithData actualTok (raw.extractLsb 30 16) (raw.getLsbD 31))",
                "      .ok (.packedWithData actualTok (raw.extractLsb 31 17) (raw.getLsbD 31))",
            ),
        ),
    ),
    TransportMutant(
        "S17_LIFE_NOTIFY_MMIO_ALLOW_NOTIF_CONFIG_DATA",
        "conjunct_drop",
        "§6",
        "Lifecycle",
        "Allow PCI-only `VIRTIO_F_NOTIF_CONFIG_DATA` on MMIO in `decodeDriverNotify`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "  if kind == .mmio && notifConfigData then\n    .error .notifConfigDataUnsupportedOnMmio",
                "  if false then\n    .error .notifConfigDataUnsupportedOnMmio",
            ),
        ),
    ),
    TransportMutant(
        "S18_LIFE_NOTIFY32_DROP_15BIT_MASK",
        "conjunct_drop",
        "§2.9",
        "Lifecycle",
        "Shift `nextOff` slice to `31:17` in `decodeDriverNotify32` (`BitVec 15` enforces width)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "    nextOff  := raw.extractLsb 30 16",
                "    nextOff  := raw.extractLsb 31 17",
            ),
        ),
    ),
    # --- ConfigSpace (S19..S22) ---
    TransportMutant(
        "S19_CFG_ACCESS_ALLOW_UNALIGNED",
        "conjunct_drop",
        "§4.1.3.1",
        "ConfigSpace",
        "Drop natural alignment check `(offset % width == 0)` in `ConfigSpaceState.accessValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "  (offset % width == 0) &&\n",
                "",
            ),
        ),
    ),
    TransportMutant(
        "S20_CFG_DEVICE_UPDATE_SKIP_GEN_BUMP",
        "conjunct_drop",
        "§2.5.1",
        "ConfigSpace",
        "Do not mark a device update dirty",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "newBytes, dirty := true }",
                "newBytes, dirty := false }",
            ),
        ),
    ),
    TransportMutant(
        "S21_CFG_SNAPSHOT_LOOP_ACCEPT_MISMATCH",
        "conjunct_drop",
        "§2.5.1",
        "ConfigSpace",
        "Accept torn multi-read config snapshot without retrying when `genBefore != genAfter`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "      if configSnapshotConsistentCheck genBefore genAfter then",
                "      if true then",
            ),
        ),
    ),
    TransportMutant(
        "S22_CFG_EXPOSED_GEN_NO_PCI_WRAP",
        "conjunct_drop",
        "§4.1.4.3",
        "ConfigSpace",
        "Expose 32-bit generation instead of 8-bit mod 256 for PCI in `TransportKind.generationWidth`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "  | .pci => 8",
                "  | .pci => 32",
            ),
        ),
    ),
    # --- Bridge (S23..S29) ---
    TransportMutant(
        "S23_BRIDGE_ASSEMBLE_ADDR64_TRUNCATE_HI",
        "conjunct_drop",
        "§4.1.3.1",
        "Bridge",
        "Drop high 32-bit word in `assembleAddr64` (32-bit GPA truncation)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "  hi ++ lo",
                "  0#32 ++ lo",
            ),
        ),
    ),
    TransportMutant(
        "S24_BRIDGE_SIZE_VALID_DROP_SPLIT_POW2",
        "conjunct_drop",
        "§2.7",
        "Bridge",
        "Allow non-power-of-two Split queue sizes in `QueueSlotConfig.sizeValueValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "  (hasFeatureBit features VIRTIO_F_RING_PACKED || isPowerOfTwo sz)",
                "  true",
            ),
        ),
    ),
    TransportMutant(
        "S25_BRIDGE_SIZE_VALID_DROP_MAX_BOUND",
        "conjunct_drop",
        "§4.1.4.3.2",
        "Bridge",
        "Allow `sz > q.maxSize` in `QueueSlotConfig.sizeValueValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "  decide (sz ≤ q.maxSize) &&\n",
                "",
            ),
        ),
    ),
    TransportMutant(
        "S26_BRIDGE_CAN_ENABLE_DROP_LAYOUT_WF",
        "conjunct_drop",
        "§4.1.5.1.3",
        "Bridge",
        "Bypass Phase 1a `VqConfig.layoutWF` check in `QueueSlotConfig.canEnable`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "  q.sizeValueValid features q.size &&\n  (q.toVqConfig features).layoutWF ram",
                "  q.sizeValueValid features q.size",
            ),
        ),
    ),
    TransportMutant(
        "S27_BRIDGE_CAN_MUTATE_DROP_DRIVER_OK_RING_RESET",
        "conjunct_drop",
        "§2.6.1.2",
        "Bridge",
        "Drop `(!DRIVER_OK || RING_RESET)` guard in `QueueSlotConfig.canMutateConfig`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET &&\n  (!statusHasBit status VIRTIO_STATUS_DRIVER_OK || hasFeatureBit features VIRTIO_F_RING_RESET)",
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET",
            ),
        ),
    ),
    TransportMutant(
        "S28_BRIDGE_INIT_ACTIVE_IGNORE_PACKED",
        "conjunct_drop",
        "§2.8",
        "Bridge",
        "Always instantiate `SplitDevState` even when `ringPacked = true` in `initActiveQueueRuntime`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "  if hasFeatureBit features VIRTIO_F_RING_PACKED then\n    .packed (initPackedDevState vqCfg)\n  else\n    .split (initSplitDevState vqCfg)",
                "  .split (initSplitDevState vqCfg)",
            ),
        ),
    ),
    TransportMutant(
        "S29_BRIDGE_RESET_SLOT_KEEP_MSIX",
        "conjunct_drop",
        "§2.4",
        "Bridge",
        "Fail to clear `msixVector` to `VIRTIO_MSI_NO_VECTOR` in `QueueSlotConfig.resetSlot`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "    resetting  := false\n    msixVector := VIRTIO_MSI_NO_VECTOR }",
                "    resetting  := false }",
            ),
        ),
    ),
    # --- Pci (S30..S41) ---
    TransportMutant(
        "S30_PCI_NOTIFY_CAP_DROP_MULT_ALIGNMENT",
        "conjunct_drop",
        "§4.1.4.4.1",
        "Pci",
        "Drop `notifyOffMultiplier % width == 0` in `pciNotifyCapWF`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    (isPowerOfTwo notifyOffMultiplier && notifyOffMultiplier % width == 0)",
                "    isPowerOfTwo notifyOffMultiplier",
            ),
        ),
    ),
    TransportMutant(
        "S31_PCI_ADMIN_VQ_DROP_DISJOINT_FLOOR",
        "conjunct_drop",
        "§4.1.4.3.1",
        "Pci",
        "Drop `numQueues ≤ adminIdx` non-overlap check in `pciAdminVqConfigValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  (decide (numQueues ≤ adminIdx) && decide (adminIdx + adminNum ≤ U16_MOD))",
                "  decide (adminIdx + adminNum ≤ U16_MOD)",
            ),
        ),
    ),
    TransportMutant(
        "S32_PCI_RESOLVE_NOTIFY_IGNORE_BAR_OFFSET",
        "conjunct_drop",
        "§4.1.4.4",
        "Pci",
        "Ignore `barOffset == expectedAddr` in `resolvePciNotifyTargetQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "      if q.maxSize > 0 && barOffset == expectedAddr then",
                "      if q.maxSize > 0 then",
            ),
        ),
    ),
    TransportMutant(
        "S33_PCI_READ_ADMIN_VQ_UNNEGOTIATED",
        "conjunct_drop",
        "§4.1.4.3",
        "Pci",
        "Allow reading `pciCommonOffset .adminQueueIndex` (`0x3C`) without `VIRTIO_F_ADMIN_VQ` in `stepPciReadCommon`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  | pciCommonOffset .adminQueueIndex, pciWordWidth =>\n    if hasFeatureBit st.driverFeatures VIRTIO_F_ADMIN_VQ && st.featuresLocked then",
                "  | pciCommonOffset .adminQueueIndex, pciWordWidth =>\n    if true then",
            ),
        ),
    ),
    TransportMutant(
        "S34_PCI_WRITE_ADMIN_VQ_RO_BYPASS",
        "conjunct_drop",
        "§4.1.4.3.2",
        "Pci",
        "Remove `0x3C`/`0x3E` from read-only register rejection in `stepPciWriteCommon`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  | pciCommonOffset .deviceFeature, pciDwordWidth | pciCommonOffset .numQueues, pciWordWidth\n"
                "  | pciCommonOffset .configGeneration, pciByteWidth | pciCommonOffset .queueNotifyOff, pciWordWidth\n"
                "  | pciCommonOffset .queueNotifConfigData, pciWordWidth | pciCommonOffset .adminQueueIndex, pciWordWidth\n"
                "  | pciCommonOffset .adminQueueNum, pciWordWidth =>",
                "  | pciCommonOffset .deviceFeature, pciDwordWidth | pciCommonOffset .numQueues, pciWordWidth\n"
                "  | pciCommonOffset .configGeneration, pciByteWidth | pciCommonOffset .queueNotifyOff, pciWordWidth\n"
                "  | pciCommonOffset .queueNotifConfigData, pciWordWidth =>",
            ),
        ),
    ),
    TransportMutant(
        "S35_PCI_POST_ENABLE_ALLOW_QSIZE_MUTATE",
        "conjunct_drop",
        "§4.1.4.3.2",
        "Pci",
        "Allow mutating `queue_size` while `q.enabled = true` in `stepPciWriteCommon`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "      if q.enabled then\n        .rejected (.queueAlreadyEnabled sel) st\n      else if !q.canMutateConfig st.status st.driverFeatures then\n        .rejected (.queueConfigNotAllowed sel st.status) st\n      else if !q.sizeValueValid st.driverFeatures val then",
                "      if false then\n        .rejected (.queueAlreadyEnabled sel) st\n      else if !q.canMutateConfig st.status st.driverFeatures then\n        .rejected (.queueConfigNotAllowed sel st.status) st\n      else if !q.sizeValueValid st.driverFeatures val then",
            ),
        ),
    ),
    TransportMutant(
        "S36_PCI_POST_ENABLE_ALLOW_ADDR_MUTATE",
        "conjunct_drop",
        "§4.1.4.3.2",
        "Pci",
        "Allow mutating queue ring GPA halves while `q.enabled = true` in `writePciQueueAddrHalf`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    if q.enabled then\n      .rejected (.queueAlreadyEnabled sel) st",
                "    if false then\n      .rejected (.queueAlreadyEnabled sel) st",
            ),
        ),
    ),
    TransportMutant(
        "S37_PCI_QENABLE_ALLOW_ZERO",
        "conjunct_drop",
        "§4.1.4.3.2",
        "Pci",
        "Drop `val == 0` prohibition on `queue_enable` in `stepPciWriteCommon`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    if val == 0 then\n      -- §4.1.4.3.2: The driver MUST NOT write a 0 to queue_enable.\n      .rejected (.queueEnableZeroForbidden sel) st",
                "    if false then\n      -- §4.1.4.3.2: The driver MUST NOT write a 0 to queue_enable.\n      .rejected (.queueEnableZeroForbidden sel) st",
            ),
        ),
    ),
    TransportMutant(
        "S38_PCI_QRESET_DROP_RING_RESET_FEAT",
        "conjunct_drop",
        "§4.1.4.3.1",
        "Pci",
        "Allow `queue_reset` without `VIRTIO_F_RING_RESET` in `stepPciWriteCommon`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    if !hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET || !st.featuresLocked then\n      .rejected .ringResetNotNegotiated st",
                "    if false then\n      .rejected .ringResetNotNegotiated st",
            ),
        ),
    ),
    TransportMutant(
        "S39_PCI_ISR_READ_NO_CLEAR",
        "conjunct_drop",
        "§4.1.4.5.1",
        "Pci",
        "Fail to clear `isrStatus` to `0` on PCI `.readIsr` in `stepPci`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    .readOk st.isrStatus.toNat { st with isrStatus := 0#8 }",
                "    .readOk st.isrStatus.toNat st",
            ),
        ),
    ),
    TransportMutant(
        "S40_PCI_NOTIFY_ALLOW_BEFORE_DRIVER_OK",
        "conjunct_drop",
        "§3.1.1",
        "Pci",
        "Allow driver queue notification before `DRIVER_OK` in `stepPci`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  | .driver (.notifyQueue width rawVal) =>\n    if !isDeviceLive st.status then\n      .rejected (.notifyBeforeDriverOk st.status) st",
                "  | .driver (.notifyQueue width rawVal) =>\n    if false then\n      .rejected (.notifyBeforeDriverOk st.status) st",
            ),
        ),
    ),
    TransportMutant(
        "S41_PCI_MSIX_DELIVER_NO_VECTOR",
        "conjunct_drop",
        "§4.1.5.3.1",
        "Pci",
        "Deliver MSI-X interrupt even when `q.msixVector == VIRTIO_MSI_NO_VECTOR` in `deliverPciQueueIrq`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "      if q.msixVector != VIRTIO_MSI_NO_VECTOR then\n        { st with msixDelivered := st.msixDelivered ++ [q.msixVector] }",
                "      if true then\n        { st with msixDelivered := st.msixDelivered ++ [q.msixVector] }",
            ),
        ),
    ),
    # --- Mmio (S42..S53) ---
    TransportMutant(
        "S42_MMIO_PROBE_DROP_MAGIC_CHECK",
        "conjunct_drop",
        "§4.2.3.1",
        "Mmio",
        "Accept arbitrary `MagicValue` in `mmioProbeDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  if magic != MMIO_MAGIC_VALUE_CONST then\n    .invalidMagic\n  else if version != MMIO_VERSION_MODERN then",
                "  if version != MMIO_VERSION_MODERN then",
            ),
        ),
    ),
    TransportMutant(
        "S43_MMIO_PROBE_DROP_VERSION_CHECK",
        "conjunct_drop",
        "§4.2.2.2",
        "Mmio",
        "Accept non-modern `Version != 2` in `mmioProbeDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  else if version != MMIO_VERSION_MODERN then\n    .unsupportedVersion\n",
                "",
            ),
        ),
    ),
    TransportMutant(
        "S44_MMIO_PROBE_ALLOW_PLACEHOLDER_DEV0",
        "conjunct_drop",
        "§4.2.3.1",
        "Mmio",
        "Treat `DeviceID == 0` placeholder as `.validDevice 0` in `mmioProbeDevice`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  else if deviceId == MMIO_DEVICE_ID_PLACEHOLDER then\n    .placeholderAbortNoError\n",
                "",
            ),
        ),
    ),
    TransportMutant(
        "S45_MMIO_READ_PLACEHOLDER_ALLOW_VENDOR_ID",
        "conjunct_drop",
        "§4.2.3.1",
        "Mmio",
        "Bypass `DeviceID == 0` placeholder read guard in `stepMmioRead`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  if cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then\n    if offset == mmioOffset .magicValue",
                "  if false then\n    if offset == mmioOffset .magicValue",
            ),
        ),
    ),
    TransportMutant(
        "S46_MMIO_WRITE_PLACEHOLDER_ALLOW_WRITE",
        "conjunct_drop",
        "§4.2.3.1",
        "Mmio",
        "Bypass `DeviceID == 0` placeholder write rejection in `stepMmioWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  if cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then\n    .rejected .placeholderDevice st",
                "  if false then\n    .rejected .placeholderDevice st",
            ),
        ),
    ),
    TransportMutant(
        "S47_MMIO_SHM_UNIMPL_ZERO_INSTEAD_OF_SENTINEL",
        "conjunct_drop",
        "§4.2.2",
        "Mmio",
        "Return `0` instead of `0xFFFFFFFF` sentinel for unimplemented `SHMLenLow` (`0x0B0`) in `stepMmioRead`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "    | mmioOffset .shmLenLow =>\n      .readOk (match selShm? with | some (_, len) => (len.extractLsb' 0 32).toNat | none => MMIO_SHM_UNIMPLEMENTED_WORD.toNat) st",
                "    | mmioOffset .shmLenLow =>\n      .readOk (match selShm? with | some (_, len) => (len.extractLsb' 0 32).toNat | none => 0) st",
            ),
        ),
    ),
    TransportMutant(
        "S48_MMIO_QSEL_TRUNCATE_16BIT",
        "conjunct_drop",
        "§4.2.2",
        "Mmio",
        "Silently truncate 32-bit `QueueSel` to 16 bits in `stepMmioWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "    | mmioOffset .queueSel =>\n      if statusHasBit st.status VIRTIO_STATUS_SUSPEND then\n        .rejected (.configAccessNotAllowed st.status) st\n      else\n        .ok { st with queueSelect := word }",
                "    | mmioOffset .queueSel =>\n      if statusHasBit st.status VIRTIO_STATUS_SUSPEND then\n        .rejected (.configAccessNotAllowed st.status) st\n      else\n        .ok { st with queueSelect := BitVec.ofNat 32 (word.toNat % U16_MOD) }",
            ),
        ),
    ),
    TransportMutant(
        "S49_MMIO_POST_READY_ALLOW_ADDR_MUTATE",
        "conjunct_drop",
        "§4.2.2.2",
        "Mmio",
        "Allow overwriting queue ring addresses while `QueueReady = 1` in `writeMmioQueueAddrHalf`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "    if q.enabled then\n      .rejected (.queueAlreadyReady sel) st",
                "    if false then\n      .rejected (.queueAlreadyReady sel) st",
            ),
        ),
    ),
    TransportMutant(
        "S50_MMIO_STATUS_TRUNCATE_8BIT",
        "conjunct_drop",
        "§4.2.2",
        "Mmio",
        "Silently truncate 32-bit `Status` write (`0x100 -> 0`) to 8 bits in `stepMmioWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "      match validateStatusWrite st.status word.toNat acceptable suspNeg with",
                "      match validateStatusWrite st.status (word.toNat % 256) acceptable suspNeg with",
            ),
        ),
    ),
    TransportMutant(
        "S51_MMIO_INT_ACK_CLEARS_ALL_BITS",
        "conjunct_drop",
        "§4.2.2.1",
        "Mmio",
        "Clear all `interruptStatus` bits instead of selective W1C on `InterruptACK` in `stepMmioWrite`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "        .ok { st with interruptStatus := st.interruptStatus &&& (MMIO_INT_KNOWN_MASK ^^^ word) }",
                "        .ok { st with interruptStatus := 0 }",
            ),
        ),
    ),
    TransportMutant(
        "S52_MMIO_SELECTOR_CHECK_DROP_DEV_FEAT_ORDER",
        "conjunct_drop",
        "§4.2.2.2",
        "Mmio",
        "Allow reading `DeviceFeatures` without writing `DeviceFeaturesSel` in `mmioDriverSelectorWrittenOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  if !isWrite && offset == mmioOffset .deviceFeatures then\n    st.deviceFeaturesSelWritten",
                "  if !isWrite && offset == mmioOffset .deviceFeatures then\n    true",
            ),
        ),
    ),
    TransportMutant(
        "S53_MMIO_ACCESS_CHECK_ALLOW_NON_32BIT",
        "conjunct_drop",
        "§4.2.2.2",
        "Mmio",
        "Drop `(width == 4)` check in `mmioDriverAccessCheck`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  (width == 4) &&\n  (offset % 4 == 0) &&",
                "  (offset % 4 == 0) &&",
            ),
        ),
    ),
    # --- BridgedRuntime (S54..S62) ---
    TransportMutant(
        "S54_BRIDGED_GATE_ALLOW_RAW_RESET",
        "conjunct_drop",
        "§2.6.1",
        "BridgedRuntime",
        "Drop `!op.isRawReset` in `canStepBridgedQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  !q.resetting &&\n  !op.isRawReset",
                "  !q.resetting",
            ),
        ),
    ),
    TransportMutant(
        "S55_BRIDGED_GATE_DROP_LIVE_CHECK",
        "conjunct_drop",
        "§3.1.1",
        "BridgedRuntime",
        "Drop `isDeviceLive status` / suspending-drain guard in `canStepBridgedQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  (isDeviceLive status ||\n    (isDeviceSuspendingDrain status suspendTransition && op.isSuspendDrainOp)) &&\n  decide (0 < q.maxSize) &&",
                "  decide (0 < q.maxSize) &&",
            ),
        ),
    ),
    TransportMutant(
        "S56_BRIDGED_PCI_RESET_KEEP_ACTIVE_QUEUES",
        "conjunct_drop",
        "§2.4.1",
        "BridgedRuntime",
        "Fail to wipe `activeQueues` on PCI `device_status = 0` in `stepPciBridged`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "      if offset == pciCommonOffset .deviceStatus && width == 1 && val == 0 then\n        ({ transport := t', activeQueues := [] }, .ok t', none)",
                "      if offset == pciCommonOffset .deviceStatus && width == 1 && val == 0 then\n        ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)",
            ),
        ),
    ),
    TransportMutant(
        "S57_BRIDGED_PCI_QRESET_WIPE_SIBLINGS",
        "conjunct_drop",
        "§2.6.1.2",
        "BridgedRuntime",
        "Wipe all sibling `activeQueues` instead of only `qIdx` on PCI `completeQueueReset`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "    | .device (.completeQueueReset qIdx) =>\n      ({ transport := t', activeQueues := eraseActiveQueue bs.activeQueues qIdx }, .ok t', none)\n    | .driver (.notifyQueue _width rawVal) =>",
                "    | .device (.completeQueueReset _qIdx) =>\n      ({ transport := t', activeQueues := [] }, .ok t', none)\n    | .driver (.notifyQueue _width rawVal) =>",
            ),
        ),
    ),
    TransportMutant(
        "S58_BRIDGED_PCI_DROP_FAULT_PROPAGATION",
        "conjunct_drop",
        "§2.1.2",
        "BridgedRuntime",
        "Fail to propagate Phase 1a `needsReset` to PCI `DEVICE_NEEDS_RESET` in `stepPciBridgedQueueOp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "        let doFault := st'.needsReset && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET\n"
                "        let t2 := if doFault then (stepPci cfg t1 (.device .signalNeedsReset)).state else t1",
                "        let doFault := false\n"
                "        let t2 := if doFault then (stepPci cfg t1 (.device .signalNeedsReset)).state else t1",
                count=0,
            ),
        ),
    ),
    TransportMutant(
        "S59_BRIDGED_MMIO_RESET_KEEP_ACTIVE_QUEUES",
        "conjunct_drop",
        "§2.4.1",
        "BridgedRuntime",
        "Fail to wipe `activeQueues` on MMIO `Status = 0` in `stepMmioBridged`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "      if offset == mmioOffset .status && width == 4 && word == 0 then\n        ({ transport := t', activeQueues := [] }, .ok t', none)",
                "      if offset == mmioOffset .status && width == 4 && word == 0 then\n        ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)",
            ),
        ),
    ),
    TransportMutant(
        "S60_BRIDGED_MMIO_STOP_WIPES_CURSOR",
        "conjunct_drop",
        "§4.2.2.2",
        "BridgedRuntime",
        "Erase active queue runtime cursors on MMIO `QueueReady = 0` pause in `stepMmioBridged`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "      else if offset == mmioOffset .queueReady && width == 4 && word == 0 then\n"
                "        -- §4.2.2.2: QueueReady = 0 pauses execution without wiping active cursors\n"
                "        ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)",
                "      else if offset == mmioOffset .queueReady && width == 4 && word == 0 then\n"
                "        -- §4.2.2.2: QueueReady = 0 pauses execution without wiping active cursors\n"
                "        ({ transport := t', activeQueues := eraseActiveQueue bs.activeQueues bs.transport.queueSelect }, .ok t', none)",
            ),
        ),
    ),
    TransportMutant(
        "S61_BRIDGED_MMIO_QRESET_WIPE_SIBLINGS",
        "conjunct_drop",
        "§2.6.1.2",
        "BridgedRuntime",
        "Wipe all sibling `activeQueues` instead of only `qIdx` on MMIO `completeQueueReset`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "    | .device (.completeQueueReset qIdx) =>\n"
                "      ({ transport := t', activeQueues := eraseActiveQueue bs.activeQueues qIdx }, .ok t', none)\n"
                "    | .driver (.readReg _ _)",
                "    | .device (.completeQueueReset _qIdx) =>\n"
                "      ({ transport := t', activeQueues := [] }, .ok t', none)\n"
                "    | .driver (.readReg _ _)",
            ),
        ),
    ),
    TransportMutant(
        "S62_BRIDGED_MMIO_DROP_FAULT_PROPAGATION",
        "conjunct_drop",
        "§2.1.2",
        "BridgedRuntime",
        "Fail to propagate Phase 1a `needsReset` to MMIO `DEVICE_NEEDS_RESET` in `stepMmioBridgedQueueOp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "        let doFault := st'.needsReset && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET\n"
                "        let t2 := if doFault then (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1",
                "        let doFault := false\n"
                "        let t2 := if doFault then (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1",
                count=0,
            ),
        ),
    ),
    # --- OASIS VIRTIO 1.4 CS01 §3.4 Device Suspend/Resume (S63..S66) ---
    TransportMutant(
        "S63_LIFE_SUSPEND_DROP_FEATURE_GATE",
        "conjunct_drop",
        "§3.4.1",
        "Lifecycle",
        "Allow `STATUS_INIT_DRIVER_OK -> STATUS_SUSPENDING` even when `VIRTIO_F_SUSPEND` is not negotiated",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if curStatus == STATUS_INIT_DRIVER_OK && newB == STATUS_SUSPENDING then\n"
                "      if suspendNegotiated then",
                "    else if curStatus == STATUS_INIT_DRIVER_OK && newB == STATUS_SUSPENDING then\n"
                "      if true then",
            ),
        ),
    ),
    TransportMutant(
        "S64_LIFE_LIVE_DROP_NOT_SUSPENDED",
        "conjunct_drop",
        "§3.4.2",
        "Lifecycle",
        "Drop `!statusHasBit status VIRTIO_STATUS_SUSPEND` in `isDeviceLive`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&\n"
                "  !statusHasBit status VIRTIO_STATUS_SUSPEND &&\n"
                "  !statusHasBit status VIRTIO_STATUS_FAILED &&\n"
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET",
                "  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&\n"
                "  !statusHasBit status VIRTIO_STATUS_FAILED &&\n"
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET",
            ),
        ),
    ),
    TransportMutant(
        "S65_PCI_SUSPEND_DROP_DEFERRED_CFG_IRQ",
        "conjunct_drop",
        "§3.4.2",
        "Pci",
        "Drop `deferredConfigChange := true` latch on PCI `.device (.updateConfig …)` while suspended",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "        .ok { st with pendingConfigSpace := some cs', deferredConfigChange := true }",
                "        .ok { st with pendingConfigSpace := some cs' }",
            ),
        ),
    ),
    TransportMutant(
        "S66_MMIO_SUSPEND_DROP_DEFERRED_CFG_IRQ",
        "conjunct_drop",
        "§3.4.2",
        "Mmio",
        "Drop `deferredConfigChange := true` latch on MMIO `.device (.updateConfig …)` while suspended",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "        .ok { st with pendingConfigSpace := some cs', deferredConfigChange := true }",
                "        .ok { st with pendingConfigSpace := some cs' }",
            ),
        ),
    ),
    TransportMutant(
        "S67_BRIDGED_PCI_SUSPEND_SKIP_DRAIN_CHECK",
        "conjunct_drop",
        "§3.4.2",
        "BridgedRuntime",
        "Skip `bridgedSuspendDrainReadyFor` enforcement on PCI `.device (.completeSuspend true)`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "    | .device (.completeSuspend succeeded) =>                                            -- §3.4.2: require drain before presenting STATUS_SUSPENDED\n"
                "      if succeeded && !bridgedSuspendDrainReadyFor (lookupPciQueue? cfg bs.transport) bs.activeQueues then",
                "    | .device (.completeSuspend succeeded) =>                                            -- §3.4.2: require drain before presenting STATUS_SUSPENDED\n"
                "      if false && succeeded && !bridgedSuspendDrainReadyFor (lookupPciQueue? cfg bs.transport) bs.activeQueues then",
            ),
        ),
    ),
    TransportMutant(
        "S68_LIFE_SUSPENDING_DROP_DEFERRED_CFG",
        "conjunct_drop",
        "§3.4.2",
        "Lifecycle",
        "Drop `trans == .suspending` from `isDeviceConfigChangeDeferred` so config changes during suspend drain are lost",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "      (trans == .suspending || trans == .resuming)))",
                "      (trans == .resuming)))",
            ),
        ),
    ),
    TransportMutant(
        "S69_PCI_SUSPEND_ALLOW_QRESET",
        "conjunct_drop",
        "§3.4.1",
        "Pci",
        "Drop `!canResetQueueStatus st.status` guard on PCI `queue_reset = 1` (`0x3A`)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    else if !canResetQueueStatus st.status then\n      .rejected (.queueConfigNotAllowed sel st.status) st",
                "    else if false then\n      .rejected (.queueConfigNotAllowed sel st.status) st",
            ),
        ),
    ),
    TransportMutant(
        "S70_BRIDGED_MMIO_SUSPEND_SKIP_DRAIN_CHECK",
        "conjunct_drop",
        "§3.4.2",
        "BridgedRuntime",
        "Skip `bridgedSuspendDrainReadyFor` enforcement on MMIO `.device (.completeSuspend true)`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "    | .device (.completeSuspend succeeded) =>                                                     -- §3.4.2: require drain before presenting STATUS_SUSPENDED\n"
                "      if succeeded && !bridgedSuspendDrainReadyFor (fun idx => bs.transport.queues[idx]?) bs.activeQueues then",
                "    | .device (.completeSuspend succeeded) =>                                                     -- §3.4.2: require drain before presenting STATUS_SUSPENDED\n"
                "      if false && succeeded && !bridgedSuspendDrainReadyFor (fun idx => bs.transport.queues[idx]?) bs.activeQueues then",
            ),
        ),
    ),
)

PAIRED_CLAUSE_MUTANTS: Tuple[TransportMutant, ...] = (
    # --- Lifecycle & ConfigSpace Paired Bool + Prop (P01..P08) ---
    TransportMutant(
        "P01_PAIR_LIFE_DEV_OFFERED_DROP_VERSION1",
        "paired_clause",
        "§6.2",
        "Lifecycle",
        "Symmetrically relax `VIRTIO_F_VERSION_1` in BOTH `deviceOfferedFeaturesValid` and `DeviceOfferedFeaturesProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  hasFeatureBit offered VIRTIO_F_VERSION_1 &&\n  featureMaskTransportValid kind offered sriovCap &&",
                "  ((offered &&& offered) == offered) &&\n  featureMaskTransportValid kind offered sriovCap &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  offers_version_1  : hasFeatureBit offered VIRTIO_F_VERSION_1 = true",
                "  offers_version_1  : (offered &&& offered) = offered",
            ),
        ),
    ),
    TransportMutant(
        "P02_PAIR_LIFE_DRV_ACCEPTED_DROP_SUBSET",
        "paired_clause",
        "§2.2.1",
        "Lifecycle",
        "Symmetrically relax `accepted ⊆ offered` in BOTH `driverAcceptedFeaturesValid` and `DriverAcceptedFeaturesProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  ((accepted &&& offered) == accepted) &&",
                "  ((accepted &&& accepted) == accepted) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  subset_of_offered : (accepted &&& offered) = accepted",
                "  subset_of_offered : (accepted &&& accepted) = accepted",
            ),
        ),
    ),
    TransportMutant(
        "P03_PAIR_LIFE_DRV_ACCEPTED_DROP_VERSION1",
        "paired_clause",
        "§6.1",
        "Lifecycle",
        "Symmetrically relax `VIRTIO_F_VERSION_1` in BOTH `driverAcceptedFeaturesValid` and `DriverAcceptedFeaturesProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  hasFeatureBit accepted VIRTIO_F_VERSION_1 &&\n  ((accepted &&& offered) == accepted) &&",
                "  ((accepted &&& accepted) == accepted) &&\n  ((accepted &&& offered) == accepted) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  accepts_version_1 : hasFeatureBit accepted VIRTIO_F_VERSION_1 = true",
                "  accepts_version_1 : (accepted &&& accepted) = accepted",
            ),
        ),
    ),
    TransportMutant(
        "P04_PAIR_LIFE_FEAT_DEPS_RELAX_TO_V1",
        "paired_clause",
        "§2.2.1",
        "Lifecycle",
        "Symmetrically relax `dep` to `VIRTIO_F_VERSION_1` in BOTH `featureDepsSatisfied` and `FeatureDepsSatisfiedProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  deps.all fun (req, dep) => !hasFeatureBit mask req || hasFeatureBit mask dep",
                "  deps.all fun (req, _dep) => !hasFeatureBit mask req || hasFeatureBit mask VIRTIO_F_VERSION_1",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  ∀ dep ∈ deps, hasFeatureBit mask dep.1 = true → hasFeatureBit mask dep.2 = true",
                "  ∀ dep ∈ deps, hasFeatureBit mask dep.1 = true → hasFeatureBit mask VIRTIO_F_VERSION_1 = true",
            ),
        ),
    ),
    TransportMutant(
        "P05_PAIR_LIFE_NOTIFY_PACKED_DROP_15BIT_MASK",
        "paired_clause",
        "§2.9",
        "Lifecycle",
        "Symmetrically shift Packed `nextOff` slice to `31:17` in BOTH `decodeDriverNotify` and `DriverNotifyEncodedOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "      .ok (.packedWithData actualTok (raw.extractLsb 30 16) (raw.getLsbD 31))",
                "      .ok (.packedWithData actualTok (raw.extractLsb 31 17) (raw.getLsbD 31))",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "       .packedWithData tok (raw.extractLsb 30 16) (raw.getLsbD 31))",
                "       .packedWithData tok (raw.extractLsb 31 17) (raw.getLsbD 31))",
            ),
        ),
    ),
    TransportMutant(
        "P06_PAIR_LIFE_STEP_NEEDS_RESET_DROP_CFG_NOTIFY",
        "paired_clause",
        "§2.1.2",
        "Lifecycle",
        "Symmetrically drop `DRIVER_OK` config-change IRQ latch on `deviceSignalNeedsReset` in BOTH `stepLifecycle` and `LifecycleStepRel`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "    let notifyCfg := st.configChangePending || statusHasBit st.status VIRTIO_STATUS_DRIVER_OK",
                "    let notifyCfg := st.configChangePending",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "          configChangePending := st.configChangePending || statusHasBit st.status VIRTIO_STATUS_DRIVER_OK\n"
                "          suspendTransition := .none\n"
                "          deferredConfigChange := false })",
                "          configChangePending := st.configChangePending\n"
                "          suspendTransition := .none\n"
                "          deferredConfigChange := false })",
            ),
        ),
    ),
    TransportMutant(
        "P07_PAIR_CFG_ACCESS_DROP_ALIGNMENT",
        "paired_clause",
        "§4.1.3.1",
        "ConfigSpace",
        "Symmetrically relax natural alignment to `offset % 1 == 0` in BOTH `accessValid` and `AccessValidProp`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "  (offset % width == 0) &&",
                "  (offset % 1 == 0) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "  aligned   : offset % width = 0",
                "  aligned   : offset % 1 = 0",
            ),
        ),
    ),
    TransportMutant(
        "P08_PAIR_CFG_SNAPSHOT_MOD2_RELAX",
        "paired_clause",
        "§2.5.1",
        "ConfigSpace",
        "Symmetrically relax `genBefore = genAfter` to `genBefore % 2 = genAfter % 2` in BOTH `configSnapshotConsistentCheck` and `ConfigSnapshotConsistent`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "def configSnapshotConsistentCheck (genBefore genAfter : Nat) : Bool :=\n  genBefore == genAfter",
                "def configSnapshotConsistentCheck (genBefore genAfter : Nat) : Bool :=\n  genBefore % 2 == genAfter % 2",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "def ConfigSnapshotConsistent (genBefore genAfter : Nat) : Prop :=\n  genBefore = genAfter",
                "def ConfigSnapshotConsistent (genBefore genAfter : Nat) : Prop :=\n  genBefore % 2 = genAfter % 2",
            ),
        ),
    ),
    # --- Pci & Bridge Paired Bool + Prop (P09..P14, P19, P25, P28) ---
    TransportMutant(
        "P09_PAIR_PCI_NOTIFY_CAP_DROP_MULT_WIDTH",
        "paired_clause",
        "§4.1.4.4.1",
        "Pci",
        "Symmetrically relax `notifyOffMultiplier % width = 0` to `% 1 = 0` in BOTH `pciNotifyCapWF` and `PciNotifyCapOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    (isPowerOfTwo notifyOffMultiplier && notifyOffMultiplier % width == 0)",
                "    (isPowerOfTwo notifyOffMultiplier && notifyOffMultiplier % 1 == 0)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "        notifyOffMultiplier % (if offersNotifData then 4 else 2) = 0)",
                "        notifyOffMultiplier % 1 = 0)",
            ),
        ),
    ),
    TransportMutant(
        "P10_PAIR_PCI_ADMIN_VQ_DROP_DISJOINT_FLOOR",
        "paired_clause",
        "§4.1.4.3.1",
        "Pci",
        "Symmetrically relax `numQueues ≤ adminIdx` to `0 ≤ adminIdx` in BOTH `pciAdminVqConfigValid` and `PciAdminVqConfigOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  (decide (numQueues ≤ adminIdx) && decide (adminIdx + adminNum ≤ U16_MOD))",
                "  (decide (0 ≤ adminIdx) && decide (adminIdx + adminNum ≤ U16_MOD))",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    numQueues ≤ adminIdx ∧ adminIdx + adminNum ≤ U16_MOD",
                "    0 ≤ adminIdx ∧ adminIdx + adminNum ≤ U16_MOD",
            ),
        ),
    ),
    TransportMutant(
        "P11_PAIR_PCI_ADMIN_VQ_DROP_U16_CEILING",
        "paired_clause",
        "§4.1.4.3.1",
        "Pci",
        "Symmetrically relax `adminIdx + adminNum ≤ U16_MOD` to `≤ U32_MOD` in BOTH `pciAdminVqConfigValid` and `PciAdminVqConfigOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  (decide (numQueues ≤ adminIdx) && decide (adminIdx + adminNum ≤ U16_MOD))",
                "  (decide (numQueues ≤ adminIdx) && decide (adminIdx + adminNum ≤ U32_MOD))",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    numQueues ≤ adminIdx ∧ adminIdx + adminNum ≤ U16_MOD",
                "    numQueues ≤ adminIdx ∧ adminIdx + adminNum ≤ U32_MOD",
            ),
        ),
    ),
    TransportMutant(
        "P12_PAIR_PCI_AND_MMIO_QENABLE_DROP_LAYOUT_WF",
        "paired_clause",
        "§4.1.5.1.3",
        "Bridge",
        "Symmetrically relax `layoutWF` to `0 ≤ q.size` across `canEnable`, `PciQueueEnableOk`, and `MmioQueueEnableOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "def canEnable (q : QueueSlotConfig) (features : Nat) (ram : RamLayout) : Bool :=\n"
                "  q.sizeValueValid features q.size &&\n"
                "  (q.toVqConfig features).layoutWF ram",
                "def canEnable (q : QueueSlotConfig) (features : Nat) (_ram : RamLayout) : Bool :=\n"
                "  q.sizeValueValid features q.size &&\n"
                "  decide (0 ≤ q.size)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    (({ q with size := effSize }).toVqConfig st.driverFeatures).layoutWF cfg.ram = true",
                "    0 ≤ effSize",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "    (q.toVqConfig st.driverFeatures).layoutWF cfg.ram = true",
                "    0 ≤ q.size",
            ),
        ),
    ),
    TransportMutant(
        "P13_PAIR_PCI_COMMON_WRITE_ALLOW_QENABLE_ZERO",
        "paired_clause",
        "§4.1.4.3.2",
        "Pci",
        "Symmetrically relax `val == 1` to `val == 1 || val == 0` on `0x1C` in BOTH `pciCommonWriteCheck` and `PciCommonWriteValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  | pciCommonOffset .queueEnable, pciWordWidth => (val == 1) && pciQueueEnableCheck cfg st",
                "  | pciCommonOffset .queueEnable, pciWordWidth => (val == 1 || val == 0) && pciQueueEnableCheck cfg st",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  (offset = pciCommonOffset .queueEnable ∧ width = 2 ∧\n    val = 1 ∧ PciQueueEnableOk cfg st) ∨",
                "  (offset = pciCommonOffset .queueEnable ∧ width = 2 ∧\n    (val = 1 ∨ val = 0) ∧ PciQueueEnableOk cfg st) ∨",
            ),
        ),
    ),
    TransportMutant(
        "P14_PAIR_PCI_COMMON_WRITE_DROP_RING_RESET_FEAT",
        "paired_clause",
        "§2.6.1",
        "Pci",
        "Symmetrically drop `VIRTIO_F_RING_RESET` on `0x3A` in BOTH `pciCommonWriteCheck` and `PciCommonWriteValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  | pciCommonOffset .queueReset, pciWordWidth =>\n    hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET &&\n    st.featuresLocked &&",
                "  | pciCommonOffset .queueReset, pciWordWidth =>\n    (val == val) &&\n    st.featuresLocked &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  (offset = pciCommonOffset .queueReset ∧ width = 2 ∧\n    hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = true ∧",
                "  (offset = pciCommonOffset .queueReset ∧ width = 2 ∧\n    val = val ∧",
            ),
        ),
    ),
    # --- Mmio Paired Bool + Prop (P15..P18, P20, P26, P27, P29, P30) ---
    TransportMutant(
        "P15_PAIR_MMIO_SELECTOR_DROP_DEV_FEAT",
        "paired_clause",
        "§4.2.2.2",
        "Mmio",
        "Symmetrically drop `deviceFeaturesSelWritten` in BOTH `mmioDriverSelectorWrittenOk` and `MmioDriverSelectorWritten`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  if !isWrite && offset == mmioOffset .deviceFeatures then\n    st.deviceFeaturesSelWritten",
                "  if !isWrite && offset == mmioOffset .deviceFeatures then\n    true",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  (isWrite = false → offset = mmioOffset .deviceFeatures → st.deviceFeaturesSelWritten = true) ∧",
                "  (isWrite = false → offset = mmioOffset .deviceFeatures → True) ∧",
            ),
        ),
    ),
    TransportMutant(
        "P16_PAIR_MMIO_SELECTOR_DROP_DRV_FEAT",
        "paired_clause",
        "§4.2.2.2",
        "Mmio",
        "Symmetrically drop `driverFeaturesSelWritten` in BOTH `mmioDriverSelectorWrittenOk` and `MmioDriverSelectorWritten`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  else if isWrite && offset == mmioOffset .driverFeatures then\n    st.driverFeaturesSelWritten",
                "  else if isWrite && offset == mmioOffset .driverFeatures then\n    true",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  (isWrite = true → offset = mmioOffset .driverFeatures → st.driverFeaturesSelWritten = true)",
                "  (isWrite = true → offset = mmioOffset .driverFeatures → True)",
            ),
        ),
    ),
    TransportMutant(
        "P17_PAIR_MMIO_ACCESS_DROP_WIDTH4",
        "paired_clause",
        "§4.2.2.2",
        "Mmio",
        "Symmetrically relax `width == 4` to `width == width` in BOTH `mmioDriverAccessCheck` and `MmioDriverAccessOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  (width == 4) &&\n  (offset % 4 == 0) &&",
                "  (width == width) &&\n  (offset % 4 == 0) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  width = 4 ∧\n  offset % 4 = 0 ∧",
                "  width = width ∧\n  offset % 4 = 0 ∧",
            ),
        ),
    ),
    TransportMutant(
        "P18_PAIR_MMIO_ACCESS_ALLOW_PLACEHOLDER_WRITE",
        "paired_clause",
        "§4.2.3.1",
        "Mmio",
        "Symmetrically allow writes when `DeviceID == 0` in BOTH `mmioDriverAccessCheck` and `MmioDriverAccessOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "    (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) &&\n    (offset == mmioOffset .status ||",
                "    (cfg.deviceId != 0xFFFFFFFF) &&\n    (offset == mmioOffset .status ||",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "    cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER ∧\n    (offset = mmioOffset .status ∨",
                "    cfg.deviceId ≠ 0xFFFFFFFF ∧\n    (offset = mmioOffset .status ∨",
            ),
        ),
    ),
    TransportMutant(
        "P19_PAIR_PCI_COMMON_WRITE_DROP_GF_LOCK",
        "paired_clause",
        "§3.1.1",
        "Pci",
        "Symmetrically relax `!st.featuresLocked` on `pciCommonOffset .driverFeature` (`0x0C`) in BOTH `pciCommonWriteCheck` and `PciCommonWriteValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  | pciCommonOffset .driverFeature, pciDwordWidth => canWriteDriverFeatures st.status && !st.featuresLocked",
                "  | pciCommonOffset .driverFeature, pciDwordWidth => canWriteDriverFeatures st.status && (!st.featuresLocked || !st.activated)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  (offset = pciCommonOffset .driverFeature ∧ width = 4 ∧\n"
                "    canWriteDriverFeatures st.status = true ∧ st.featuresLocked = false) ∨",
                "  (offset = pciCommonOffset .driverFeature ∧ width = 4 ∧\n"
                "    canWriteDriverFeatures st.status = true ∧ (st.featuresLocked = false ∨ st.activated = false)) ∨",
            ),
        ),
    ),
    TransportMutant(
        "P20_PAIR_MMIO_PROBE_PLACEHOLDER_CONST_RELAX",
        "paired_clause",
        "§4.2.3.1",
        "Mmio",
        "Symmetrically change `MMIO_DEVICE_ID_PLACEHOLDER` from `0` to `0xFFFFFFFF` across BOTH executable and declarative MMIO specs",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "def MMIO_DEVICE_ID_PLACEHOLDER : BitVec 32 := 0#32",
                "def MMIO_DEVICE_ID_PLACEHOLDER : BitVec 32 := 0xFFFFFFFF#32",
            ),
        ),
    ),
    # --- BridgedRuntime Paired Bool + Prop (P21..P24) ---
    TransportMutant(
        "P21_PAIR_BRIDGED_GATE_DROP_SLOT_PRESENT",
        "paired_clause",
        "§2.6",
        "BridgedRuntime",
        "Symmetrically relax `0 < q.maxSize` to `0 ≤ q.maxSize` in BOTH `canStepBridgedQueue` and `CanStepBridgedQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  decide (0 < q.maxSize) &&",
                "  decide (0 ≤ q.maxSize) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  slot_present  : 0 < q.maxSize",
                "  slot_present  : 0 ≤ q.maxSize",
            ),
        ),
    ),
    TransportMutant(
        "P22_PAIR_BRIDGED_GATE_DROP_ENABLED",
        "paired_clause",
        "§4.1.4.3.2",
        "BridgedRuntime",
        "Symmetrically relax `q.enabled` to `decide (0 ≤ q.size)` in BOTH `canStepBridgedQueue` and `CanStepBridgedQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  decide (0 < q.maxSize) &&\n  q.enabled &&",
                "  decide (0 < q.maxSize) &&\n  decide (0 ≤ q.size) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  slot_enabled  : q.enabled = true",
                "  slot_enabled  : 0 ≤ q.size",
            ),
        ),
    ),
    TransportMutant(
        "P23_PAIR_BRIDGED_GATE_DROP_NOT_RESETTING",
        "paired_clause",
        "§2.6.1",
        "BridgedRuntime",
        "Symmetrically relax `!q.resetting` to `decide (0 ≤ q.size)` in BOTH `canStepBridgedQueue` and `CanStepBridgedQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  q.enabled &&\n  !q.resetting &&",
                "  q.enabled &&\n  decide (0 ≤ q.size) &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  not_resetting : q.resetting = false",
                "  not_resetting : 0 ≤ q.size",
            ),
        ),
    ),
    TransportMutant(
        "P24_PAIR_BRIDGED_GATE_DROP_NOT_FAILED",
        "paired_clause",
        "§2.1.1",
        "BridgedRuntime",
        "Symmetrically relax `!statusHasBit status VIRTIO_STATUS_FAILED` in `isDeviceLive`, `isDeviceSuspendingDrain`, and `CanStepBridgedQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&\n"
                "  !statusHasBit status VIRTIO_STATUS_SUSPEND &&\n"
                "  !statusHasBit status VIRTIO_STATUS_FAILED &&\n"
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET",
                "  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&\n"
                "  !statusHasBit status VIRTIO_STATUS_SUSPEND &&\n"
                "  decide (0 ≤ status.toNat) &&\n"
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&\n"
                "  statusHasBit status VIRTIO_STATUS_SUSPEND &&\n"
                "  !statusHasBit status VIRTIO_STATUS_FAILED &&\n"
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET &&",
                "  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&\n"
                "  statusHasBit status VIRTIO_STATUS_SUSPEND &&\n"
                "  decide (0 ≤ status.toNat) &&\n"
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  not_failed    : statusHasBit status VIRTIO_STATUS_FAILED = false",
                "  not_failed    : 0 ≤ status",
            ),
        ),
    ),
    # --- Additional PCI & MMIO Paired Bool + Prop (P25..P30) ---
    TransportMutant(
        "P25_PAIR_PCI_COMMON_WRITE_ALLOW_POST_ENABLE_QSIZE",
        "paired_clause",
        "§4.1.4.3.2",
        "Pci",
        "Symmetrically relax `!q.enabled` on `pciCommonOffset .queueSize` (`0x18`) in BOTH `pciCommonWriteCheck` and `PciCommonWriteValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "      !q.enabled &&\n      q.canMutateConfig st.status st.driverFeatures &&",
                "      (!q.enabled || !q.resetting) &&\n      q.canMutateConfig st.status st.driverFeatures &&",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "      q.enabled = false ∧\n      q.canMutateConfig st.status st.driverFeatures = true ∧\n      0 < val",
                "      (q.enabled = false ∨ q.resetting = false) ∧\n      q.canMutateConfig st.status st.driverFeatures = true ∧\n      0 < val",
            ),
        ),
    ),
    TransportMutant(
        "P26_PAIR_MMIO_ACCESS_READ_QRESET_DROP_FEAT",
        "paired_clause",
        "§4.2.2",
        "Mmio",
        "Symmetrically drop `VIRTIO_F_RING_RESET` on MMIO `QueueReset` read in BOTH `mmioDriverAccessCheck` and `MmioDriverAccessOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "      (offset == mmioOffset .queueReset &&\n"
                "        hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET &&\n"
                "        st.featuresLocked)",
                "      (offset == mmioOffset .queueReset &&\n"
                "        (offset == offset) &&\n"
                "        st.featuresLocked)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "      (offset = mmioOffset .queueReset ∧\n"
                "        hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = true ∧\n"
                "        st.featuresLocked = true)",
                "      (offset = mmioOffset .queueReset ∧\n"
                "        offset = offset ∧\n"
                "        st.featuresLocked = true)",
            ),
        ),
    ),
    TransportMutant(
        "P27_PAIR_MMIO_ACCESS_WRITE_QRESET_DROP_FEAT",
        "paired_clause",
        "§4.2.2",
        "Mmio",
        "Symmetrically drop `VIRTIO_F_RING_RESET` on MMIO `QueueReset` write in BOTH `mmioDriverAccessCheck` and `MmioDriverAccessOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "       (offset == mmioOffset .queueReset &&\n"
                "         canResetQueueStatus st.status &&\n"
                "         hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET &&\n"
                "         st.featuresLocked))))",
                "       (offset == mmioOffset .queueReset &&\n"
                "         canResetQueueStatus st.status &&\n"
                "         (offset == offset) &&\n"
                "         st.featuresLocked))))",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "       (offset = mmioOffset .queueReset ∧\n"
                "         canResetQueueStatus st.status = true ∧\n"
                "         hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = true ∧\n"
                "         st.featuresLocked = true))))",
                "       (offset = mmioOffset .queueReset ∧\n"
                "         canResetQueueStatus st.status = true ∧\n"
                "         offset = offset ∧\n"
                "         st.featuresLocked = true))))",
            ),
        ),
    ),
    TransportMutant(
        "P28_PAIR_PCI_COMMON_WRITE_ALLOW_POST_ENABLE_ADDR",
        "paired_clause",
        "§4.1.4.3.2",
        "Pci",
        "Symmetrically relax `!q.enabled` on queue ring GPA writes (`0x20..0x34`) in BOTH `pciCommonWriteCheck` and `PciCommonWriteValid`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  | pciCommonOffset .queueDesc, pciDwordWidth | pciHighOffset .queueDesc, pciDwordWidth\n"
                "  | pciCommonOffset .queueDriver, pciDwordWidth | pciHighOffset .queueDriver, pciDwordWidth\n"
                "  | pciCommonOffset .queueDevice, pciDwordWidth | pciHighOffset .queueDevice, pciDwordWidth =>\n"
                "    match lookupPciQueue? cfg st sel with\n"
                "    | none => false\n"
                "    | some q => !q.enabled && q.canMutateConfig st.status st.driverFeatures",
                "  | pciCommonOffset .queueDesc, pciDwordWidth | pciHighOffset .queueDesc, pciDwordWidth\n"
                "  | pciCommonOffset .queueDriver, pciDwordWidth | pciHighOffset .queueDriver, pciDwordWidth\n"
                "  | pciCommonOffset .queueDevice, pciDwordWidth | pciHighOffset .queueDevice, pciDwordWidth =>\n"
                "    match lookupPciQueue? cfg st sel with\n"
                "    | none => false\n"
                "    | some q => (!q.enabled || !q.resetting) && q.canMutateConfig st.status st.driverFeatures",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  ((offset = pciCommonOffset .queueDesc ∨ offset = pciHighOffset .queueDesc ∨\n"
                "    offset = pciCommonOffset .queueDriver ∨ offset = pciHighOffset .queueDriver ∨\n"
                "    offset = pciCommonOffset .queueDevice ∨ offset = pciHighOffset .queueDevice) ∧ width = 4 ∧\n"
                "    ∃ q, lookupPciQueue? cfg st st.queueSelect.toNat = some q ∧\n"
                "      q.enabled = false ∧\n"
                "      q.canMutateConfig st.status st.driverFeatures = true) ∨",
                "  ((offset = pciCommonOffset .queueDesc ∨ offset = pciHighOffset .queueDesc ∨\n"
                "    offset = pciCommonOffset .queueDriver ∨ offset = pciHighOffset .queueDriver ∨\n"
                "    offset = pciCommonOffset .queueDevice ∨ offset = pciHighOffset .queueDevice) ∧ width = 4 ∧\n"
                "    ∃ q, lookupPciQueue? cfg st st.queueSelect.toNat = some q ∧\n"
                "      (q.enabled = false ∨ q.resetting = false) ∧\n"
                "      q.canMutateConfig st.status st.driverFeatures = true) ∨",
            ),
        ),
    ),
    TransportMutant(
        "P29_PAIR_MMIO_ACCESS_ALLOW_WO_SHM_SEL_READ",
        "paired_clause",
        "§4.2.2",
        "Mmio",
        "Symmetrically allow reading write-only `SHMSel` (`0x0AC`) in BOTH `mmioDriverAccessCheck` and `MmioDriverAccessOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "      offset == mmioOffset .configGeneration ||",
                "      offset == mmioOffset .configGeneration ||\n      offset == mmioOffset .shmSel ||",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "      offset = mmioOffset .configGeneration ∨",
                "      offset = mmioOffset .configGeneration ∨\n      offset = mmioOffset .shmSel ∨",
            ),
        ),
    ),
    TransportMutant(
        "P30_PAIR_MMIO_ACCESS_ALLOW_RO_SHM_LEN_WRITE",
        "paired_clause",
        "§4.2.2",
        "Mmio",
        "Symmetrically allow writing read-only `SHMLenLow` (`0x0B0`) in BOTH `mmioDriverAccessCheck` and `MmioDriverAccessOk`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "     offset == mmioOffset .shmSel ||",
                "     offset == mmioOffset .shmSel ||\n     offset == mmioOffset .shmLenLow ||",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "     offset = mmioOffset .shmSel ∨",
                "     offset = mmioOffset .shmSel ∨\n     offset = mmioOffset .shmLenLow ∨",
            ),
        ),
    ),
    # --- OASIS VIRTIO 1.4 CS01 §3.4 Suspend Paired Bool + Prop (P31..P32) ---
    TransportMutant(
        "P31_PAIR_BRIDGED_GATE_DROP_NOT_SUSPENDED",
        "paired_clause",
        "§3.4.2",
        "BridgedRuntime",
        "Symmetrically relax `!statusHasBit status VIRTIO_STATUS_SUSPEND` in BOTH `isDeviceLive` and `CanStepBridgedQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&\n"
                "  !statusHasBit status VIRTIO_STATUS_SUSPEND &&\n"
                "  !statusHasBit status VIRTIO_STATUS_FAILED &&\n"
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET",
                "  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&\n"
                "  decide (0 ≤ status.toNat) &&\n"
                "  !statusHasBit status VIRTIO_STATUS_FAILED &&\n"
                "  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  not_suspended : statusHasBit status VIRTIO_STATUS_SUSPEND = false",
                "  not_suspended : 0 ≤ status",
            ),
        ),
    ),
    TransportMutant(
        "P32_PAIR_SUSPEND_DRAIN_SHIFT_UNNOTIFIED_THRESHOLD",
        "paired_clause",
        "§3.4.2",
        "BridgedRuntime",
        "Symmetrically shift `completedSinceCheck == 0` to `1` in BOTH `activeQueueDrained` and `BridgedSuspendDrainReady`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  | .split st  => st.inFlight.isEmpty && (st.completedSinceCheck == 0)\n"
                "  | .packed st => st.inFlight.isEmpty && (st.completedSinceCheck == 0)",
                "  | .split st  => st.inFlight.isEmpty && (st.completedSinceCheck == 1)\n"
                "  | .packed st => st.inFlight.isEmpty && (st.completedSinceCheck == 1)",
            ),
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "    (∀ st, p.2 = .split st → st.inFlight = [] ∧ st.completedSinceCheck = 0) ∧\n"
                "    (∀ st, p.2 = .packed st → st.inFlight = [] ∧ st.completedSinceCheck = 0)",
                "    (∀ st, p.2 = .split st → st.inFlight = [] ∧ st.completedSinceCheck = 1) ∧\n"
                "    (∀ st, p.2 = .packed st → st.inFlight = [] ∧ st.completedSinceCheck = 1)",
            ),
        ),
    ),
)

ORACLE_SCENARIO_MUTANTS: Tuple[TransportMutant, ...] = (
    # --- TRANSPORT_LIFECYCLE (M01..M04) ---
    TransportMutant(
        "M01_ORACLE_LIFE_ALLOW_BIT_CLEARING",
        "oracle_scenario",
        "§2.1.1",
        "Lifecycle",
        "Executable oracle relaxation: allow clearing non-zero status bits (`3 -> 1`)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if (newB &&& curStatus) != curStatus then\n      .rejected (.clearedBit curStatus newB)",
                "    else if false then\n      .rejected (.clearedBit curStatus newB)",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m01_status_clear_bit",
    ),
    TransportMutant(
        "M02_ORACLE_LIFE_ALLOW_FORGE_NEEDS_RESET",
        "oracle_scenario",
        "§2.1.1",
        "Lifecycle",
        "Executable oracle relaxation: allow driver to set `DEVICE_NEEDS_RESET` (bit 6)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if !statusHasBit curStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET &&\n"
                "        statusHasBit newB VIRTIO_STATUS_DEVICE_NEEDS_RESET then",
                "    else if false then",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m02_forge_needs_reset",
    ),
    TransportMutant(
        "M03_ORACLE_LIFE_ALLOW_AFTER_FAILED",
        "oracle_scenario",
        "§2.1.1",
        "Lifecycle",
        "Executable oracle relaxation: allow status transitions after `FAILED` without reset",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if statusHasBit curStatus VIRTIO_STATUS_FAILED then\n      .rejected (.failedRequiresReset curStatus newB)",
                "    else if false then\n      .rejected (.failedRequiresReset curStatus newB)",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m03_after_failed",
    ),
    TransportMutant(
        "M04_ORACLE_LIFE_ALLOW_POST_LOCK_FEAT",
        "oracle_scenario",
        "§3.1.1",
        "Lifecycle",
        "Executable oracle relaxation: allow feature word writes after `FEATURES_OK` lock",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "    if !canWriteDriverFeatures st.status || st.featuresLocked then\n      .rejected (.featureWriteNotAllowed st.status) st",
                "    if false then\n      .rejected (.featureWriteNotAllowed st.status) st",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m04_post_lock_feat",
    ),
    # --- TRANSPORT_FEATURE_NEGOTIATE (M05..M08) ---
    TransportMutant(
        "M05_ORACLE_FEAT_DROP_VERSION1",
        "oracle_scenario",
        "§6.2",
        "Lifecycle",
        "Executable oracle relaxation: omit `VIRTIO_F_VERSION_1` requirement on offered features",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  hasFeatureBit offered VIRTIO_F_VERSION_1 &&\n  featureMaskTransportValid kind offered sriovCap &&",
                "  featureMaskTransportValid kind offered sriovCap &&",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m05_feat_no_v1",
    ),
    TransportMutant(
        "M06_ORACLE_FEAT_DROP_SRIOV_CAP_GATE",
        "oracle_scenario",
        "§6.2",
        "Lifecycle",
        "Executable oracle relaxation: allow `VIRTIO_F_SR_IOV` when `sriovCap = false`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "    (if sriovCap then featureBit VIRTIO_F_SR_IOV else 0) |||",
                "    featureBit VIRTIO_F_SR_IOV |||",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m06_sriov_no_cap",
    ),
    TransportMutant(
        "M07_ORACLE_FEAT_ALLOW_MMIO_PCI_ONLY",
        "oracle_scenario",
        "§6",
        "Lifecycle",
        "Executable oracle relaxation: allow PCI-only features (`ADMIN_VQ`/`SR_IOV`) on MMIO",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  | .mmio => devLow ||| commonReserved ||| devHigh",
                "  | .mmio => devLow ||| commonReserved ||| pciOnly ||| devHigh",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m07_mmio_pci_only",
    ),
    TransportMutant(
        "M08_ORACLE_FEAT_DROP_ACCEPTED_DEPS",
        "oracle_scenario",
        "§2.2.1",
        "Lifecycle",
        "Executable oracle relaxation: ignore `featureDepsSatisfied` during feature negotiation",
        (
            SpecEdit(
                "LeanVirtio/Spec/Features.lean",
                "  featureMaskTransportValid kind accepted sriovCap &&\n  featureDepsSatisfied accepted deps",
                "  featureMaskTransportValid kind accepted sriovCap",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m08_feat_dep_viol",
    ),
    # --- TRANSPORT_NOTIFY_DECODE (M09..M11) ---
    TransportMutant(
        "M09_ORACLE_NOTIFY_IGNORE_NOTIF_CFG_DATA",
        "oracle_scenario",
        "§4.1.5.2.1",
        "Lifecycle",
        "Executable oracle relaxation: ignore `VIRTIO_F_NOTIF_CONFIG_DATA` in doorbell token decode",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "  if notifConfigData then queueNotifConfigData else vqIndex",
                "  vqIndex",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m09_notif_cfg_data",
    ),
    TransportMutant(
        "M10_ORACLE_NOTIFY_PACKED_DROP_15BIT_MASK",
        "oracle_scenario",
        "§2.9",
        "Lifecycle",
        "Executable oracle relaxation: shift Packed 32-bit doorbell `next_off` slice to `31:17` (`BitVec 15` enforces width)",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "      .ok (.packedWithData actualTok (raw.extractLsb 30 16) (raw.getLsbD 31))",
                "      .ok (.packedWithData actualTok (raw.extractLsb 31 17) (raw.getLsbD 31))",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m10_packed_notify_mask",
    ),
    TransportMutant(
        "M11_ORACLE_NOTIFY_MMIO_ALLOW_NOTIF_CFG",
        "oracle_scenario",
        "§6",
        "Lifecycle",
        "Executable oracle relaxation: permit PCI-only `NOTIF_CONFIG_DATA` on MMIO doorbell decode",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/StateMachine.lean",
                "  if kind == .mmio && notifConfigData then\n    .error .notifConfigDataUnsupportedOnMmio",
                "  if false then\n    .error .notifConfigDataUnsupportedOnMmio",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m11_mmio_notif_cfg",
    ),
    # --- TRANSPORT_CONFIG_TRACE (M12..M14) ---
    TransportMutant(
        "M12_ORACLE_CFG_SKIP_GEN_BUMP",
        "oracle_scenario",
        "§2.5.1",
        "ConfigSpace",
        "Executable oracle relaxation: skip marking a device config update dirty",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "newBytes, dirty := true }",
                "newBytes, dirty := false }",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m12_cfg_gen_bump",
    ),
    TransportMutant(
        "M13_ORACLE_CFG_ACCEPT_TORN_SNAPSHOT",
        "oracle_scenario",
        "§2.5.1",
        "ConfigSpace",
        "Executable oracle relaxation: accept torn 64-bit config snapshot without retrying",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "      if configSnapshotConsistentCheck genBefore genAfter then",
                "      if true then",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m13_cfg_torn_snap",
    ),
    TransportMutant(
        "M14_ORACLE_CFG_PCI_NO_8BIT_WRAP",
        "oracle_scenario",
        "§4.1.4.3",
        "ConfigSpace",
        "Executable oracle relaxation: fail to wrap PCI `config_generation` modulo 256",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/ConfigSpace.lean",
                "  | .pci => 8",
                "  | .pci => 32",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m14_cfg_pci_wrap",
    ),
    # --- TRANSPORT_PCI_TRACE (M15..M19) ---
    TransportMutant(
        "M15_ORACLE_PCI_QENABLE_ALLOW_ZERO",
        "oracle_scenario",
        "§4.1.4.3.2",
        "Pci",
        "Executable oracle relaxation: permit PCI `queue_enable = 0`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    if val == 0 then\n      -- §4.1.4.3.2: The driver MUST NOT write a 0 to queue_enable.\n      .rejected (.queueEnableZeroForbidden sel) st",
                "    if false then\n      -- §4.1.4.3.2: The driver MUST NOT write a 0 to queue_enable.\n      .rejected (.queueEnableZeroForbidden sel) st",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m15_pci_qenable_zero",
    ),
    TransportMutant(
        "M16_ORACLE_PCI_POST_ENABLE_ADDR_MUTATE",
        "oracle_scenario",
        "§4.1.4.3.2",
        "Pci",
        "Executable oracle relaxation: allow mutating PCI ring GPA after `queue_enable = 1`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    if q.enabled then\n      .rejected (.queueAlreadyEnabled sel) st",
                "    if false then\n      .rejected (.queueAlreadyEnabled sel) st",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m16_pci_post_en_addr",
    ),
    TransportMutant(
        "M17_ORACLE_PCI_DROP_LAYOUT_WF",
        "oracle_scenario",
        "§4.1.5.1.3",
        "Bridge",
        "Executable oracle relaxation: bypass Phase 1a `VqConfig.layoutWF` alignment/RAM check on enable",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/QueueSlot.lean",
                "  q.sizeValueValid features q.size &&\n  (q.toVqConfig features).layoutWF ram",
                "  q.sizeValueValid features q.size",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m17_pci_bad_layout",
    ),
    TransportMutant(
        "M18_ORACLE_PCI_ADMIN_VQ_UNNEGOTIATED",
        "oracle_scenario",
        "§4.1.4.3",
        "Pci",
        "Executable oracle relaxation: permit reading `admin_queue_index` (`0x3C`) before negotiating `ADMIN_VQ`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  | pciCommonOffset .adminQueueIndex, pciWordWidth =>\n    if hasFeatureBit st.driverFeatures VIRTIO_F_ADMIN_VQ && st.featuresLocked then",
                "  | pciCommonOffset .adminQueueIndex, pciWordWidth =>\n    if true then",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m18_pci_admin_unneg",
    ),
    TransportMutant(
        "M19_ORACLE_PCI_ISR_READ_NO_CLEAR",
        "oracle_scenario",
        "§4.1.4.5.1",
        "Pci",
        "Executable oracle relaxation: fail to clear PCI INT#x ISR status to `0` upon read",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "    .readOk st.isrStatus.toNat { st with isrStatus := 0#8 }",
                "    .readOk st.isrStatus.toNat st",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m19_pci_isr_clear",
    ),
    # --- TRANSPORT_MMIO_TRACE (M20..M22) ---
    TransportMutant(
        "M20_ORACLE_MMIO_STATUS_TRUNCATE_8BIT",
        "oracle_scenario",
        "§4.2.2",
        "Mmio",
        "Executable oracle relaxation: silently truncate MMIO 32-bit `Status = 0x100` to 8-bit `0`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "      match validateStatusWrite st.status word.toNat acceptable suspNeg with",
                "      match validateStatusWrite st.status (word.toNat % 256) acceptable suspNeg with",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m20_mmio_status_trunc",
    ),
    TransportMutant(
        "M21_ORACLE_MMIO_PLACEHOLDER_ALLOW_WRITE",
        "oracle_scenario",
        "§4.2.3.1",
        "Mmio",
        "Executable oracle relaxation: permit MMIO register writes when `DeviceID == 0` placeholder",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "  if cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then\n    .rejected .placeholderDevice st",
                "  if false then\n    .rejected .placeholderDevice st",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m21_mmio_dev0_write",
    ),
    TransportMutant(
        "M22_ORACLE_MMIO_SHM_UNIMPL_ZERO",
        "oracle_scenario",
        "§4.2.2",
        "Mmio",
        "Executable oracle relaxation: return `0` instead of `0xFFFFFFFF` sentinel for unimplemented `SHMLenLow`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Mmio.lean",
                "    | mmioOffset .shmLenLow =>\n      .readOk (match selShm? with | some (_, len) => (len.extractLsb' 0 32).toNat | none => MMIO_SHM_UNIMPLEMENTED_WORD.toNat) st",
                "    | mmioOffset .shmLenLow =>\n      .readOk (match selShm? with | some (_, len) => (len.extractLsb' 0 32).toNat | none => 0) st",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m22_mmio_shm_sentinel",
    ),
    # --- BridgedRuntime via PCI & MMIO Oracle Opcodes (M23..M24) ---
    TransportMutant(
        "M23_ORACLE_BRIDGED_ALLOW_RAW_RESET",
        "oracle_scenario",
        "§2.6.1",
        "BridgedRuntime",
        "Executable oracle relaxation: allow raw Phase 1a `.resetQueue` (`BS:0:R`) bypass in `canStepBridgedQueue`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "  !q.resetting &&\n  !op.isRawReset",
                "  !q.resetting",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m23_bridged_raw_reset",
    ),
    TransportMutant(
        "M24_ORACLE_BRIDGED_MMIO_DROP_FAULT_PROP",
        "oracle_scenario",
        "§2.1.2",
        "BridgedRuntime",
        "Executable oracle relaxation: drop Phase 1a `needsReset` -> MMIO `DEVICE_NEEDS_RESET` propagation",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "        let doFault := st'.needsReset && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET\n"
                "        let t2 := if doFault then (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1",
                "        let doFault := false\n"
                "        let t2 := if doFault then (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1",
                count=0,
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m24_bridged_mmio_fault",
    ),
    # --- OASIS VIRTIO 1.4 CS01 §3.4 Device Suspend/Resume Oracle Opcodes (M25..M26) ---
    TransportMutant(
        "M25_ORACLE_SUSPEND_ALLOW_UNNEGOTIATED",
        "oracle_scenario",
        "§3.4.1",
        "Lifecycle",
        "Executable oracle relaxation: permit `SUSPEND` status write without negotiating `VIRTIO_F_SUSPEND`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "    else if curStatus == STATUS_INIT_DRIVER_OK && newB == STATUS_SUSPENDING then\n"
                "      if suspendNegotiated then",
                "    else if curStatus == STATUS_INIT_DRIVER_OK && newB == STATUS_SUSPENDING then\n"
                "      if true then",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m25_suspend_unnegotiated",
    ),
    TransportMutant(
        "M26_ORACLE_PCI_SUSPEND_DROP_DEFERRED_CFG",
        "oracle_scenario",
        "§3.4.2",
        "Pci",
        "Executable oracle relaxation: drop deferred config-change IRQ latch while PCI device is suspended",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "        .ok { st with pendingConfigSpace := some cs', deferredConfigChange := true }",
                "        .ok { st with pendingConfigSpace := some cs' }",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m26_pci_suspend_defer_cfg",
    ),
    TransportMutant(
        "M27_ORACLE_BRIDGED_SUSPEND_SKIP_DRAIN_CHECK",
        "oracle_scenario",
        "§3.4.2",
        "BridgedRuntime",
        "Executable oracle relaxation: skip `bridgedSuspendDrainReadyFor` enforcement on PCI `.device (.completeSuspend true)`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "    | .device (.completeSuspend succeeded) =>                                            -- §3.4.2: require drain before presenting STATUS_SUSPENDED\n"
                "      if succeeded && !bridgedSuspendDrainReadyFor (lookupPciQueue? cfg bs.transport) bs.activeQueues then",
                "    | .device (.completeSuspend succeeded) =>                                            -- §3.4.2: require drain before presenting STATUS_SUSPENDED\n"
                "      if false && succeeded && !bridgedSuspendDrainReadyFor (lookupPciQueue? cfg bs.transport) bs.activeQueues then",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m27_bridged_suspend_drain_incomplete",
    ),
    TransportMutant(
        "M28_ORACLE_SUSPENDING_DROP_DEFERRED_CFG",
        "oracle_scenario",
        "§3.4.2",
        "Lifecycle",
        "Executable oracle relaxation: drop `.suspending` config-change deferral in `isDeviceConfigChangeDeferred`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Lifecycle/Status.lean",
                "      (trans == .suspending || trans == .resuming)))",
                "      (trans == .resuming)))",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m28_suspending_defer_cfg",
    ),
    TransportMutant(
        "M29_ORACLE_SUSPEND_ALLOW_SELECTOR_WRITE",
        "oracle_scenario",
        "§3.4.1",
        "Pci",
        "Executable oracle relaxation: allow PCI `queue_select` (`0x16`) writes while `SUSPEND` is set",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Pci.lean",
                "  -- queue_select (le16, §3.4.1/§3.4.2: forbidden while SUSPEND is set)\n"
                "  | pciCommonOffset .queueSelect, pciWordWidth =>\n"
                "    if statusHasBit st.status VIRTIO_STATUS_SUSPEND then",
                "  -- queue_select (le16, §3.4.1/§3.4.2: forbidden while SUSPEND is set)\n"
                "  | pciCommonOffset .queueSelect, pciWordWidth =>\n"
                "    if false then",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m29_pci_suspend_selector_write",
    ),
    TransportMutant(
        "M30_ORACLE_BRIDGED_MMIO_SUSPEND_SKIP_DRAIN_CHECK",
        "oracle_scenario",
        "§3.4.2",
        "BridgedRuntime",
        "Executable oracle relaxation: skip `bridgedSuspendDrainReadyFor` enforcement on MMIO `.device (.completeSuspend true)`",
        (
            SpecEdit(
                "LeanVirtio/Spec/Transport/Runtime.lean",
                "    | .device (.completeSuspend succeeded) =>                                                     -- §3.4.2: require drain before presenting STATUS_SUSPENDED\n"
                "      if succeeded && !bridgedSuspendDrainReadyFor (fun idx => bs.transport.queues[idx]?) bs.activeQueues then",
                "    | .device (.completeSuspend succeeded) =>                                                     -- §3.4.2: require drain before presenting STATUS_SUSPENDED\n"
                "      if false && succeeded && !bridgedSuspendDrainReadyFor (fun idx => bs.transport.queues[idx]?) bs.activeQueues then",
            ),
        ),
        executable_oracle=True,
        expected_scenario_tag="sv_m30_bridged_mmio_suspend_drain_incomplete",
    ),
)

MUTANTS: Tuple[TransportMutant, ...] = (
    CONJUNCT_DROP_MUTANTS + PAIRED_CLAUSE_MUTANTS + ORACLE_SCENARIO_MUTANTS
)


def get_mutants_by_id(mutants: Sequence[TransportMutant] = MUTANTS) -> Dict[str, TransportMutant]:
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
    scope_stack: List[Tuple[str, str]] = []  # (block_kind, ns_segment)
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

def _uses_new_transport_layout(lean_root: Path) -> bool:
    src_root = _spec_src_root(lean_root)
    return (src_root / "LeanVirtio" / "Spec" / "Transport").is_dir()


def _transport_spec_rel_paths(lean_root: Path) -> List[str]:
    src_root = _spec_src_root(lean_root)
    if _uses_new_transport_layout(lean_root):
        out: List[str] = []
        feat = src_root / "LeanVirtio" / "Spec" / "Features.lean"
        if feat.is_file():
            out.append("LeanVirtio/Spec/Features.lean")
        for d in (src_root / LIFECYCLE_REL_DIR, src_root / TRANSPORT_REL_DIR):
            if d.is_dir():
                for p in sorted(d.glob("*.lean")):
                    out.append(p.relative_to(src_root).as_posix())
        return out
    tdir = src_root / "LeanVirtio" / "Transport"
    if not tdir.is_dir():
        return []
    return [
        p.relative_to(src_root).as_posix()
        for p in sorted(tdir.glob("*.lean"))
        if p.name != "Proofs.lean"
    ]


def _transport_proof_rel_paths(lean_root: Path) -> List[str]:
    src_root = _spec_src_root(lean_root)
    if _uses_new_transport_layout(lean_root):
        out: List[str] = []
        for cand in (
            src_root / "LeanVirtio" / "Proofs" / "Lifecycle.lean",
            src_root / "LeanVirtio" / "Proofs" / "Witnesses" / "Transport.lean",
        ):
            if cand.is_file():
                out.append(cand.relative_to(src_root).as_posix())
        pdir = src_root / TRANSPORT_PROOFS_REL_DIR
        if pdir.is_dir():
            out.extend(p.relative_to(src_root).as_posix() for p in sorted(pdir.rglob("*.lean")))
        return sorted(set(out))
    pdir = src_root / "LeanVirtio" / "Transport" / "Proofs"
    if not pdir.is_dir():
        return []
    return [p.relative_to(src_root).as_posix() for p in sorted(pdir.rglob("*.lean"))]


def _oracle_transport_rel_paths(lean_root: Path) -> List[str]:
    src_root = _spec_src_root(lean_root)
    odir = src_root / "LeanVirtio" / "Oracle" / "Transport"
    if not odir.is_dir():
        odir = src_root / "Oracle" / "Transport"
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
    from `Transport/Proofs/**` and `Oracle/**`) and zero duplicate/shadowed helpers in
    `LeanVirtio/Transport/*.lean`."""
    errors: List[str] = []
    spec_rels = _transport_spec_rel_paths(lean_root)
    proof_rels = _transport_proof_rel_paths(lean_root)
    oracle_rels = _oracle_transport_rel_paths(lean_root)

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

    # Kernel dependency lookup from `trace_export`
    kernel_used_by_proofs: Set[str] = set()
    kernel_spec_deps_by_decl: Dict[str, Set[str]] = {}
    if export_data is not None:
        for d in export_data.get("declarations", ()):
            mod = str(d.get("module", ""))
            deps = set(d.get("typeDeps", ())) | set(d.get("valueDeps", ()))
            is_t_proof = (
                mod.startswith("LeanVirtio.Transport.Proofs")
                or mod.startswith("LeanVirtio.Proofs.Transport")
                or mod in {"LeanVirtio.Proofs.Lifecycle", "LeanVirtio.Proofs.Witnesses.Transport"}
            )
            is_t_spec = (
                mod.startswith("LeanVirtio.Spec.Transport.")
                or mod.startswith("LeanVirtio.Spec.Lifecycle.")
                or mod == "LeanVirtio.Spec.Features"
                or (mod.startswith("LeanVirtio.Transport.") and not mod.startswith("LeanVirtio.Transport.Proofs"))
            )
            if is_t_proof:
                for dep in deps:
                    kernel_used_by_proofs.add(dep.rsplit(".", 1)[-1])
                    kernel_used_by_proofs.add(dep)
            elif is_t_spec:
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

    # Duplicate / Core-shadowing checks
    for d in tracked_decls:
        short = d.name.rsplit(".", 1)[-1]
        if d.kind in {"def", "abbrev"} and short in CORE_SHARED_SYMBOLS_NO_SHADOW:
            errors.append(
                f"4(a) DuplicateCoreHelper: `{d.rel_path}:{d.line_start}` redefines `{d.name}` "
                f"which already exists in `LeanVirtio.Core` / `LeanVirtio.Virtqueue`"
            )
        if d.qualified_name in seen_names:
            errors.append(
                f"4(a) DuplicateTransportDef: `{d.qualified_name}` defined in both "
                f"`{seen_names[d.qualified_name]}` and `{d.rel_path}:{d.line_start}`"
            )
        seen_names[d.qualified_name] = f"{d.rel_path}:{d.line_start}"

    # Build transitive liveness set seeded from direct usage in `Transport/Proofs/**` and `Oracle/**`.
    # Walking dependencies backwards catches dead connected components (e.g. an unused
    # `inductive ActiveQueueRuntime` referenced only by an unused `def initActiveQueueRuntime`).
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

    # Reverse-dependency closure over spec declarations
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
                    f"from `Transport/Proofs/` and `Oracle/`"
                )
            else:
                dead_types.append(loc)
                errors.append(
                    f"4(a) DeadTypeDecl: `{d.rel_path}:{d.line_start}` {d.kind} `{d.name}` is unreachable "
                    f"from `Transport/Proofs/` and `Oracle/`"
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
                    f"is not called by any downstream spec function and appears in zero theorem statements in `Transport/Proofs/`"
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
    r"discard|empty|out-of-bounds|unknown|invalid|reject|error|fallback)",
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
    """Family 4(b): Enforce zero undocumented `_` wildcard pattern binders in `LeanVirtio/Transport/*.lean`."""
    errors: List[str] = []
    spec_rels = _transport_spec_rel_paths(lean_root)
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


_CHECKER_IDENT_PAT = r"(?:[A-Za-z0-9_'.]*(?:Check|Ok|Valid|Legal)|(?:check|valid|can|is)[A-Z][A-Za-z0-9_'.]*)"

_FORBIDDEN_LEAN_HYGIENE_PATTERNS: Tuple[Tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*axiom\b", re.MULTILINE), "custom axiom"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bbv_decide\b"), "bv_decide"),
    (re.compile(r"@\[[^\]]*\boasis(?:_condition)?\b"), "premature @[oasis] tag in staged-lock Transport module"),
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
    `iff` + consequence coverage per declarative proof module, anti-tautology, and
    precondition non-vacuity across `LeanVirtio/Transport/**`."""
    errors: List[str] = []

    src_root = _spec_src_root(lean_root)
    new_layout = _uses_new_transport_layout(lean_root)
    if new_layout:
        spec_mods = EXPECTED_SPEC_MODULES
        proof_mods = EXPECTED_PROOF_MODULES
        spec_umb_rel = "LeanVirtio/Spec/Transport.lean"
        proof_umb_rel = "LeanVirtio/Proofs/Transport.lean"
        def _spec_mod_full(m: str) -> str:
            return f"LeanVirtio.{m}"
        def _proof_mod_full(m: str) -> str:
            return f"LeanVirtio.{m}"
        def _spec_mod_rel(m: str) -> str:
            return "LeanVirtio/" + m.replace(".", "/") + ".lean"
        def _proof_mod_rel(m: str) -> str:
            return "LeanVirtio/" + m.replace(".", "/") + ".lean"
    else:
        spec_mods = ("Lifecycle", "ConfigSpace", "Bridge", "Pci", "Mmio", "BridgedRuntime")
        proof_mods = ("Lifecycle", "Pci", "Mmio", "Witnesses", "Bridge")
        spec_umb_rel = "LeanVirtio/Transport.lean"
        proof_umb_rel = "LeanVirtio/Transport/Proofs.lean"
        tdir_legacy = src_root / "LeanVirtio/Transport"
        if not tdir_legacy.is_dir():
            return ["4(c) MissingTransportDir: `LeanVirtio/Spec/Transport/` directory does not exist"], {}
        def _spec_mod_full(m: str) -> str:
            return f"LeanVirtio.Transport.{m}"
        def _proof_mod_full(m: str) -> str:
            return f"LeanVirtio.Transport.Proofs.{m}"
        def _spec_mod_rel(m: str) -> str:
            return f"LeanVirtio/Transport/{m}.lean"
        def _proof_mod_rel(m: str) -> str:
            return f"LeanVirtio/Transport/Proofs/{m}.lean"

    for mod in spec_mods:
        rel = _spec_mod_rel(mod)
        if not (src_root / rel).is_file():
            errors.append(f"4(c) MissingSpecModule: expected `{rel}`")

    if not (src_root / spec_umb_rel).is_file():
        errors.append(f"4(c) MissingUmbrella: expected `{spec_umb_rel}`")
    else:
        t_umb_txt = strip_lean_comments_and_strings(
            (src_root / spec_umb_rel).read_text(encoding="utf-8")
        )
        for mod in spec_mods:
            full_m = _spec_mod_full(mod)
            if not re.search(rf"\bimport\s+(?:all\s+)?{re.escape(full_m)}\b", t_umb_txt):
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

    all_transport_lean = sorted(set(
        ([spec_umb_rel] if (src_root / spec_umb_rel).is_file() else [])
        + ([proof_umb_rel] if (src_root / proof_umb_rel).is_file() else [])
        + _transport_spec_rel_paths(lean_root)
        + _transport_proof_rel_paths(lean_root)
    ))
    for rel in all_transport_lean:
        stripped = strip_lean_comments_and_strings((src_root / rel).read_text(encoding="utf-8"))
        for pat, desc in _FORBIDDEN_LEAN_HYGIENE_PATTERNS:
            for m in pat.finditer(stripped):
                ln = stripped[: m.start()].count("\n") + 1
                errors.append(f"4(c) ForbiddenToken ({desc}): `{rel}:{ln}`")

    # Anti-Biconditional-Illusion check: forbid declarative `Prop` relations/predicates in spec modules
    # that merely equate an executable `step*` / `*Check` / `*Valid` function to `true` or an outcome.
    for rel in _transport_spec_rel_paths(lean_root):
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
                        f"`{d.name}` delegates directly to executable `{efn} ... = ...` (biconditional illusion; "
                        f"write an independent `inductive` or case-by-case `Prop` specification)"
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
                mod.startswith("LeanVirtio.Transport")
                or mod.startswith("LeanVirtio.Spec.Transport")
                or mod.startswith("LeanVirtio.Spec.Lifecycle")
                or mod == "LeanVirtio.Spec.Features"
                or mod.startswith("LeanVirtio.Proofs.Transport")
                or mod in {"LeanVirtio.Proofs.Lifecycle", "LeanVirtio.Proofs.Witnesses.Transport"}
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
                mod.startswith("LeanVirtio.Transport")
                or mod.startswith("LeanVirtio.Spec.Transport")
                or mod.startswith("LeanVirtio.Spec.Lifecycle")
                or mod == "LeanVirtio.Spec.Features"
                or mod.startswith("LeanVirtio.Proofs.Transport")
                or mod in {"LeanVirtio.Proofs.Lifecycle", "LeanVirtio.Proofs.Witnesses.Transport"}
            ) and d.get("ppType"):
                pp_by_short[str(d["name"]).rsplit(".", 1)[-1]] = str(d["ppType"])

    pos_witnesses_total: List[str] = []
    neg_witnesses_total: List[str] = []
    iff_theorems_total: List[str] = []
    consequence_theorems_total: List[str] = []
    inhabited_positive_text: List[str] = []

    decl_proof_mods = DECLARATIVE_PROOF_MODULES if new_layout else ("Lifecycle", "Pci", "Mmio", "Bridge")
    wit_proof_mods = WITNESS_PROOF_MODULES if new_layout else ("Witnesses", "Bridge")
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
                        f"must be an unconditional closed ground witness (no `→` premise that could be vacuous)"
                    )
                if (
                    re.search(r"=\s*(?:Except)?\.error\b", stmt_rhs)
                    or re.search(r"=\s*(?:[A-Za-z0-9_.]*\.)?rejected\b", stmt_rhs)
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
                        f"must be an unconditional closed ground witness (use `¬ Prop` or `= false` / `= .rejected ...`, not `→`)"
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
        if mod in decl_proof_mods:
            if not mod_iff:
                errors.append(f"4(c) MissingIffEquivalence: `{rel}` has 0 `exec ↔ decl` (`*_iff*`) equivalence theorems")
            if not mod_conseq:
                errors.append(
                    f"4(c) MissingConsequenceTheorems: `{rel}` has 0 downstream semantic consequence theorems beyond `*_iff` and witnesses"
                )

    if not pos_witnesses_total:
        errors.append("4(c) MissingPositiveWitnesses: `Transport/Proofs/` has 0 positive witnesses (`pos_*`)")
    if not neg_witnesses_total:
        errors.append("4(c) MissingNegativeWitnesses: `Transport/Proofs/` has 0 negative witnesses (`neg_*`)")

    # Cross-check that every `step*` / `run*` transition function in `LeanVirtio/Transport/*.lean`
    # is constructively inhabited (directly or via a wrapping `run*`/`step*` caller) by at least one
    # unconditional `pos_*` witness!
    all_pos_corpus = "\n".join(inhabited_positive_text)
    spec_all_decls = [
        d
        for rel in _transport_spec_rel_paths(lean_root)
        for d in extract_lean_declarations(lean_root, rel)
        if d.kind == "def"
    ]
    spec_step_decls = [
        d
        for d in spec_all_decls
        if re.match(r"^(?:step|run)(?:[A-Z_]|$)", d.name.rsplit(".", 1)[-1])
    ]
    # Direct hit OR transitive hit via another `step*`/`run*` def that is directly hit in `pos_*`.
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
                f"positive reachability witnesses in `Transport/Proofs/` (vacuity hazard)"
            )

    return errors, {
        "positive_witness_count": len(pos_witnesses_total),
        "negative_witness_count": len(neg_witnesses_total),
        "iff_theorem_count": len(iff_theorems_total),
        "consequence_theorem_count": len(consequence_theorems_total),
        "uninhabited_transitions": uninhabited_transitions,
    }


def check_feature_polarity_coverage(lean_root: Path) -> Tuple[List[str], Dict[str, Any]]:
    """Family 4(d): Verify all 12 OASIS §6 reserved feature bits are modeled in `Lifecycle.lean`
    and exercised in BOTH `true` and `false` polarities across `LeanVirtio/Transport/Proofs/**`."""
    errors: List[str] = []
    src_root = _spec_src_root(lean_root)
    lifecycle_path = src_root / "LeanVirtio" / "Spec" / "Features.lean"
    if not lifecycle_path.is_file():
        lifecycle_path = src_root / "LeanVirtio" / "Transport" / "Lifecycle.lean"
    if not lifecycle_path.is_file():
        return ["4(d) MissingFeaturesSpec: `LeanVirtio/Spec/Features.lean` does not exist"], {}

    spec_corpus = strip_lean_comments_and_strings(lifecycle_path.read_text(encoding="utf-8"))
    proof_rels = _transport_proof_rel_paths(lean_root)
    proof_corpus = "\n".join(
        strip_lean_comments_and_strings((src_root / r).read_text(encoding="utf-8"))
        for r in proof_rels
        if (src_root / r).is_file()
    )

    missing_concepts: List[str] = []
    polarity_gaps: List[str] = []

    for oasis_name, bit_idx, aliases in OASIS_RESERVED_FEATURE_CONCEPTS:
        camel = aliases[0]
        const_names = (oasis_name, f"FEAT_{aliases[1]}")
        modeled = any(_word_occurrences(c, spec_corpus) > 0 for c in const_names) or any(
            _word_occurrences(a, spec_corpus) > 0 for a in aliases
        )
        if not modeled:
            missing_concepts.append(f"{oasis_name}({bit_idx})")
            errors.append(
                f"4(d) MissingReservedFeatureBit: `{oasis_name}` (bit {bit_idx}) not found in `Transport/Lifecycle.lean`"
            )
            continue

        # True polarity check in `Transport/Proofs/**`
        has_true = any(
            re.search(rf"\bfeatureBit\s+{re.escape(cn)}\b", proof_corpus)
            or re.search(rf"1\s*<<<\s*{re.escape(cn)}\b", proof_corpus)
            or re.search(rf"(?:hasFeatureBit|testBit)\b[^\n]*\b{re.escape(cn)}\s*=\s*true\b", proof_corpus)
            for cn in const_names
        ) or bool(
            re.search(rf"\b{re.escape(camel)}\s*:=\s*true\b", proof_corpus)
            or re.search(rf"\.{re.escape(camel)}\s*=\s*true\b", proof_corpus)
        )

        # False polarity check in `Transport/Proofs/**`
        has_false = any(
            re.search(rf"(?:hasFeatureBit|testBit)\b[^\n]*\b{re.escape(cn)}\s*=\s*false\b", proof_corpus)
            for cn in const_names
        ) or bool(
            re.search(rf"\b{re.escape(camel)}\s*:=\s*false\b", proof_corpus)
            or re.search(rf"\.{re.escape(camel)}\s*=\s*false\b", proof_corpus)
            or re.search(rf"!\s*(?:[A-Za-z0-9_.']+\.)?{re.escape(camel)}\b", proof_corpus)
        )

        if not has_true:
            polarity_gaps.append(f"{oasis_name}:true")
            errors.append(
                f"4(d) FeaturePolarityGap: reserved feature `{oasis_name}` (bit {bit_idx}) is never "
                f"tested with `true` polarity in `Transport/Proofs/`"
            )
        if not has_false:
            polarity_gaps.append(f"{oasis_name}:false")
            errors.append(
                f"4(d) FeaturePolarityGap: reserved feature `{oasis_name}` (bit {bit_idx}) is never "
                f"tested with `false` polarity in `Transport/Proofs/`"
            )

    bit_consts = sorted(set(re.findall(r"\b((?:VIRTIO_F|FEAT)_[A-Z0-9_]+)\b", spec_corpus)))
    return errors, {
        "feature_bit_constants": bit_consts,
        "missing_reserved_concepts": missing_concepts,
        "polarity_gaps": polarity_gaps,
    }


def _load_external_module(mod_name: str, file_path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(mod_name, str(file_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not load module {mod_name} from {file_path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = module
    spec.loader.exec_module(module)
    return module


def check_split_and_snapshot_compat(lean_root: Path) -> Tuple[List[str], Dict[str, Any]]:
    """Family 4(e): Verify Apache 2.0 headers, Lean 4 `module` syntax, and
    top-level import structure across `LeanVirtio/Transport` and `Oracle/Transport`."""
    errors: List[str] = []
    checks_run: List[str] = []

    # Verify every `.lean` file in `LeanVirtio/Transport/**` & `Oracle/Transport/**` has
    # Apache 2.0 `Copyright 2026 Google LLC` header, Lean 4 `module` declaration, and at least
    # one `(public|meta)? import ...` line required by the Lean 4 `module` system.
    src_root = _spec_src_root(lean_root)
    if _uses_new_transport_layout(lean_root):
        candidate_dirs = [
            src_root / "LeanVirtio" / "Spec" / "Lifecycle",
            src_root / "LeanVirtio" / "Spec" / "Transport",
            src_root / "LeanVirtio" / "Proofs" / "Transport",
            src_root / "LeanVirtio" / "Oracle" / "Transport",
        ]
        candidate_files: List[Path] = [
            p for p in (
                src_root / "LeanVirtio" / "Spec" / "Features.lean",
                src_root / "LeanVirtio" / "Spec" / "Transport.lean",
                src_root / "LeanVirtio" / "Proofs" / "Lifecycle.lean",
                src_root / "LeanVirtio" / "Proofs" / "Transport.lean",
                src_root / "LeanVirtio" / "Proofs" / "Witnesses" / "Transport.lean",
            ) if p.is_file()
        ]
    else:
        candidate_dirs = [src_root / "LeanVirtio" / "Transport", src_root / "Oracle" / "Transport"]
        candidate_files = []
        if (src_root / "LeanVirtio" / "Transport.lean").is_file():
            candidate_files.append(src_root / "LeanVirtio" / "Transport.lean")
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
    with tempfile.TemporaryDirectory(prefix="lv_transport_export_") as tmp:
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


def audit_transport_hygiene(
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
    errs_d, meta_d = check_feature_polarity_coverage(lean_root)
    errs_e, meta_e = check_split_and_snapshot_compat(lean_root) if check_repo_gates else ([], {"compat_checks_run": []})

    all_errors = errs_a + errs_b + errs_c + errs_d + errs_e
    return {
        "clean": len(all_errors) == 0,
        "error_count": len(all_errors),
        "errors": all_errors,
        "kernel_export_loaded": export_data is not None,
        "dead_helper_audit": meta_a,
        "wildcard_audit": meta_b,
        "witness_and_vacuity_audit": meta_c,
        "feature_polarity_audit": meta_d,
        "split_and_snapshot_compat": meta_e,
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


def validate_all_mutants_apply(
    lean_root: Path = LEAN_VIRTIO_DIR,
    mutants: Sequence[TransportMutant] = MUTANTS,
) -> int:
    """Verify syntactically in memory that every registered mutant applies cleanly to `LeanVirtio/Transport/*.lean`."""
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
            if not ed.rel_path.startswith(("LeanVirtio/Spec/Transport/", "LeanVirtio/Spec/Lifecycle/", "LeanVirtio/Spec/Features.lean", "LeanVirtio/Transport/")) or "/Proofs/" in ed.rel_path:
                raise RuntimeError(
                    f"{m.mutant_id}: mutant edit must target a Transport spec module, got {ed.rel_path!r}"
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
    """In an isolated `/tmp` copy ONLY (when `LeanVirtio.Transport` had an inline theorem fail),
    relax `warningAsError` and stub only inline `theorem` bodies in touched spec files so
    `lean_virtio_oracle` compiles native code."""
    now = time.time() + 10.0
    src_dst = _spec_src_root(dst)
    tdir = src_dst / TRANSPORT_REL_DIR
    all_spec_rels = (
        [p.relative_to(src_dst).as_posix() for p in sorted(tdir.glob("*.lean")) if p.name != "Proofs.lean"]
        if tdir.is_dir()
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


def build_single_violation_transport_scenarios() -> List[Tuple[str, str]]:
    """Surgical 1-to-1 single-violation & boundary scenarios paired with `M01`..`M24`
    across all 6 Transport opcodes and BridgedRuntime to guarantee zero multi-violation
    scenario masking on `lean_virtio_oracle`."""
    return [
        # TRANSPORT_LIFECYCLE (M01..M04)
        ("sv_m01_status_clear_bit", "TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1;WS:3;WS:1"),
        ("sv_m02_forge_needs_reset", "TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1;WS:65"),
        ("sv_m03_after_failed", "TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1;WS:129;WS:131"),
        (
            "sv_m04_post_lock_feat",
            "TRANSPORT_LIFECYCLE|pci|0x500000000|WS:1;WS:3;WF:1:1;WS:11;WF:1:5",
        ),
        # TRANSPORT_FEATURE_NEGOTIATE (M05..M08)
        ("sv_m05_feat_no_v1", "TRANSPORT_FEATURE_NEGOTIATE|pci|1|-|0x0|0x0"),
        ("sv_m06_sriov_no_cap", "TRANSPORT_FEATURE_NEGOTIATE|pci|0|-|0x2100000000|0x2100000000"),
        ("sv_m07_mmio_pci_only", "TRANSPORT_FEATURE_NEGOTIATE|mmio|1|-|0x20100000000|0x20100000000"),
        ("sv_m08_feat_dep_viol", "TRANSPORT_FEATURE_NEGOTIATE|pci|1|0:1|0x100000003|0x100000001"),
        # TRANSPORT_NOTIFY_DECODE (M09..M11)
        ("sv_m09_notif_cfg_data", "TRANSPORT_NOTIFY_DECODE|pci|0|1|0|1|0x135|2|0x135"),
        ("sv_m10_packed_notify_mask", "TRANSPORT_NOTIFY_DECODE|pci|1|0|1|2|0|4|0x80130002"),
        ("sv_m11_mmio_notif_cfg", "TRANSPORT_NOTIFY_DECODE|mmio|0|1|0|0|0|4|0"),
        # TRANSPORT_CONFIG_TRACE (M12..M14)
        ("sv_m12_cfg_gen_bump", "TRANSPORT_CONFIG_TRACE|pci|0100000002000000|UC:0:03000000;R:0:4;GEN"),
        (
            "sv_m13_cfg_torn_snap",
            "TRANSPORT_CONFIG_TRACE|mmio|0100000002000000|SNAP64:0:1:2=0@0a0000000b000000",
        ),
        ("sv_m14_cfg_pci_wrap", "TRANSPORT_CONFIG_TRACE|pci|01000000|BUMP:256;GEN"),
        # TRANSPORT_PCI_TRACE (M15..M19)
        (
            "sv_m15_pci_qenable_zero",
            "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x1C:2:0",
        ),
        (
            "sv_m16_pci_post_en_addr",
            "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x20:4:0x4000",
        ),
        (
            "sv_m17_pci_bad_layout",
            "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x10000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1004;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1",
        ),
        (
            "sv_m18_pci_admin_unneg",
            "TRANSPORT_PCI_TRACE|0x20100000000|16,16|0,0x1000000|0|0|RC:0x3C:2|0:2:1:0",
        ),
        (
            "sv_m19_pci_isr_clear",
            "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;"
            "WC:0x14:1:15;SU:0;ISR;ISR",
        ),
        # TRANSPORT_MMIO_TRACE (M20..M22)
        (
            "sv_m20_mmio_status_trunc",
            "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:0x100",
        ),
        (
            "sv_m21_mmio_dev0_write",
            "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|W:0x70:4:1|0",
        ),
        (
            "sv_m22_mmio_shm_sentinel",
            "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|W:0xAC:4:1;R:0xB0:4|1@0x200000000,0x1000",
        ),
        # BridgedRuntime via PCI & MMIO Oracle Opcodes (M23..M24)
        (
            "sv_m23_bridged_raw_reset",
            "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;"
            "WC:0x14:1:15;BS:0:R",
        ),
        (
            "sv_m24_bridged_mmio_fault",
            "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;"
            "W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;"
            "W:0x70:4:15;BS:0:K:99",
        ),
        # OASIS VIRTIO 1.4 CS01 §3.4 Device Suspend/Resume Oracle Opcodes (M25..M26)
        (
            "sv_m25_suspend_unnegotiated",
            "TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1;WS:3;WF:1:1;WS:11;WS:15;WS:31",
        ),
        (
            "sv_m26_pci_suspend_defer_cfg",
            "TRANSPORT_PCI_TRACE|0x80100000000|16|0,0x1000000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;"
            "WC:0x14:1:15;WC:0x14:1:31;CS:1;UC:0:deadbeef;WC:0x14:1:31;CR:1;ISR",
        ),
        (
            "sv_m27_bridged_suspend_drain_incomplete",
            "TRANSPORT_PCI_TRACE|0x80100000000|16|0,0x1000000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;"
            "WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;"
            "WC:0x14:1:15;BS:0:P:1:0:0x5000:64:2;WC:0x14:1:31;CS:1",
        ),
        (
            "sv_m28_suspending_defer_cfg",
            "TRANSPORT_LIFECYCLE|pci|0x80100000000|WS:1;WS:3;WF:1:0x801;WS:11;WS:15;WS:31;DC;CS:1;WS:31;CR:1",
        ),
        (
            "sv_m29_pci_suspend_selector_write",
            "TRANSPORT_PCI_TRACE|0x80100000000|16|0,0x1000000|0|0|"
            "WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;"
            "WC:0x14:1:15;WC:0x14:1:31;WC:0x16:2:0",
        ),
        (
            "sv_m30_bridged_mmio_suspend_drain_incomplete",
            "TRANSPORT_MMIO_TRACE|0x80100000000|16|0,0x1000000|"
            "W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x801;W:0x70:4:11;"
            "W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;"
            "W:0x70:4:15;BS:0:P:1:0:0x5000:64:2;W:0x70:4:31;CS:1",
        ),
    ]


def discover_transport_scenarios(
    lean_root: Path = LEAN_VIRTIO_DIR,
    extra_scenarios: Optional[Sequence[Tuple[str, str]]] = None,
) -> List[Tuple[str, str]]:
    """Collect `(scenario_name, oracle_stdin_line)` pairs across:
      1. Caller-supplied `extra_scenarios`;
      2. Built-in 1-to-1 single-violation scenarios (`build_single_violation_transport_scenarios()`)
         when `LeanVirtio/Oracle/Transport/Eval.lean` exists;
      3. `test_independent_transport_sim.py` (`build_transport_scenarios()` if exported);
      4. Static JSON transport vector suites under `tests/oracle/vectors/*transport*.json`.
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
    if (src_root / "LeanVirtio" / "Oracle" / "Transport" / "Eval.lean").is_file() or (src_root / "Oracle" / "Transport" / "Eval.lean").is_file():
        for nm, cmd in build_single_violation_transport_scenarios():
            _add(nm, cmd)

    ind_sim = lean_root / "tests" / "reference" / "test_independent_transport_sim.py"
    if ind_sim.is_file():
        try:
            mod = _load_external_module("_lv_ind_transport_sim", ind_sim)
            builder = getattr(mod, "build_transport_scenarios", None)
            if callable(builder):
                for nm, cmd in builder():
                    _add(f"ind_sim:{nm}", cmd)
        except Exception:  # noqa: BLE001
            pass

    vec_dir = lean_root / "tests" / "oracle" / "vectors"
    if not vec_dir.is_dir():
        vec_dir = src_root / "vectors"
    if vec_dir.is_dir():
        for vf in sorted(vec_dir.glob("*transport*.json")):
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
    mutant: TransportMutant,
    scenarios: Sequence[Tuple[str, str]],
    baseline_scenarios: Sequence[str],
    lean_root: Path = LEAN_VIRTIO_DIR,
    spec_target: str = "+LeanVirtio.Spec.Transport",
    proofs_target: str = "+LeanVirtio.Proofs.Transport",
    oracle_target: str = "lean_virtio_oracle",
) -> Dict[str, Any]:
    """Evaluate a single `TransportMutant` in an isolated `/tmp` copy of `lean_root`."""
    env = lean_env()
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix=f"lv_tmut_{mutant.mutant_id}_") as tmp:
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

        # Stage 1: Build Transport spec modules (`+LeanVirtio.Spec.Transport`).
        r_spec = subprocess.run(
            ["lake", "build", spec_target],
            cwd=dst,
            env=env,
            capture_output=True,
            text=True,
        )
        spec_ok = r_spec.returncode == 0

        # Stage 2: Build Transport proof suite (`+LeanVirtio.Proofs.Transport`).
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

        err_info = _classify_lean_errors(dst, combined_out)
        well_typed_mutant = len(err_info["broken_non_theorems"]) == 0
        killed_by_theorems = (not proofs_ok) and well_typed_mutant
        killed_by_consequence = (
            spec_ok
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
            if not spec_ok:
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
    mutants: Sequence[TransportMutant] = MUTANTS,
    extra_scenarios: Optional[Sequence[Tuple[str, str]]] = None,
    workers: int = 8,
    lean_root: Path = LEAN_VIRTIO_DIR,
    spec_target: str = "+LeanVirtio.Spec.Transport",
    proofs_target: str = "+LeanVirtio.Proofs.Transport",
    oracle_target: str = "lean_virtio_oracle",
) -> Dict[str, Any]:
    """Validate and execute all selected `TransportMutant`s in parallel `/tmp` sandboxes."""
    validate_all_mutants_apply(lean_root, mutants)
    by_id = get_mutants_by_id(mutants)
    selected = [by_id[mid] for mid in mutant_ids] if mutant_ids else list(mutants)

    scenarios = discover_transport_scenarios(lean_root, extra_scenarios)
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
        r["mutant_id"] for r in rows if not r["algebraically_redundant"] and not r["killed_by_theorems"]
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

    hygiene = audit_transport_hygiene(LEAN_VIRTIO_DIR)
    print(
        f"Transport hygiene audit: {'PASS' if hygiene['clean'] else 'FAIL'} "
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
        print(f"Validated {n} Transport spec mutants cleanly.")
        return 0 if hygiene["clean"] and n > 0 else 1

    mut_report = run_mutation_suite(mutant_ids=args.mutants, workers=args.workers)
    combined = {"hygiene": hygiene, "mutation": mut_report}
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(combined, indent=2) + "\n", encoding="utf-8")

    print(
        f"Transport mutation audit ({mut_report['total_mutants']} mutants: "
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
