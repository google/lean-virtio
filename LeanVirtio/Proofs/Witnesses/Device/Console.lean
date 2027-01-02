/-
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

/-
# Constructive Positive & Single-Violation Negative Witnesses for §5.3 Console Device

Provides kernel-checked (`decide`) constructive witnesses validating:
- **Positive Witnesses (`pos_console_*`)**:
  1. `pos_console_pci_single_port_rx_tx_and_reset`
  2. `pos_console_mmio_multiport_control_lifecycle_and_port1_io`
  3. `pos_console_emerg_write_pre_init_pci_and_mmio`
  4. `pos_console_config_and_control_wire_roundtrips`
  5. `pos_console_queue_index_mapping_single_and_multiport`
  6. `pos_console_features_and_factories_valid`
  7. `pos_console_directional_requests_accepted`
  8. `pos_console_single_port_driver_fallback_and_integrated_emerg_wr`
  9. `pos_console_host_control_rx_and_resize_config_sync`
  10. `pos_console_port_open_response`
- **Single-Violation Negative Witnesses (`neg_console_*`)**:
  1. `neg_console_undefined_features_and_mmio_pci_only_rejected`
  2. `neg_console_receiveq_readable_and_transmitq_writable_fault`
  3. `neg_console_multiport_duplicate_add_oob_and_missing_remove_rejected`
  4. `neg_console_port_name_nul_and_malformed_control_rejected`
  5. `neg_console_emerg_write_without_feature_or_bad_offset_rejected`
  6. `neg_console_short_control_rx_and_zero_writable_cap_fault`
  7. `neg_console_device_add_before_device_ready_rejected`
  8. `neg_console_port_options_before_port_ready_rejected`
  9. `neg_console_resize_on_non_console_port_rejected`
  10. `neg_console_zero_len_writable_on_transmitq_and_control_tx_fault`
  11. `neg_console_data_plane_closed_port_no_io`
  12. `neg_console_unneg_multiport_queue_and_pci_ro_config_rejected`
  13. `neg_console_mmio_ro_config_and_placeholder_emerg_rejected`
  14. `neg_console_zero_max_ports_and_host_control_rejected`
  15. `neg_console_port_open_response`
-/

module

public import LeanVirtio.Proofs.Device.Console.Runtime
public import LeanVirtio.Proofs.Witnesses.Device.Entropy
meta import LeanVirtio.Spec.Device.Console.Protocol
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device.Witnesses

open LeanVirtio
open LeanVirtio.Transport
open LeanVirtio.Device

/-! ## Shared Console Witness Fixtures -/

/-- PCI init sequence bringing the specified queue indices (Split, size 8) to `DRIVER_OK`. -/
@[expose] def consolePciInitActs (featLo featHi : Nat) (qIdxs : List Nat := [0, 1]) : List PciDeviceAction :=
  let pre : List PciDeviceAction :=
    [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
    , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
    , .transport (.driver (.writeCommonField .driverFeatureSelect 0))
    , .transport (.driver (.writeCommonField .driverFeature featLo))
    , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
    , .transport (.driver (.writeCommonField .driverFeature featHi))
    , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) ]
  let qSetup (q : Nat) : List PciDeviceAction :=
    let base := 0x1000 + q * 0x4000
    [ .transport (.driver (.writeCommonField .queueSelect q))
    , .transport (.driver (.writeCommonField .queueSize 8))
    , .transport (.driver (.writeCommonField .queueDesc base))
    , .transport (.driver (.writeCommonHigh .queueDesc 0x00000001))
    , .transport (.driver (.writeCommonField .queueDriver (base + 0x1000)))
    , .transport (.driver (.writeCommonHigh .queueDriver 0x00000001))
    , .transport (.driver (.writeCommonField .queueDevice (base + 0x2000)))
    , .transport (.driver (.writeCommonHigh .queueDevice 0x00000001))
    , .transport (.driver (.writeCommonField .queueEnable 1)) ]
  pre ++ (qIdxs.flatMap qSetup) ++
    [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER_OK.toNat)) ]

/-- MMIO init sequence bringing the specified queue indices (Split, size 8) to `DRIVER_OK`. -/
@[expose] def consoleMmioInitActs (featLo featHi : Nat) (qIdxs : List Nat := [0, 1]) : List MmioDeviceAction :=
  let pre : List MmioDeviceAction :=
    [ .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat))
    , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat))
    , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 0))
    , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 featLo))
    , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1))
    , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 featHi))
    , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) ]
  let qSetup (q : Nat) : List MmioDeviceAction :=
    let base := 0x1000 + q * 0x4000
    [ .transport (.driver (.writeReg (mmioOffset .queueSel) 4 q))
    , .transport (.driver (.writeReg (mmioOffset .queueSize) 4 8))
    , .transport (.driver (.writeReg (mmioOffset .queueDescLow) 4 base))
    , .transport (.driver (.writeReg (mmioOffset .queueDescHigh) 4 0x00000001))
    , .transport (.driver (.writeReg (mmioOffset .queueDriverLow) 4 (base + 0x1000)))
    , .transport (.driver (.writeReg (mmioOffset .queueDriverHigh) 4 0x00000001))
    , .transport (.driver (.writeReg (mmioOffset .queueDeviceLow) 4 (base + 0x2000)))
    , .transport (.driver (.writeReg (mmioOffset .queueDeviceHigh) 4 0x00000001))
    , .transport (.driver (.writeReg (mmioOffset .queueReady) 4 1)) ]
  pre ++ (qIdxs.flatMap qSetup) ++
    [ .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat)) ]

/-! ## Positive Witnesses (`pos_console_*`) -/

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
/-- **Positive Witness 1**: Full PCI single-port Console lifecycle (`F_SIZE | F_EMERG_WRITE`),
    reading 12-byte config (`cols=80, rows=25`), serving `receiveq(0)` (`"hi"`) + `transmitq(0)`
    (`"ok"`, `used.len = 0`), and full `Status = 0` reset. -/
@[oasis_helper] theorem pos_console_pci_single_port_rx_tx_and_reset :
    let extra := featureBit VIRTIO_CONSOLE_F_SIZE ||| featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let pciCfg := mkConsolePciConfig witnessRam 8 false 1 extra false 0 false
    let conCfg : ConsoleConfig := { multiport := false, maxNrPorts := 1, initialCols := 80, initialRows := 25, initialRxPort0 := [0x68, 0x69] }
    let mem0 : ByteMem := fun a => if a == 0x100030000 then 0x6F else if a == 0x100030001 then 0x6B else 0xEE
    let ds0 := initConsolePciState conCfg pciCfg mem0
    let (dsLive, _) := runConsolePciTrace conCfg pciCfg witnessPol ds0 (consolePciInitActs extra 1 [0, 1])
    let (_, rCols) := stepConsolePci conCfg pciCfg witnessPol dsLive (.transport (.driver (.readDeviceConfig (consoleConfigLayout.offsetOf .cols (by decide)) 2)))
    let (_, rRows) := stepConsolePci conCfg pciCfg witnessPol dsLive (.transport (.driver (.readDeviceConfig (consoleConfigLayout.offsetOf .rows (by decide)) 2)))
    let dRx : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let dTx : SplitDesc := { addr := 0x100030000, len := 2, flags := 0, next := 0 }
    let (dsRx, resRx) := stepConsolePci conCfg pciCfg witnessPol dsLive (.queue (.serveSplit 0 1 0 [(0, dRx)] [] 0 0))
    let (dsTx, resTx) := stepConsolePci conCfg pciCfg witnessPol dsRx (.queue (.serveSplit 1 1 0 [(0, dTx)] [] 0 0))
    let (dsRst, _) := stepConsolePci conCfg pciCfg witnessPol dsTx (.transport (.driver (.writeCommonField .deviceStatus 0)))
    consoleProfile.pciConfigValid pciCfg = true ∧
    rCols = .transportStep (.readOk 80 dsLive.bridged.transport) none ∧
    rRows = .transportStep (.readOk 25 dsLive.bridged.transport) none ∧
    resRx = .queueStep (.servedSplit { id := 0, len := 2 } 2 true) ∧
    dsRx.mem 0x100020000 = 0x68 ∧
    dsRx.mem 0x100020001 = 0x69 ∧
    dsRx.mem 0x100020002 = 0xEE ∧
    resTx = .queueStep (.servedSplit { id := 0, len := 0 } 0 true) ∧
    dsTx.devState.txBytesConsumed = 2 ∧
    dsRst.bridged.transport.status = 0 ∧
    dsRst.devState = initConsoleState conCfg := by
  decide +kernel

set_option maxRecDepth 2000 in
/-- **Positive Witness 2**: Full MMIO multiport Console lifecycle (`maxNrPorts = 2`, 6 queues)
    following strict OASIS §5.3.5 item 3 / §5.3.6.2 handshake order:
    `DEVICE_READY(1)` on `control_tx (3)` → `DEVICE_ADD(1)` delivered over `control_rx (2)` →
    driver `PORT_READY(1, true)` → `CONSOLE_PORT(1, true)` delivered over `control_rx (2)` →
    `RESIZE`, `PORT_NAME`, device and driver `PORT_OPEN(1, true)`, then port 1 data RX and TX. -/
@[oasis_helper] theorem pos_console_mmio_multiport_control_lifecycle_and_port1_io :
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 true 2 0 0x1234
    let conCfg : ConsoleConfig := { multiport := true, maxNrPorts := 2 }
    let devReadyBytes := encodeConsoleControlMsg (.deviceReady true)
    let mem0 : ByteMem := fun a =>
      if 0x100040000 ≤ a && a < 0x100040008 then devReadyBytes.getD (a - 0x100040000) 0
      else if a == 0x100070000 then 0x58
      else 0xEE
    let ds0 := initConsoleMmioState conCfg mmioCfg mem0
    let (dsLive, _) := runConsoleMmioTrace conCfg mmioCfg witnessPol ds0
      (consoleMmioInitActs (featureBit VIRTIO_CONSOLE_F_MULTIPORT) 1 [2, 3])
    let dCtrlTx0 : SplitDesc := { addr := 0x100040000, len := 8, flags := 0, next := 0 }
    let (dsReady, rReady) := stepConsoleMmio conCfg mmioCfg witnessPol dsLive
      (.queue (.serveSplit CONSOLE_CONTROL_TXQ 1 0 [(0, dCtrlTx0)] [] 0 0))
    let (dsEmitAdd, rEmitAdd) := stepConsoleMmioHost mmioCfg dsReady (.emitControl (.deviceAdd 1))
    let dCtrlRx : SplitDesc := { addr := 0x100050000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (dsCrx1, rCrx1) := stepConsoleMmio conCfg mmioCfg witnessPol dsEmitAdd
      (.queue (.serveSplit CONSOLE_CONTROL_RXQ 1 0 [(0, dCtrlRx)] [] 0 0))
    let stPr := (applyConsoleDriverControl dsCrx1.devState (.portReady 1 true)).getD dsCrx1.devState
    let dsPr : ConsoleMmioState := { dsCrx1 with devState := stPr }
    let (ds2, _) := stepConsoleMmioHost mmioCfg dsPr (.emitControl (.consolePort 1 true))
    let (dsCrx2, rCrx2) := stepConsoleMmio conCfg mmioCfg witnessPol ds2
      (.queue (.serveSplit CONSOLE_CONTROL_RXQ 2 0 [(0, dCtrlRx)] [] 0 0))
    let (ds3, _) := stepConsoleMmioHost mmioCfg dsCrx2 (.emitControl (.resize 1 120 40))
    let (ds4, _) := stepConsoleMmioHost mmioCfg ds3 (.emitControl (.portName 1 [0x74, 0x74, 0x79, 0x31]))
    let (ds5, _) := stepConsoleMmioHost mmioCfg ds4 (.emitControl (.portOpen 1 true))
    let (ds6, rRxIn) := stepConsoleMmioHost mmioCfg ds5 (.enqueueRx 1 [0x41, 0x42])
    let stPo := (applyConsoleDriverControl ds6.devState (.portOpen 1 true)).getD ds6.devState
    let rxOut := execDeviceProtocolChain (consoleProtocol conCfg) stPo sentinelMem (consoleReceiveqIdx 1)
      [] [GuestRange.mk 0x100060000 4]
    let txOut := execDeviceProtocolChain (consoleProtocol conCfg) stPo mem0 (consoleTransmitqIdx 1)
      [GuestRange.mk 0x100070000 1] []
    consoleMmioConfigValid conCfg mmioCfg = true ∧
    rReady = .queueStep (.servedSplit { id := 0, len := 0 } 0 true) ∧
    dsReady.devState.driverDeviceReady = true ∧
    rEmitAdd = .controlEmitted false ∧
    rRxIn = .rxEnqueued ∧
    rCrx1 = .queueStep (.servedSplit { id := 0, len := 8 } 8 true) ∧
    rCrx2 = .queueStep (.servedSplit { id := 0, len := 8 } 8 true) ∧
    readByteStream dsCrx2.mem [GuestRange.mk 0x100050000 8] = encodeConsoleControlMsg (.consolePort 1 true) ∧
    (match lookupConsolePort stPo.ports 1 with
     | some p1 => p1.cols == 120 && p1.rows == 40 && p1.name == [0x74, 0x74, 0x79, 0x31]
     | none => false) = true ∧
    (match rxOut with
     | .completed _ m 2 => m 0x100060000 == 0x41 && m 0x100060001 == 0x42 && m 0x100060002 == 0xEE
     | _ => false) = true ∧
    (match txOut with
     | .completed stT _ 0 => stT.txBytesConsumed == stPo.txBytesConsumed + 1
     | _ => false) = true := by
  repeat' first | apply And.intro | rfl

/-- **Positive Witness 3 (`AMB-CON-02`)**: Emergency write works on unconfigured (`status = 0`)
    PCI and MMIO Console devices when `VIRTIO_CONSOLE_F_EMERG_WRITE` is offered, logging the lower byte. -/
@[oasis_helper] theorem pos_console_emerg_write_pre_init_pci_and_mmio :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let pciCfg := mkConsolePciConfig witnessRam 8 false 1 extra false 0 false
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 false 1 extra 0
    let conCfg : ConsoleConfig := {}
    let p0 := initConsolePciState conCfg pciCfg sentinelMem
    let m0 := initConsoleMmioState conCfg mmioCfg sentinelMem
    let (p1, rp) := stepConsolePciEmergWrite pciCfg p0 (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041
    let (m1, rm) := stepConsoleMmioEmergWrite mmioCfg m0 (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x0000005A
    p0.bridged.transport.status = 0 ∧
    rp = .written 0x41 ∧
    p1.devState.emergLog = [0x41] ∧
    p1.mem 0x100020000 = 0xEE ∧
    m0.bridged.transport.status = 0 ∧
    rm = .written 0x5A ∧
    m1.devState.emergLog = [0x5A] ∧
    m1.mem 0x100020000 = 0xEE := by
  decide

/-- **Positive Witness 4**: 12-byte config space & all 8 control message types roundtrip cleanly. -/
@[oasis_helper] theorem pos_console_config_and_control_wire_roundtrips :
    let cfg : ConsoleConfigSpace := { cols := 132, rows := 43, maxNrPorts := 4, emergWr := 0x41 }
    let msgs : List ConsoleControlMsg :=
      [ .deviceReady true, .deviceAdd 2, .deviceRemove 2, .portReady 2 true,
        .consolePort 2 true, .resize 2 100 30, .portOpen 2 true, .portName 2 [0x63, 0x6F, 0x6E] ]
    (encodeConsoleConfig cfg).length = 12 ∧
    decodeConsoleConfig? (encodeConsoleConfig cfg) = some cfg ∧
    msgs.all (fun m => decodeConsoleControlMsg? (encodeConsoleControlMsg m) == some m) = true ∧
    ConsoleControlEvent.isDriverToDevice .deviceReady = true ∧
    ConsoleControlEvent.isDeviceToDriver .deviceAdd = true ∧
    ConsoleControlEvent.isDriverToDevice .portOpen = true ∧
    ConsoleControlEvent.isDeviceToDriver .portOpen = true := by
  decide

/-- **Positive Witness 5**: §5.3.2 virtqueue index mapping for single-port and multiport (`maxNrPorts = 3`). -/
@[oasis_helper] theorem pos_console_queue_index_mapping_single_and_multiport :
    consoleNumQueues false 1 = 2 ∧
    consoleNumQueues true 1 = 4 ∧
    consoleNumQueues true 3 = 8 ∧
    consoleReceiveqIdx 0 = 0 ∧ consoleTransmitqIdx 0 = 1 ∧
    CONSOLE_CONTROL_RXQ = 2 ∧ CONSOLE_CONTROL_TXQ = 3 ∧
    consoleReceiveqIdx 1 = 4 ∧ consoleTransmitqIdx 1 = 5 ∧
    consoleReceiveqIdx 2 = 6 ∧ consoleTransmitqIdx 2 = 7 ∧
    consoleQueueRole 4 = .receiveq 1 ∧ consoleQueueRole 7 = .transmitq 2 := by
  decide

/-- **Positive Witness 6**: PCI & MMIO Console factories and feature validators accept all 3 §5.3.3 features. -/
@[oasis_helper] theorem pos_console_features_and_factories_valid :
    let allCon := featureBit VIRTIO_F_VERSION_1 ||| consoleDefinedFeaturesMask
    consoleOfferedFeaturesCheck .pci allCon true = true ∧
    consoleOfferedFeaturesCheck .mmio allCon false = true ∧
    consoleAcceptedFeaturesCheck .pci allCon allCon true = true ∧
    consoleProfile.pciConfigValid (mkConsolePciConfig witnessRam 16 true 4 consoleDefinedFeaturesMask false 0 false) = true ∧
    consoleProfile.mmioConfigValid (mkConsoleMmioConfig witnessRam 16 true 4 consoleDefinedFeaturesMask 0) = true := by
  decide

/-- **Positive Witness 7 (§5.3.6.1)**: A readable-only `transmitq` chain and a writable-only
    `receiveq` chain both satisfy their strict directional request checks. -/
@[oasis_helper] theorem pos_console_directional_requests_accepted :
    let rBuf := [GuestRange.mk 0x100030000 2]
    let wBuf := [GuestRange.mk 0x100020000 4]
    consoleReceiveqRequestCheck ConsolePolicy.oasisStrict [] wBuf = true ∧
    consoleTransmitqRequestCheck ConsolePolicy.oasisStrict rBuf [] = true := by
  decide

/-! ## Single-Violation Negative Witnesses (`neg_console_*`) -/

/-- **Negative Witness 1**: Undefined device-specific feature bits (`3`, `23`, `50`, `127`) and
    PCI-only features on MMIO are rejected by Console feature checks (§2.2, §5.3.3, §6). -/
@[oasis_helper] theorem neg_console_undefined_features_and_mmio_pci_only_rejected :
    let v1 := featureBit VIRTIO_F_VERSION_1
    consoleOfferedFeaturesCheck .pci (v1 ||| featureBit 3) true = false ∧
    consoleOfferedFeaturesCheck .pci (v1 ||| featureBit 23) true = false ∧
    consoleOfferedFeaturesCheck .pci (v1 ||| featureBit 50) true = false ∧
    consoleOfferedFeaturesCheck .pci (v1 ||| featureBit 127) true = false ∧
    consoleOfferedFeaturesCheck .mmio (v1 ||| featureBit VIRTIO_F_SR_IOV) false = false ∧
    consoleOfferedFeaturesCheck .mmio (v1 ||| featureBit VIRTIO_F_ADMIN_VQ) false = false := by
  decide

/-- An undefined Console feature is rejected even when offered by the device. -/
private theorem neg_console_accepts_undefined_feature_rejected :
    let offered := featureBit VIRTIO_F_VERSION_1 ||| featureBit 3
    consoleAcceptedFeaturesCheck .pci offered offered true = false := by
  decide

/-- **Negative Witness 2 (§5.3.6.1)**: Readable buffer on `receiveq(0)` and writable buffer on
    `transmitq(0)` both fault without mutating guest RAM. -/
@[oasis_helper] theorem neg_console_receiveq_readable_and_transmitq_writable_fault :
    let cfg : ConsoleConfig := { multiport := false, maxNrPorts := 1, initialRxPort0 := [0x41] }
    let st0 := initConsoleState cfg
    let rBuf := [GuestRange.mk 0x100020000 4]
    let wBuf := [GuestRange.mk 0x100021000 4]
    let outRx := execDeviceProtocolChain (consoleProtocol cfg) st0 sentinelMem CONSOLE_PORT0_RXQ rBuf wBuf
    let outTx := execDeviceProtocolChain (consoleProtocol cfg) st0 sentinelMem CONSOLE_PORT0_TXQ rBuf wBuf
    consoleReceiveqRequestCheck ConsolePolicy.oasisStrict rBuf wBuf = false ∧
    consoleTransmitqRequestCheck ConsolePolicy.oasisStrict rBuf wBuf = false ∧
    (match outRx with | .faulted _ m (.forbiddenReadableBuffers 4) => m 0x100021000 == 0xEE | _ => false) = true ∧
    (match outTx with | .faulted _ m (.forbiddenWritableBuffers 4) => m 0x100021000 == 0xEE | _ => false) = true := by
  decide

/-- **Negative Witness 3 (§5.3.6.2.1)**: Duplicate `DEVICE_ADD`, out-of-bounds `DEVICE_ADD` (`≥ max_nr_ports`),
    and `DEVICE_REMOVE` on a non-existent port are all rejected. -/
@[oasis_helper] theorem neg_console_multiport_duplicate_add_oob_and_missing_remove_rejected :
    let stInit := initConsoleState { multiport := true, maxNrPorts := 2 }
    let st0 := (applyConsoleDriverControl stInit (.deviceReady true)).getD stInit
    let st1 := (emitConsoleDeviceControl st0 (.deviceAdd 0)).getD st0
    emitConsoleDeviceControl st0 (.deviceAdd 2) = none ∧
    emitConsoleDeviceControl st1 (.deviceAdd 0) = none ∧
    emitConsoleDeviceControl st1 (.deviceRemove 1) = none ∧
    emitConsoleDeviceControl st1 (.deviceReady true) = none ∧
    applyConsoleDriverControl st1 (.deviceAdd 1) = none := by
  decide

/-- **Negative Witness 4 (§5.3.6.2)**: `PORT_NAME` containing NUL (`0x00`) (both wire decode and
    device emission), unknown event `8`, truncated 7-byte header, and truncated `RESIZE` (2 payload bytes)
    are all rejected. -/
@[oasis_helper] theorem neg_console_port_name_nul_and_malformed_control_rejected :
    let stInit := initConsoleState { multiport := true, maxNrPorts := 2 }
    let stDrv := (applyConsoleDriverControl stInit (.deviceReady true)).getD stInit
    let stAdd := (emitConsoleDeviceControl stDrv (.deviceAdd 0)).getD stDrv
    let stPr := (applyConsoleDriverControl stAdd (.portReady 0 true)).getD stAdd
    let badName := encodeConsoleControlMsg (.portName 0 [0x61, 0x00, 0x62])
    let badEv := encodeConsoleControlHeader { id := 0, event := 8, value := 0 }
    let shortResize := encodeConsoleControlHeader { id := 0, event := VIRTIO_CONSOLE_RESIZE, value := 0 } ++ [0x50, 0x00]
    let badBool := encodeConsoleControlHeader { id := 0, event := VIRTIO_CONSOLE_PORT_OPEN, value := 2 }
    emitConsoleDeviceControl stPr (.portName 0 [0x61, 0x00, 0x62]) = none ∧
    decodeConsoleControlMsg? badName = none ∧
    decodeConsoleControlMsg? badEv = none ∧
    decodeConsoleControlMsg? [0, 0, 0, 0, 0, 0, 0] = none ∧
    decodeConsoleControlMsg? shortResize = none ∧
    decodeConsoleControlMsg? badBool = none ∧
    decodeConsoleConfig? [0, 0, 0, 0] = none := by
  decide

/-- **Negative Witness 5 (`AMB-CON-02`)**: Emergency write without `VIRTIO_CONSOLE_F_EMERG_WRITE`
    or at an invalid offset/width is rejected on both PCI and MMIO without mutating `emergLog`. -/
@[oasis_helper] theorem neg_console_emerg_write_without_feature_or_bad_offset_rejected :
    let pciNoEmerg := mkConsolePciConfig witnessRam 8 false 1 0 false 0 false
    let pciEmerg := mkConsolePciConfig witnessRam 8 false 1 (featureBit VIRTIO_CONSOLE_F_EMERG_WRITE) false 0 false
    let mmioNoEmerg := mkConsoleMmioConfig witnessRam 8 false 1 0 0
    let conCfg : ConsoleConfig := {}
    let p0 := initConsolePciState conCfg pciNoEmerg sentinelMem
    let p1 := initConsolePciState conCfg pciEmerg sentinelMem
    let m0 := initConsoleMmioState conCfg mmioNoEmerg sentinelMem
    (stepConsolePciEmergWrite pciNoEmerg p0 (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x41).2 = .rejectedFeatureNotOffered ∧
    (stepConsoleMmioEmergWrite mmioNoEmerg m0 (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x41).2 = .rejectedFeatureNotOffered ∧
    (stepConsolePciEmergWrite pciEmerg p1 (consoleConfigLayout.offsetOf .cols (by decide)) 4 0x41).2 = .rejectedBadAccess 0 4 ∧
    (stepConsolePciEmergWrite pciEmerg p1 (consoleConfigLayout.offsetOf .emergWr (by decide)) 1 0x41).2 = .rejectedBadAccess (consoleConfigLayout.offsetOf .emergWr (by decide)) 1 ∧
    (stepConsolePciEmergWrite pciEmerg p1 (consoleConfigLayout.offsetOf .emergWr (by decide)) 2 0x41).2 = .rejectedBadAccess (consoleConfigLayout.offsetOf .emergWr (by decide)) 2 := by
  decide

/-- **Negative Witness 6 (`AMB-CON-04`, `AMB-CON-05`)**: Zero-writable-capacity `receiveq`
    and short `control_rx` buffer (< 8B pending message) both fault without dropping messages. -/
@[oasis_helper] theorem neg_console_short_control_rx_and_zero_writable_cap_fault :
    let cfg : ConsoleConfig := { multiport := true, maxNrPorts := 2 }
    let stInit := initConsoleState cfg
    let st0 := (applyConsoleDriverControl stInit (.deviceReady true)).getD stInit
    let st1 := (emitConsoleDeviceControl st0 (.deviceAdd 0)).getD st0
    let outZero := execDeviceProtocolChain (consoleProtocol cfg) st1 sentinelMem CONSOLE_PORT0_RXQ [] [GuestRange.mk 0x100020000 0]
    let outShort := execDeviceProtocolChain (consoleProtocol cfg) st1 sentinelMem CONSOLE_CONTROL_RXQ [] [GuestRange.mk 0x100020000 4]
    (match outZero with | .faulted _ _ .zeroWritableCapacity => true | _ => false) = true ∧
    (match outShort with | .faulted st' _ (.invalidControlMessage 1) => st'.pendingControlRx.length == 1 | _ => false) = true := by
  decide

/-- **Negative Witness 7 (§5.3.5 Item 3, `AMB-CON-06`)**: `DEVICE_ADD`, `DEVICE_REMOVE`,
    `PORT_READY`, and `PORT_OPEN` are all rejected before the driver sends `DEVICE_READY(1)`,
    and `DEVICE_READY(1)` is rejected when `VIRTIO_CONSOLE_F_MULTIPORT` is not negotiated. -/
@[oasis_helper] theorem neg_console_device_add_before_device_ready_rejected :
    let stMp := initConsoleState { multiport := true, maxNrPorts := 2 }
    let stSingle := initConsoleState { multiport := false, maxNrPorts := 1 }
    emitConsoleDeviceControl stMp (.deviceAdd 0) = none ∧
    emitConsoleDeviceControl stMp (.deviceRemove 0) = none ∧
    applyConsoleDriverControl stMp (.portReady 0 true) = none ∧
    applyConsoleDriverControl stMp (.portOpen 0 true) = none ∧
    applyConsoleDriverControl stSingle (.deviceReady true) = none := by
  decide

/-- **Negative Witness 8 (§5.3.5 Item 3, §5.3.6.2, `AMB-CON-06`)**: After `DEVICE_READY(1)` and
    `DEVICE_ADD(0)`, emitting `PORT_NAME`, `CONSOLE_PORT`, `RESIZE`, or `PORT_OPEN` (or driver
    `PORT_OPEN`) before the driver sends `PORT_READY(0, 1)` is rejected (`= none`). -/
@[oasis_helper] theorem neg_console_port_options_before_port_ready_rejected :
    let stInit := initConsoleState { multiport := true, maxNrPorts := 2 }
    let stDrvReady := (applyConsoleDriverControl stInit (.deviceReady true)).getD stInit
    let stAdded := (emitConsoleDeviceControl stDrvReady (.deviceAdd 0)).getD stDrvReady
    emitConsoleDeviceControl stAdded (.portName 0 [0x74, 0x74, 0x79, 0x30]) = none ∧
    emitConsoleDeviceControl stAdded (.consolePort 0 true) = none ∧
    emitConsoleDeviceControl stAdded (.resize 0 80 25) = none ∧
    emitConsoleDeviceControl stAdded (.portOpen 0 true) = none ∧
    applyConsoleDriverControl stAdded (.portOpen 0 true) = none := by
  decide

/-- **Negative Witness 9 (§5.3.6.2)**: `VIRTIO_CONSOLE_RESIZE` is rejected on a driver-ready
    generic (non-console) port until `VIRTIO_CONSOLE_CONSOLE_PORT(id, 1)` marks `isConsole = true`. -/
@[oasis_helper] theorem neg_console_resize_on_non_console_port_rejected :
    let stInit := initConsoleState { multiport := true, maxNrPorts := 2 }
    let stDrvReady := (applyConsoleDriverControl stInit (.deviceReady true)).getD stInit
    let stAdded := (emitConsoleDeviceControl stDrvReady (.deviceAdd 0)).getD stDrvReady
    let stPortReady := (applyConsoleDriverControl stAdded (.portReady 0 true)).getD stAdded
    emitConsoleDeviceControl stPortReady (.resize 0 120 40) = none := by
  decide

/-- **Negative Witness 10 (§5.3.6.1, `AMB-CON-03`)**: Zero-length device-writable descriptors
    on `transmitq(0)` and `control_tx` fault with `.forbiddenWritableBuffers 0` under strict policy. -/
@[oasis_helper] theorem neg_console_zero_len_writable_on_transmitq_and_control_tx_fault :
    let cfg : ConsoleConfig := { multiport := true, maxNrPorts := 2 }
    let st0 := initConsoleState cfg
    let zBuf := [GuestRange.mk 0x100021000 0]
    let outTx := execDeviceProtocolChain (consoleProtocol cfg) st0 sentinelMem CONSOLE_PORT0_TXQ [] zBuf
    let outCtrlTx := execDeviceProtocolChain (consoleProtocol cfg) st0 sentinelMem CONSOLE_CONTROL_TXQ [] zBuf
    consoleTransmitqRequestCheck ConsolePolicy.oasisStrict [] zBuf = false ∧
    (match outTx with | .faulted _ m (.forbiddenWritableBuffers 0) => m 0x100021000 == 0xEE | _ => false) = true ∧
    (match outCtrlTx with | .faulted _ m (.forbiddenWritableBuffers 0) => m 0x100021000 == 0xEE | _ => false) = true := by
  decide

/-- **Negative Witness 11 (§5.3.6.2)**: Closed/unready multiport data queues neither drain `rxPending`
    on `receiveq` nor record `txLog` / `txBytesConsumed` on `transmitq`. -/
@[oasis_helper] theorem neg_console_data_plane_closed_port_no_io :
    let cfg : ConsoleConfig := { multiport := true, maxNrPorts := 2 }
    let stInit := initConsoleState cfg
    let stDrvReady := (applyConsoleDriverControl stInit (.deviceReady true)).getD stInit
    let stAdded := (emitConsoleDeviceControl stDrvReady (.deviceAdd 1)).getD stDrvReady
    let stReady := (applyConsoleDriverControl stAdded (.portReady 1 true)).getD stAdded
    let stRxQ := enqueueConsoleRxBytes stReady 1 [0x41, 0x42]
    let outRx := execDeviceProtocolChain (consoleProtocol cfg) stRxQ sentinelMem (consoleReceiveqIdx 1)
      [] [GuestRange.mk 0x100020000 4]
    let outTx := execDeviceProtocolChain (consoleProtocol cfg) stRxQ sentinelMem (consoleTransmitqIdx 1)
      [GuestRange.mk 0x100030000 2] []
    (match outRx with
     | .completed st' m 0 =>
       m 0x100020000 == 0xEE &&
       (match lookupConsolePort st'.ports 1 with | some p => p.rxPending == [0x41, 0x42] | none => false)
     | _ => false) = true ∧
    (match outTx with
     | .completed st' _ 0 => st'.txBytesConsumed == 0
     | _ => false) = true := by
  decide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
/-- **Positive Witness 8 (§5.3.3, §5.3.5.1, §2.4)**:
    1. A single-port driver negotiating ONLY `VIRTIO_F_VERSION_1 | VIRTIO_CONSOLE_F_EMERG_WRITE`
       against a multiport-capable PCI Console device (`conCfg.multiport = true, maxNrPorts = 2`)
       transitions at `FEATURES_OK` to `multiport = false` with open port `0` (`initialRxPort0`
       served cleanly on `receiveq(0)`), while preserving pre-init `emergLog` bytes.
    2. Integrated `stepConsolePci` `.writeDeviceConfig` at offset `8` (`emerg_wr`) succeeds BOTH
       pre-init (`status = 0`) and post-`FEATURES_OK`, updating `emergLog` without mutating
       `configSpace`.
    3. `Status = 0` reset restores initial 12-byte `configSpace.deviceConfig` after `.deviceUpdateConfig`. -/
@[oasis_helper] theorem pos_console_single_port_driver_fallback_and_integrated_emerg_wr :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let pciCfg := mkConsolePciConfig witnessRam 8 true 2 extra false 0 false
    let conCfg : ConsoleConfig :=
      { multiport := true, maxNrPorts := 2, initialCols := 80, initialRows := 25, initialRxPort0 := [0x4F, 0x4B] }
    let ds0 := initConsolePciState conCfg pciCfg sentinelMem
    -- Pre-init integrated emerg_wr via stepConsolePci (status = 0)
    let (dsE0, rE0) := stepConsolePci conCfg pciCfg witnessPol ds0
      (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041)))
    -- Single-port driver omits VIRTIO_CONSOLE_F_MULTIPORT (only accepts F_EMERG_WRITE | F_VERSION_1)
    let (dsLive, _) := runConsolePciTrace conCfg pciCfg witnessPol dsE0
      (consolePciInitActs extra 1 [0, 1])
    -- Post-FEATURES_OK integrated emerg_wr via stepConsolePci
    let (dsE1, rE1) := stepConsolePci conCfg pciCfg witnessPol dsLive
      (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x42)))
    -- Port 0 RX succeeds in single-port fallback mode
    let dRx : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (dsRx, resRx) := stepConsolePci conCfg pciCfg witnessPol dsE1
      (.queue (.serveSplit 0 1 0 [(0, dRx)] [] 0 0))
    -- Device updates cols to 100, then Status = 0 reset restores initial cols = 80
    let (dsUpd, _) := stepConsolePci conCfg pciCfg witnessPol dsRx
      (.transport (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) [0x64, 0x00])))
    let (dsRst, _) := stepConsolePci conCfg pciCfg witnessPol dsUpd
      (.transport (.driver (.writeCommonField .deviceStatus 0)))
    rE0 = .transportStep (.ok ds0.bridged.transport) none ∧
    dsLive.devState.multiport = false ∧
    dsLive.devState.emergLog = [0x41] ∧
    rE1 = .transportStep (.ok dsLive.bridged.transport) none ∧
    dsE1.devState.emergLog = [0x41, 0x42] ∧
    resRx = .queueStep (.servedSplit { id := 0, len := 2 } 2 true) ∧
    dsRx.mem 0x100020000 = 0x4F ∧
    dsRx.mem 0x100020001 = 0x4B ∧
    dsUpd.bridged.transport.configSpace.deviceConfig != initConsoleConfigBytes conCfg ∧
    dsRst.bridged.transport.configSpace.deviceConfig = initConsoleConfigBytes conCfg := by
  decide

set_option maxRecDepth 2000 in
/-- **Negative Witness 12 (§5.3.2, §5.3.3, §5.3.4)**:
    1. A single-port driver (omitting `VIRTIO_CONSOLE_F_MULTIPORT`) on a multiport-capable PCI
       AND MMIO Console device falls back to `multiport = false`, marks queue `2` (`control_rx`)
       unavailable (`maxSize = 0`) at the transport layer (so `queue_size`/`QueueNumMax` reads `0`
       and `serveSplit 2` returns `.blockedQueueDisabled`), and preserves port 0 operation.
    2. Writing read-only `cols` (`offset = 0`) via `stepConsolePci` is rejected with
       `.readOnlyRegister 0` without mutating `configSpace`. -/
@[oasis_helper] theorem neg_console_unneg_multiport_queue_and_pci_ro_config_rejected :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let pciCfg := mkConsolePciConfig witnessRam 8 true 2 extra false 0 false
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 true 2 extra 0
    let conCfgMp : ConsoleConfig := { multiport := true, maxNrPorts := 2 }
    let ds0 := initConsolePciState conCfgMp pciCfg sentinelMem
    let (dsLive, _) := runConsolePciTrace conCfgMp pciCfg witnessPol ds0
      (consolePciInitActs extra 1 [0, 1])
    let (dsSel2, _) := stepConsolePci conCfgMp pciCfg witnessPol dsLive
      (.transport (.driver (.writeCommonField .queueSelect CONSOLE_CONTROL_RXQ)))
    let (_, rQ2Sz) := stepConsolePci conCfgMp pciCfg witnessPol dsSel2
      (.transport (.driver (.readCommonField .queueSize)))
    let dCtrlRx : SplitDesc := { addr := 0x100020000, len := 8, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (_, rQ2) := stepConsolePci conCfgMp pciCfg witnessPol dsLive
      (.queue (.serveSplit CONSOLE_CONTROL_RXQ 1 0 [(0, dCtrlRx)] [] 0 0))
    let (dsRoPci, rRoPci) := stepConsolePci conCfgMp pciCfg witnessPol dsLive
      (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .cols (by decide)) 2 120)))
    let m0 := initConsoleMmioState conCfgMp mmioCfg sentinelMem
    let (mLive, _) := runConsoleMmioTrace conCfgMp mmioCfg witnessPol m0
      (consoleMmioInitActs extra 1 [0, 1])
    let (mSel2, _) := stepConsoleMmio conCfgMp mmioCfg witnessPol mLive
      (.transport (.driver (.writeReg (mmioOffset .queueSel) 4 CONSOLE_CONTROL_RXQ)))
    let (_, rMmioQ2Max) := stepConsoleMmio conCfgMp mmioCfg witnessPol mSel2
      (.transport (.driver (.readReg (mmioOffset .queueSizeMax) 4)))
    let (_, rMmioQ2) := stepConsoleMmio conCfgMp mmioCfg witnessPol mLive
      (.queue (.serveSplit CONSOLE_CONTROL_RXQ 1 0 [(0, dCtrlRx)] [] 0 0))
    dsLive.devState.multiport = false ∧
    rQ2Sz = .transportStep (.readOk 0 dsSel2.bridged.transport) none ∧
    rQ2 = .queueStep .blockedQueueDisabled ∧
    rRoPci = .transportStep (.rejected (.readOnlyRegister (consoleConfigLayout.offsetOf .cols (by decide))) dsLive.bridged.transport) none ∧
    dsRoPci.bridged.transport.configSpace = dsLive.bridged.transport.configSpace ∧
    mLive.devState.multiport = false ∧
    rMmioQ2Max = .transportStep (.readOk 0 mSel2.bridged.transport) none ∧
    rMmioQ2 = .queueStep .blockedQueueDisabled := by
  repeat' first | apply And.intro | rfl

/-- **Negative Witness 13 (§4.2.2.2, §5.3.4, §5.3.5.1)**:
    1. Writing read-only `max_nr_ports` (`offset = 0x104`) via `stepConsoleMmio` is rejected
       with `.writeToReadOnlyRegister 0x104` without mutating `configSpace`.
    2. Placeholder MMIO slot (`deviceId = 0`) rejects BOTH `stepConsoleMmioEmergWrite`
       (`.rejectedPlaceholderDevice`) and `stepConsoleMmio` (`.placeholderDevice`). -/
@[oasis_helper] theorem neg_console_mmio_ro_config_and_placeholder_emerg_rejected :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 false 1 extra 0
    let mmioPh : MmioDeviceConfig := { mmioCfg with deviceId := MMIO_DEVICE_ID_PLACEHOLDER }
    let conCfgSp : ConsoleConfig := { multiport := false, maxNrPorts := 1 }
    let m0 := initConsoleMmioState conCfgSp mmioCfg sentinelMem
    let (mRo, rRoMmio) := stepConsoleMmio conCfgSp mmioCfg witnessPol m0
      (.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .maxNrPorts (by decide)) 4 9)))
    let mPh0 := initConsoleMmioState conCfgSp mmioPh sentinelMem
    let (_, rPhHelper) := stepConsoleMmioEmergWrite mmioPh mPh0 (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x41
    let (_, rPhStep) := stepConsoleMmio conCfgSp mmioPh witnessPol mPh0
      (.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x41)))
    rRoMmio = .transportStep (.rejected (.writeToReadOnlyRegister (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .maxNrPorts (by decide))) m0.bridged.transport) none ∧
    mRo.bridged.transport.configSpace = m0.bridged.transport.configSpace ∧
    rPhHelper = .rejectedPlaceholderDevice ∧
    rPhStep = .transportStep (.rejected .placeholderDevice mPh0.bridged.transport) none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Negative Host-Action & Config Witness 14 (§5.3.2, §5.3.4, §5.3.6.2)**:
    1. `consolePciConfigValid` and `consoleMmioConfigValid` reject `maxNrPorts = 0` and `U32_MOD`.
    2. `stepConsolePciHost` and `stepConsoleMmioHost` reject emitting `.deviceAdd 0` before
       `DEVICE_READY(1)` (`.controlRejected`). -/
@[oasis_helper] theorem neg_console_zero_max_ports_and_host_control_rejected :
    let pciCfg := mkConsolePciConfig witnessRam 8 true 1 0 false 0 false
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 true 1 0 0
    let conZero : ConsoleConfig := { multiport := true, maxNrPorts := 0 }
    let conWrap : ConsoleConfig := { multiport := true, maxNrPorts := U32_MOD }
    let conOk   : ConsoleConfig := { multiport := true, maxNrPorts := 1 }
    let p0 := initConsolePciState conOk pciCfg sentinelMem
    let m0 := initConsoleMmioState conOk mmioCfg sentinelMem
    let (_, rRejPci) := stepConsolePciHost pciCfg p0 (.emitControl (.deviceAdd 0))
    let (_, rRejMmio) := stepConsoleMmioHost mmioCfg m0 (.emitControl (.deviceAdd 0))
    consolePciConfigValid conZero pciCfg = false ∧
    consoleMmioConfigValid conZero mmioCfg = false ∧
    consolePciConfigValid conWrap pciCfg = false ∧
    consoleMmioConfigValid conWrap mmioCfg = false ∧
    rRejPci = .controlRejected ∧
    rRejMmio = .controlRejected := by
  decide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
/-- **Positive Host-Action Witness 15 (§5.3.4, §5.3.6.2)**:
    After full `DRIVER_OK` initialization negotiating `VIRTIO_CONSOLE_F_SIZE | VIRTIO_CONSOLE_F_MULTIPORT`,
    `stepConsolePciHost` and `stepConsoleMmioHost` accept `.emitControl (.resize 0 132 43)` on a ready
    console port 0, synchronizing `configSpace` `cols`/`rows`, marking `configSpace` dirty, and asserting
    config-change IRQs (`PCI_ISR_CONFIG`, `MMIO_INT_CONFIG_CHANGE`), and accept `.enqueueRx 0 [0x41]`.
    Pre-`DRIVER_OK` host control emission and unknown-port RX injection are rejected. -/
@[oasis_helper] theorem pos_console_host_control_rx_and_resize_config_sync :
    let featsLo := featureBit VIRTIO_CONSOLE_F_SIZE ||| featureBit VIRTIO_CONSOLE_F_MULTIPORT
    let pciCfg := mkConsolePciConfig witnessRam 8 true 1 (featureBit VIRTIO_CONSOLE_F_SIZE) false 0 false
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 true 1 (featureBit VIRTIO_CONSOLE_F_SIZE) 0
    let conOk : ConsoleConfig := { multiport := true, maxNrPorts := 1 }
    let p0 := initConsolePciState conOk pciCfg sentinelMem
    let (_, rPrePci) := stepConsolePciHost pciCfg p0 (.emitControl (.deviceAdd 0))
    let (pLive, _) := runConsolePciTrace conOk pciCfg witnessPol p0 (consolePciInitActs featsLo 1 [0, 1, 2, 3])
    let pReady := { pLive with devState := { pLive.devState with
      driverDeviceReady := true
      ports := [{ portId := 0, driverReady := true, isConsole := true }] } }
    let (pRes, rRes) := stepConsolePciHost pciCfg pReady (.emitControl (.resize 0 132 43))
    let (pRx, rRx) := stepConsolePciHost pciCfg pRes (.enqueueRx 0 [0x41])
    let (_, rRxBad) := stepConsolePciHost pciCfg pRes (.enqueueRx 9 [0x41])
    let m0 := initConsoleMmioState conOk mmioCfg sentinelMem
    let (mLive, _) := runConsoleMmioTrace conOk mmioCfg witnessPol m0 (consoleMmioInitActs featsLo 1 [0, 1, 2, 3])
    let mReady := { mLive with devState := { mLive.devState with
      driverDeviceReady := true
      ports := [{ portId := 0, driverReady := true, isConsole := true }] } }
    let (mRes, rMRes) := stepConsoleMmioHost mmioCfg mReady (.emitControl (.resize 0 132 43))
    consolePciConfigValid conOk pciCfg = true ∧
    consoleMmioConfigValid conOk mmioCfg = true ∧
    rPrePci = .controlRejected ∧
    rRes = .controlEmitted true ∧
    rRx = .rxEnqueued ∧
    rRxBad = .rxRejected ∧
    pRes.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .cols (by decide)) 2 = some 132 ∧
    pRes.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .rows (by decide)) 2 = some 43 ∧
    pRes.bridged.transport.configSpace.configGeneration = 0 ∧
    pRes.bridged.transport.configSpace.dirty = true ∧
    pRes.bridged.transport.isrStatus = PCI_ISR_CONFIG ∧
    pRx.devState.ports.length = 1 ∧
    rMRes = .controlEmitted true ∧
    mRes.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .cols (by decide)) 2 = some 132 ∧
    mRes.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .rows (by decide)) 2 = some 43 ∧
    mRes.bridged.transport.interruptStatus = MMIO_INT_CONFIG_CHANGE := by
  decide

/-! ## Scoped Machine-Level `emerg_wr` Distinguishing Machines & Witnesses (§5.3.5.1) -/

/-- Accepts `emerg_wr` without logging the lower byte (satisfies MUST, fails SHOULD). -/
@[expose] def stepConsolePciDropEmerg
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (act : PciDeviceAction) :
    ConsolePciState × PciDeviceStepResult :=
  match pciEmergWriteVal? pciCfg ds act with
  | some _ => (ds, .transportStep (.ok ds.bridged.transport) none)
  | none => stepConsolePci conCfg pciCfg pol ds act

/-- Rejects `emerg_wr` before `isDeviceLive` (`DRIVER_OK`) (fails MUST). -/
@[expose] def stepConsolePciRejectPreInitEmerg
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (act : PciDeviceAction) :
    ConsolePciState × PciDeviceStepResult :=
  match pciEmergWriteVal? pciCfg ds act with
  | some _ =>
    if !isDeviceLive ds.bridged.transport.status then
      (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
    else stepConsolePci conCfg pciCfg pol ds act
  | none => stepConsolePci conCfg pciCfg pol ds act

/-- Accepts `emerg_wr` without logging the lower byte (satisfies MUST, fails SHOULD). -/
@[expose] def stepConsoleMmioDropEmerg
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (act : MmioDeviceAction) :
    ConsoleMmioState × MmioDeviceStepResult :=
  match mmioEmergWriteVal? mmioCfg ds act with
  | some _ => (ds, .transportStep (.ok ds.bridged.transport) none)
  | none => stepConsoleMmio conCfg mmioCfg pol ds act

/-- Rejects `emerg_wr` before `isDeviceLive` (`DRIVER_OK`) (fails MUST). -/
@[expose] def stepConsoleMmioRejectPreInitEmerg
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (act : MmioDeviceAction) :
    ConsoleMmioState × MmioDeviceStepResult :=
  match mmioEmergWriteVal? mmioCfg ds act with
  | some _ =>
    if !isDeviceLive ds.bridged.transport.status then
      (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
    else stepConsoleMmio conCfg mmioCfg pol ds act
  | none => stepConsoleMmio conCfg mmioCfg pol ds act

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
/-- **Positive Scoped Conformance Witness (§5.3.5.1)**:
    Valid PCI and MMIO configs offering `VIRTIO_CONSOLE_F_EMERG_WRITE`, `StrictConformance`,
    and reachable 4-byte writes at `status = 0` and `DRIVER_OK`. -/
@[oasis_helper] theorem pos_console_emerg_write_strict_conformance_pci_and_mmio :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let pciCfg := mkConsolePciConfig witnessRam 8 false 1 extra false 0 false
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 false 1 extra 0
    let conCfg : ConsoleConfig := {}
    let p0 := initConsolePciState conCfg pciCfg sentinelMem
    let m0 := initConsoleMmioState conCfg mmioCfg sentinelMem
    let pAct0 : PciDeviceAction := .transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041))
    let pAct1 : PciDeviceAction := .transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x5A))
    let mAct0 : MmioDeviceAction := .transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x1234005A))
    let mAct1 : MmioDeviceAction := .transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x41))
    let (pLive, _) := runConsolePciTrace conCfg pciCfg witnessPol (stepConsolePci conCfg pciCfg witnessPol p0 pAct0).1 (consolePciInitActs extra 1 [0, 1])
    let (mLive, _) := runConsoleMmioTrace conCfg mmioCfg witnessPol (stepConsoleMmio conCfg mmioCfg witnessPol m0 mAct0).1 (consoleMmioInitActs extra 1 [0, 1])
    consolePciConfigValid conCfg pciCfg = true ∧
    consoleMmioConfigValid conCfg mmioCfg = true ∧
    ConsolePciEmergWrite.StrictConformance pciCfg (stepConsolePci conCfg pciCfg witnessPol) p0 ∧
    ConsoleMmioEmergWrite.StrictConformance mmioCfg (stepConsoleMmio conCfg mmioCfg witnessPol) m0 ∧
    p0.bridged.transport.status = 0 ∧
    pciEmergWriteVal? pciCfg p0 pAct0 = some 0x12340041 ∧
    ConsolePciEmergWrite.accepted (stepConsolePci conCfg pciCfg witnessPol p0 pAct0).2 = true ∧
    (stepConsolePci conCfg pciCfg witnessPol p0 pAct0).1.devState.emergLog = [0x41] ∧
    isDeviceLive pLive.bridged.transport.status = true ∧
    pciEmergWriteVal? pciCfg pLive pAct1 = some 0x5A ∧
    (stepConsolePci conCfg pciCfg witnessPol pLive pAct1).1.devState.emergLog = [0x41, 0x5A] ∧
    m0.bridged.transport.status = 0 ∧
    mmioEmergWriteVal? mmioCfg m0 mAct0 = some 0x1234005A ∧
    ConsoleMmioEmergWrite.accepted (stepConsoleMmio conCfg mmioCfg witnessPol m0 mAct0).2 = true ∧
    (stepConsoleMmio conCfg mmioCfg witnessPol m0 mAct0).1.devState.emergLog = [0x5A] ∧
    isDeviceLive mLive.bridged.transport.status = true ∧
    mmioEmergWriteVal? mmioCfg mLive mAct1 = some 0x41 ∧
    (stepConsoleMmio conCfg mmioCfg witnessPol mLive mAct1).1.devState.emergLog = [0x5A, 0x41] := by
  dsimp only
  have hPciValid : consolePciConfigValid {} (mkConsolePciConfig witnessRam 8 false 1 (featureBit VIRTIO_CONSOLE_F_EMERG_WRITE) false 0 false) = true := by decide
  have hMmioValid : consoleMmioConfigValid {} (mkConsoleMmioConfig witnessRam 8 false 1 (featureBit VIRTIO_CONSOLE_F_EMERG_WRITE) 0) = true := by decide
  refine ⟨hPciValid, hMmioValid,
    T_console_pci_emergWrite_strict_conformance _ _ _ _ hPciValid,
    T_console_mmio_emergWrite_strict_conformance _ _ _ _ hMmioValid,
    rfl, rfl, rfl, rfl, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **Mandatory-Only Separating Witness (PCI, §5.3.5.1)**: accept without output. -/
@[oasis_helper] theorem neg_console_emerg_write_drop_output_fails_recommended_pci :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let pciCfg := mkConsolePciConfig witnessRam 8 false 1 extra false 0 false
    let conCfg : ConsoleConfig := {}
    let p0 := initConsolePciState conCfg pciCfg sentinelMem
    let act : PciDeviceAction := .transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041))
    ConsolePciEmergWrite.MustConformance pciCfg (stepConsolePciDropEmerg conCfg pciCfg witnessPol) p0 ∧
    ¬ ConsolePciEmergWrite.ShouldConformance pciCfg (stepConsolePciDropEmerg conCfg pciCfg witnessPol) p0 ∧
    ¬ ConsolePciEmergWrite.StrictConformance pciCfg (stepConsolePciDropEmerg conCfg pciCfg witnessPol) p0 ∧
    (stepConsolePciDropEmerg conCfg pciCfg witnessPol p0 act).2 =
      (stepConsolePci conCfg pciCfg witnessPol p0 act).2 ∧
    (stepConsolePciDropEmerg conCfg pciCfg witnessPol p0 act).1.devState.emergLog = [] ∧
    (stepConsolePci conCfg pciCfg witnessPol p0 act).1.devState.emergLog = [0x41] := by
  dsimp only
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro acts
    exact consoleForallSteps_of_inv _ (fun _ => True) _ (fun _ _ _ => trivial)
      (fun ds a _ => by
        unfold ConsolePciEmergWrite.StepMust stepConsolePciDropEmerg
        cases h : pciEmergWriteVal? _ ds a <;> simp [ConsolePciEmergWrite.accepted]) _ acts trivial
  · intro hRec
    exact nomatch (show ConsoleEmergWriteShouldHold 0x12340041 [] [] from
      (hRec [.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041))]).1)
  · intro h
    exact nomatch (show ConsoleEmergWriteShouldHold 0x12340041 [] [] from
      (h.2 [.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041))]).1)

set_option maxRecDepth 2000 in
/-- **Mandatory-Only Separating Witness (MMIO, §5.3.5.1)**: accept without output. -/
@[oasis_helper] theorem neg_console_emerg_write_drop_output_fails_recommended_mmio :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 false 1 extra 0
    let conCfg : ConsoleConfig := {}
    let m0 := initConsoleMmioState conCfg mmioCfg sentinelMem
    let act : MmioDeviceAction := .transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x1234005A))
    ConsoleMmioEmergWrite.MustConformance mmioCfg (stepConsoleMmioDropEmerg conCfg mmioCfg witnessPol) m0 ∧
    ¬ ConsoleMmioEmergWrite.ShouldConformance mmioCfg (stepConsoleMmioDropEmerg conCfg mmioCfg witnessPol) m0 ∧
    ¬ ConsoleMmioEmergWrite.StrictConformance mmioCfg (stepConsoleMmioDropEmerg conCfg mmioCfg witnessPol) m0 ∧
    (stepConsoleMmioDropEmerg conCfg mmioCfg witnessPol m0 act).2 =
      (stepConsoleMmio conCfg mmioCfg witnessPol m0 act).2 ∧
    (stepConsoleMmioDropEmerg conCfg mmioCfg witnessPol m0 act).1.devState.emergLog = [] ∧
    (stepConsoleMmio conCfg mmioCfg witnessPol m0 act).1.devState.emergLog = [0x5A] := by
  dsimp only
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro acts
    exact consoleForallSteps_of_inv _ (fun _ => True) _ (fun _ _ _ => trivial)
      (fun ds a _ => by
        unfold ConsoleMmioEmergWrite.StepMust stepConsoleMmioDropEmerg
        cases h : mmioEmergWriteVal? _ ds a <;> simp [ConsoleMmioEmergWrite.accepted]) _ acts trivial
  · intro hRec
    exact nomatch (show ConsoleEmergWriteShouldHold 0x1234005A [] [] from
      (hRec [.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x1234005A))]).1)
  · intro h
    exact nomatch (show ConsoleEmergWriteShouldHold 0x1234005A [] [] from
      (h.2 [.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x1234005A))]).1)

/-- **Failing-Mandatory Separating Witness (PCI, §5.3.5.1)**: pre-init gate rejects `status = 0`. -/
@[oasis_helper] theorem neg_console_emerg_write_reject_pre_init_fails_mandatory_pci :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let pciCfg := mkConsolePciConfig witnessRam 8 false 1 extra false 0 false
    let conCfg : ConsoleConfig := {}
    let p0 := initConsolePciState conCfg pciCfg sentinelMem
    let act : PciDeviceAction := .transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041))
    ¬ ConsolePciEmergWrite.MustConformance pciCfg (stepConsolePciRejectPreInitEmerg conCfg pciCfg witnessPol) p0 ∧
    ¬ ConsolePciEmergWrite.ShouldConformance pciCfg (stepConsolePciRejectPreInitEmerg conCfg pciCfg witnessPol) p0 ∧
    ¬ ConsolePciEmergWrite.StrictConformance pciCfg (stepConsolePciRejectPreInitEmerg conCfg pciCfg witnessPol) p0 ∧
    ConsolePciEmergWrite.accepted (stepConsolePciRejectPreInitEmerg conCfg pciCfg witnessPol p0 act).2 = false ∧
    (stepConsolePciRejectPreInitEmerg conCfg pciCfg witnessPol p0 act).1.devState.emergLog = [] := by
  dsimp only
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro hMand
    exact Bool.noConfusion (hMand [.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041))]).1
  · intro hRec
    exact nomatch (show ConsoleEmergWriteShouldHold 0x12340041 [] [] from
      (hRec [.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041))]).1)
  · intro h
    exact Bool.noConfusion (h.1 [.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x12340041))]).1

set_option maxRecDepth 2000 in
/-- **Failing-Mandatory Separating Witness (MMIO, §5.3.5.1)**: pre-init gate rejects `status = 0`. -/
@[oasis_helper] theorem neg_console_emerg_write_reject_pre_init_fails_mandatory_mmio :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let mmioCfg := mkConsoleMmioConfig witnessRam 8 false 1 extra 0
    let conCfg : ConsoleConfig := {}
    let m0 := initConsoleMmioState conCfg mmioCfg sentinelMem
    let act : MmioDeviceAction := .transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x1234005A))
    ¬ ConsoleMmioEmergWrite.MustConformance mmioCfg (stepConsoleMmioRejectPreInitEmerg conCfg mmioCfg witnessPol) m0 ∧
    ¬ ConsoleMmioEmergWrite.ShouldConformance mmioCfg (stepConsoleMmioRejectPreInitEmerg conCfg mmioCfg witnessPol) m0 ∧
    ¬ ConsoleMmioEmergWrite.StrictConformance mmioCfg (stepConsoleMmioRejectPreInitEmerg conCfg mmioCfg witnessPol) m0 ∧
    ConsoleMmioEmergWrite.accepted (stepConsoleMmioRejectPreInitEmerg conCfg mmioCfg witnessPol m0 act).2 = false ∧
    (stepConsoleMmioRejectPreInitEmerg conCfg mmioCfg witnessPol m0 act).1.devState.emergLog = [] := by
  dsimp only
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro hMand
    exact Bool.noConfusion (hMand [.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x1234005A))]).1
  · intro hRec
    exact nomatch (show ConsoleEmergWriteShouldHold 0x1234005A [] [] from
      (hRec [.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x1234005A))]).1)
  · intro h
    exact Bool.noConfusion (h.1 [.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x1234005A))]).1

/-- Truncates its own `deviceConfig` on `readDeviceConfig`, causing subsequent `emerg_wr` writes
    to fail `accessValid` and be rejected (tests anti-evasion of static applicability). -/
@[expose] def stepConsolePciTruncateCfg
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (act : PciDeviceAction) :
    ConsolePciState × PciDeviceStepResult :=
  match act with
  | .transport (.driver (.readDeviceConfig _ _)) _ =>
    let ds' := { ds with bridged := { ds.bridged with transport := { ds.bridged.transport with
      configSpace := { ds.bridged.transport.configSpace with deviceConfig := [] } } } }
    (ds', .transportStep (.readOk 0 ds'.bridged.transport) none)
  | _ => stepConsolePci conCfg pciCfg pol ds act

/-- **Non-Applicable & Anti-Evasion Witness (§5.3.5.1, §4.2.2.2)**:
    `emergWriteVal?` returns `none` when feature is absent, offset/width is invalid, or MMIO
    placeholder; a candidate that truncates its own `deviceConfig` cannot evade
    `MustConformance`. -/
@[oasis_helper] theorem neg_console_emerg_write_truncate_evasion_and_guards :
    let extra := featureBit VIRTIO_CONSOLE_F_EMERG_WRITE
    let pciNoEmerg := mkConsolePciConfig witnessRam 8 false 1 0 false 0 false
    let pciEmerg := mkConsolePciConfig witnessRam 8 false 1 extra false 0 false
    let mmioEmerg := mkConsoleMmioConfig witnessRam 8 false 1 extra 0
    let mmioPh : MmioDeviceConfig := { mmioEmerg with deviceId := MMIO_DEVICE_ID_PLACEHOLDER }
    let conCfg : ConsoleConfig := {}
    let pNo := initConsolePciState conCfg pciNoEmerg sentinelMem
    let p0 := initConsolePciState conCfg pciEmerg sentinelMem
    let m0 := initConsoleMmioState conCfg mmioEmerg sentinelMem
    let mPh := initConsoleMmioState conCfg mmioPh sentinelMem
    let pAct : PciDeviceAction := .transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x41))
    let mAct : MmioDeviceAction := .transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x42))
    pciEmergWriteVal? pciNoEmerg pNo pAct = none ∧
    pciEmergWriteVal? pciEmerg p0 (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .cols (by decide)) 4 0x41))) = none ∧
    pciEmergWriteVal? pciEmerg p0 (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 2 0x41))) = none ∧
    pciEmergWriteVal? pciEmerg p0 (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 1 0x41))) = none ∧
    mmioEmergWriteVal? mmioEmerg m0 (.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) 1 0x42))) = none ∧
    mmioEmergWriteVal? mmioPh mPh mAct = none ∧
    ¬ ConsolePciEmergWrite.MustConformance pciEmerg (stepConsolePciTruncateCfg conCfg pciEmerg witnessPol) p0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro hMand
  have hRun := hMand [.transport (.driver (.readDeviceConfig 0 1)),
    .transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) 4 0x41))]
  exact Bool.noConfusion hRun.2.1

/-- Interleaved replies for two ports need not arrive in receipt order (§5.3.6.2). -/
@[oasis_helper] theorem pos_console_port_open_response :
    ConsolePortOpenResponse (featureBit VIRTIO_CONSOLE_F_MULTIPORT)
      [.receivedConsolePort 0, .receivedConsolePort 1, .sentPortOpen 1 true, .sentPortOpen 0 true] := by
  rw [← consoleUnansweredPorts_empty_iff]
  decide

/-- An early open, a close, and an open for another port do not answer this receipt (§5.3.6.2). -/
@[oasis_helper] theorem neg_console_port_open_response :
    ¬ ConsolePortOpenResponse (featureBit VIRTIO_CONSOLE_F_MULTIPORT)
      [.sentPortOpen 0 true, .receivedConsolePort 0, .sentPortOpen 0 false, .sentPortOpen 1 true] := by
  rw [← consoleUnansweredPorts_empty_iff]
  decide

/-! ## Multiport driver machines (§5.3.6.2.2) -/

open ConsoleMultiportDriver

/-- Send the reply one round after receipt, even if another message has arrived. -/
@[expose] def consoleReplyNextRound (previous receipt : Option (BitVec 32)) :
    Option (BitVec 32) × List ConsoleControlMsg :=
  (receipt, previous.toList.map fun pid => .portOpen pid true)

-- A reply for the previous port does not settle the current receipt.
#guard consoleUnansweredPorts (.receivedConsolePort 1 ::
  replies consoleReplyNextRound none (fun i => some (BitVec.ofNat 32 i)) 1 1) == [1]
#guard consoleUnansweredPorts (.receivedConsolePort 1 ::
  replies consoleReplyNextRound none (fun i => some (BitVec.ofNat 32 i)) 1 2) == []

@[oasis_helper] theorem pos_console_driver_delayed_response (features : Nat) (ok : Bool) :
    MustConformance features (fun _ => (none, [.deviceReady ok])) consoleReplyNextRound := by
  rw [MustConformance, mustConformance_iff]
  intro _
  refine ⟨⟨ok, by simp⟩, ?_⟩
  intro inputs i pid hRecv
  refine ⟨i + 1, Nat.le_succ i, ?_⟩
  cases i <;> simp [run, consoleReplyNextRound, hRecv]

/-- Correct replies cannot make up for missing `DEVICE_READY`. -/
@[oasis_helper] theorem neg_console_driver_missing_ready :
    ¬ MustConformance (featureBit VIRTIO_CONSOLE_F_MULTIPORT) (fun _ => (none, [])) consoleReplyNextRound := by
  intro h
  obtain ⟨_, hReady⟩ := h.1 (by decide)
  cases hReady

/-- A driver that waits for an idle round can starve a receipt on a busy stream. -/
@[oasis_helper] theorem neg_console_driver_starves_response :
    ¬ MustConformance (featureBit VIRTIO_CONSOLE_F_MULTIPORT)
      (fun _ => (none, [.deviceReady true]))
      (fun previous receipt => if receipt.isSome then (receipt, []) else consoleReplyNextRound previous receipt) := by
  rw [MustConformance, mustConformance_iff]
  intro h
  obtain ⟨_, hReplies⟩ := h (by decide)
  obtain ⟨j, _, hSent⟩ := hReplies (fun _ => some 0) 0 0 rfl
  cases j <;> simp [run] at hSent

/-! ## OASIS §5.3 Witness Traceability Bindings -/

/-- **Negative Queue-Size Witness (§5.3.2, §5.3.5)**:
    Standalone PCI/MMIO validators, bundled `consoleSpec`, and declarative `consoleContract`
    all reject nonuniform queue-size vectors with unavailable (`0`) control, extra-port, or
    single-port queues. -/
@[oasis_helper] theorem neg_console_zero_required_queue_sizes_rejected :
    let conSp : ConsoleConfig := {}
    let conMp1 : ConsoleConfig := { multiport := true, maxNrPorts := 1 }
    let conMp2 : ConsoleConfig := { multiport := true, maxNrPorts := 2 }
    let bad (cfg : ConsoleConfig) (qs : List Nat) : Prop :=
      let pciCfg := { mkConsolePciConfig witnessRam 8 cfg.multiport cfg.maxNrPorts 0 false 0 false with queueMaxSizes := qs }
      let mmioCfg := { mkConsoleMmioConfig witnessRam 8 cfg.multiport cfg.maxNrPorts 0 0 with queueMaxSizes := qs }
      consoleSpec.transportConfigCompat cfg pciCfg.offeredFeatures qs pciCfg.configSpaceSize = false ∧
      consolePciConfigValid cfg pciCfg = false ∧
      consoleSpec.pciConfigValid cfg pciCfg = false ∧
      consoleMmioConfigValid cfg mmioCfg = false ∧
      consoleSpec.mmioConfigValid cfg mmioCfg = false ∧
      ¬ consoleContract.TransportConfigCompat cfg pciCfg.offeredFeatures qs pciCfg.configSpaceSize ∧
      ¬ consoleContract.TransportConfigCompat cfg mmioCfg.offeredFeatures qs mmioCfg.configSpaceSize
    bad conMp1 [8, 8, 0, 0] ∧
    bad conMp1 [8, 8, 8, 0] ∧
    bad conMp2 [8, 8, 8, 8, 8, 0] ∧
    bad conMp2 [8, 8, 8, 8, 0, 8] ∧
    bad conSp [8, 0] := by
  simp [consoleContract]; decide

/-- **Positive Nonuniform Queue-Size Witness (§5.3.2, §5.3.3, §5.3.5)**:
    Standalone PCI/MMIO validators, bundled `consoleSpec`, and declarative `consoleContract`
    accept valid positive nonuniform power-of-two queue-size vectors (single-port, multiport
    with control queues, and multiport with an extra port), and feature fallback to single-port
    mode remains intact when `VIRTIO_CONSOLE_F_MULTIPORT` is not negotiated. -/
@[oasis_helper] theorem pos_console_nonuniform_positive_queue_sizes_valid :
    let conSp : ConsoleConfig := {}
    let conMp1 : ConsoleConfig := { multiport := true, maxNrPorts := 1 }
    let conMp2 : ConsoleConfig := { multiport := true, maxNrPorts := 2 }
    let ok (cfg : ConsoleConfig) (qs : List Nat) : Prop :=
      let pciCfg := { mkConsolePciConfig witnessRam 8 cfg.multiport cfg.maxNrPorts 0 false 0 false with queueMaxSizes := qs }
      let mmioCfg := { mkConsoleMmioConfig witnessRam 8 cfg.multiport cfg.maxNrPorts 0 0 with queueMaxSizes := qs }
      consoleSpec.transportConfigCompat cfg pciCfg.offeredFeatures qs pciCfg.configSpaceSize = true ∧
      consolePciConfigValid cfg pciCfg = true ∧
      consoleSpec.pciConfigValid cfg pciCfg = true ∧
      consoleMmioConfigValid cfg mmioCfg = true ∧
      consoleSpec.mmioConfigValid cfg mmioCfg = true ∧
      consoleContract.TransportConfigCompat cfg pciCfg.offeredFeatures qs pciCfg.configSpaceSize ∧
      consoleContract.TransportConfigCompat cfg mmioCfg.offeredFeatures qs mmioCfg.configSpaceSize
    let dfNoMp := featureBit VIRTIO_F_VERSION_1
    ok conSp [8, 16] ∧
    ok conMp1 [8, 16, 4, 8] ∧
    ok conMp2 [8, 16, 4, 8, 16, 32] ∧
    (configureConsoleFeatures conMp1 dfNoMp (initConsoleState conMp1)).multiport = false ∧
    (consoleProtocol conMp1).queueAllowedAfterFeatures dfNoMp 0 = true ∧
    (consoleProtocol conMp1).queueAllowedAfterFeatures dfNoMp 1 = true ∧
    (consoleProtocol conMp1).queueAllowedAfterFeatures dfNoMp 2 = false ∧
    (consoleProtocol conMp1).queueAllowedAfterFeatures dfNoMp 3 = false := by
  simp [consoleContract]; decide

attribute [oasis "console.ports.one_or_more_and_queues" witness] pos_console_queue_index_mapping_single_and_multiport
attribute [oasis "console.ports.one_or_more_and_queues" witness] pos_console_features_and_factories_valid
attribute [oasis "console.ports.one_or_more_and_queues" witness] pos_console_single_port_driver_fallback_and_integrated_emerg_wr
attribute [oasis "console.ports.one_or_more_and_queues" witness] neg_console_unneg_multiport_queue_and_pci_ro_config_rejected
attribute [oasis "console.ports.one_or_more_and_queues" witness] neg_console_zero_max_ports_and_host_control_rejected
attribute [oasis "console.ports.one_or_more_and_queues" witness] neg_console_zero_required_queue_sizes_rejected
attribute [oasis "console.ports.one_or_more_and_queues" witness] pos_console_nonuniform_positive_queue_sizes_valid

attribute [oasis "console.features.bits_and_config_layout" witness] pos_console_features_and_factories_valid
attribute [oasis "console.features.device_no_undefined_offers" witness] pos_console_features_and_factories_valid
attribute [oasis "console.features.device_no_undefined_offers" witness] neg_console_undefined_features_and_mmio_pci_only_rejected
attribute [oasis "console.features.driver_no_undefined_acceptance" witness] pos_console_features_and_factories_valid
attribute [oasis "console.features.driver_no_undefined_acceptance" witness] neg_console_accepts_undefined_feature_rejected
attribute [oasis "console.features.bits_and_config_layout" witness] pos_console_config_and_control_wire_roundtrips
attribute [oasis "console.features.bits_and_config_layout" witness] pos_console_host_control_rx_and_resize_config_sync
attribute [oasis "console.features.bits_and_config_layout" witness] neg_console_undefined_features_and_mmio_pci_only_rejected
attribute [oasis "console.features.bits_and_config_layout" witness] neg_console_unneg_multiport_queue_and_pci_ro_config_rejected
attribute [oasis "console.features.bits_and_config_layout" witness] neg_console_mmio_ro_config_and_placeholder_emerg_rejected

attribute [oasis "console.emerg.allow_unconfigured_write" witness] pos_console_emerg_write_pre_init_pci_and_mmio
attribute [oasis "console.emerg.allow_unconfigured_write" witness] pos_console_single_port_driver_fallback_and_integrated_emerg_wr
attribute [oasis "console.emerg.allow_unconfigured_write" witness] pos_console_emerg_write_strict_conformance_pci_and_mmio
attribute [oasis "console.emerg.allow_unconfigured_write" witness] neg_console_emerg_write_without_feature_or_bad_offset_rejected
attribute [oasis "console.emerg.allow_unconfigured_write" witness] neg_console_mmio_ro_config_and_placeholder_emerg_rejected
attribute [oasis "console.emerg.allow_unconfigured_write" witness] neg_console_emerg_write_reject_pre_init_fails_mandatory_pci
attribute [oasis "console.emerg.allow_unconfigured_write" witness] neg_console_emerg_write_reject_pre_init_fails_mandatory_mmio
attribute [oasis "console.emerg.allow_unconfigured_write" witness] neg_console_emerg_write_truncate_evasion_and_guards

attribute [oasis "console.emerg.transmit_lower_byte" witness] pos_console_emerg_write_pre_init_pci_and_mmio
attribute [oasis "console.emerg.transmit_lower_byte" witness] pos_console_single_port_driver_fallback_and_integrated_emerg_wr
attribute [oasis "console.emerg.transmit_lower_byte" witness] pos_console_emerg_write_strict_conformance_pci_and_mmio
attribute [oasis "console.emerg.transmit_lower_byte" witness] neg_console_emerg_write_drop_output_fails_recommended_pci
attribute [oasis "console.emerg.transmit_lower_byte" witness] neg_console_emerg_write_drop_output_fails_recommended_mmio

attribute [oasis "console.data.no_readable_in_receiveq" witness] pos_console_pci_single_port_rx_tx_and_reset
attribute [oasis "console.data.no_readable_in_receiveq" witness] neg_console_receiveq_readable_and_transmitq_writable_fault
attribute [oasis "console.data.no_readable_in_receiveq" witness] neg_console_short_control_rx_and_zero_writable_cap_fault
attribute [oasis "console.data.no_readable_in_receiveq" witness] neg_console_data_plane_closed_port_no_io

attribute [oasis "console.data.no_writable_in_transmitq" witness] pos_console_directional_requests_accepted
attribute [oasis "console.data.no_writable_in_transmitq" witness] pos_console_pci_single_port_rx_tx_and_reset
attribute [oasis "console.data.no_writable_in_transmitq" witness] neg_console_receiveq_readable_and_transmitq_writable_fault
attribute [oasis "console.data.no_writable_in_transmitq" witness] neg_console_zero_len_writable_on_transmitq_and_control_tx_fault

attribute [oasis "console.multiport.multiple_console_ports" witness] pos_console_mmio_multiport_control_lifecycle_and_port1_io

attribute [oasis "console.multiport.device_add_unique_and_bounded" witness] pos_console_mmio_multiport_control_lifecycle_and_port1_io
attribute [oasis "console.multiport.device_add_unique_and_bounded" witness] neg_console_multiport_duplicate_add_oob_and_missing_remove_rejected
attribute [oasis "console.multiport.device_add_unique_and_bounded" witness] neg_console_short_control_rx_and_zero_writable_cap_fault

attribute [oasis "console.multiport.device_remove_existing_only" witness] pos_console_mmio_multiport_control_lifecycle_and_port1_io
attribute [oasis "console.multiport.device_remove_existing_only" witness] neg_console_multiport_duplicate_add_oob_and_missing_remove_rejected

attribute [oasis "console.multiport.driver_device_ready" witness] pos_console_mmio_multiport_control_lifecycle_and_port1_io
attribute [oasis "console.multiport.driver_device_ready" witness] neg_console_port_name_nul_and_malformed_control_rejected

attribute [oasis "console.multiport.driver_sends_device_ready" witness] pos_console_driver_delayed_response
attribute [oasis "console.multiport.driver_sends_device_ready" witness] neg_console_driver_missing_ready
attribute [oasis "console.multiport.console_port_open_on_receipt" witness] pos_console_driver_delayed_response
attribute [oasis "console.multiport.console_port_open_on_receipt" witness] neg_console_driver_starves_response

attribute [oasis "console.multiport.console_port_open_response" witness] pos_console_port_open_response
attribute [oasis "console.multiport.console_port_open_response" witness] neg_console_port_open_response

attribute [oasis "console.multiport.init_handshake_order" witness] pos_console_mmio_multiport_control_lifecycle_and_port1_io
attribute [oasis "console.multiport.init_handshake_order" witness] neg_console_device_add_before_device_ready_rejected
attribute [oasis "console.multiport.init_handshake_order" witness] neg_console_port_options_before_port_ready_rejected
attribute [oasis "console.multiport.init_handshake_order" witness] neg_console_resize_on_non_console_port_rejected
attribute [oasis "console.multiport.init_handshake_order" witness] neg_console_data_plane_closed_port_no_io

attribute [oasis "console.conformance.driver_and_device_clauses" witness] pos_console_pci_single_port_rx_tx_and_reset
attribute [oasis "console.conformance.driver_and_device_clauses" witness] pos_console_mmio_multiport_control_lifecycle_and_port1_io
attribute [oasis "console.conformance.driver_and_device_clauses" witness] neg_console_receiveq_readable_and_transmitq_writable_fault

end LeanVirtio.Device.Witnesses
