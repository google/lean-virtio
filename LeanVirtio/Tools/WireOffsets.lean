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

module

import LeanVirtio.Spec.Transport.Mmio
import LeanVirtio.Spec.Transport.Pci
import LeanVirtio.Spec.Virtqueue.Packed
import LeanVirtio.Spec.Virtqueue.Split
meta import LeanVirtio.Spec.Transport.Mmio
meta import LeanVirtio.Spec.Transport.Pci
meta import LeanVirtio.Spec.Virtqueue.Packed
meta import LeanVirtio.Spec.Virtqueue.Split

/-! Export wire constants for the offline trace recorder and auditor.

Run from the repository root with
`lake env lean --run LeanVirtio/Tools/WireOffsets.lean --write` to update the
marked blocks, or use `--check` to verify them without modifying any files.
-/

open LeanVirtio LeanVirtio.Transport

private structure WireConstant where
  name : String
  value : Nat
  usedByRecorder : Bool := false

private def entry (name : String) (value : Nat) : WireConstant :=
  { name, value }

private def shared (name : String) (value : Nat) : WireConstant :=
  { name, value, usedByRecorder := true }

private def registers : List WireConstant :=
  [entry "PCI_COMMON_DFSELECT" (pciCommonOffset .deviceFeatureSelect),
   entry "PCI_COMMON_DF" (pciCommonOffset .deviceFeature),
   shared "PCI_COMMON_GFSELECT" (pciCommonOffset .driverFeatureSelect),
   shared "PCI_COMMON_GF" (pciCommonOffset .driverFeature),
   entry "PCI_COMMON_MSIX_CONFIG" (pciCommonOffset .configMsixVector),
   entry "PCI_COMMON_NUM_QUEUES" (pciCommonOffset .numQueues),
   shared "PCI_COMMON_STATUS" (pciCommonOffset .deviceStatus),
   entry "PCI_COMMON_CFGGENERATION" (pciCommonOffset .configGeneration),
   shared "PCI_COMMON_Q_SELECT" (pciCommonOffset .queueSelect),
   shared "PCI_COMMON_Q_SIZE" (pciCommonOffset .queueSize),
   entry "PCI_COMMON_Q_MSIX" (pciCommonOffset .queueMsixVector),
   shared "PCI_COMMON_Q_ENABLE" (pciCommonOffset .queueEnable),
   entry "PCI_COMMON_Q_NOFF" (pciCommonOffset .queueNotifyOff),
   shared "PCI_COMMON_Q_DESCLO" (pciCommonOffset .queueDesc),
   entry "PCI_COMMON_Q_DESCHI" (pciHighOffset .queueDesc),
   entry "PCI_COMMON_Q_DRIVERLO" (pciCommonOffset .queueDriver),
   entry "PCI_COMMON_Q_DRIVERHI" (pciHighOffset .queueDriver),
   entry "PCI_COMMON_Q_DEVICELO" (pciCommonOffset .queueDevice),
   entry "PCI_COMMON_Q_DEVICEHI" (pciHighOffset .queueDevice),
   entry "PCI_COMMON_Q_NOTIF_DATA" (pciCommonOffset .queueNotifConfigData),
   shared "PCI_COMMON_Q_RESET" (pciCommonOffset .queueReset),
   entry "PCI_COMMON_ADMIN_Q_IDX" (pciCommonOffset .adminQueueIndex),
   entry "PCI_COMMON_ADMIN_Q_NUM" (pciCommonOffset .adminQueueNum),
   entry "MMIO_REG_MAGIC_VALUE" (mmioOffset .magicValue),
   entry "MMIO_REG_VERSION" (mmioOffset .version),
   entry "MMIO_REG_DEVICE_ID" (mmioOffset .deviceId),
   entry "MMIO_REG_VENDOR_ID" (mmioOffset .vendorId),
   entry "MMIO_REG_DEVICE_FEATURES" (mmioOffset .deviceFeatures),
   entry "MMIO_REG_DEVICE_FEATURES_SEL" (mmioOffset .deviceFeaturesSel),
   shared "MMIO_REG_DRIVER_FEATURES" (mmioOffset .driverFeatures),
   shared "MMIO_REG_DRIVER_FEATURES_SEL" (mmioOffset .driverFeaturesSel),
   shared "MMIO_REG_QUEUE_SEL" (mmioOffset .queueSel),
   entry "MMIO_REG_QUEUE_SIZE_MAX" (mmioOffset .queueSizeMax),
   shared "MMIO_REG_QUEUE_SIZE" (mmioOffset .queueSize),
   shared "MMIO_REG_QUEUE_READY" (mmioOffset .queueReady),
   entry "MMIO_REG_QUEUE_NOTIFY" (mmioOffset .queueNotify),
   entry "MMIO_REG_INTERRUPT_STATUS" (mmioOffset .interruptStatus),
   entry "MMIO_REG_INTERRUPT_ACK" (mmioOffset .interruptAck),
   shared "MMIO_REG_STATUS" (mmioOffset .status),
   shared "MMIO_REG_QUEUE_DESC_LOW" (mmioOffset .queueDescLow),
   shared "MMIO_REG_QUEUE_DESC_HIGH" (mmioOffset .queueDescHigh),
   shared "MMIO_REG_QUEUE_DRIVER_LOW" (mmioOffset .queueDriverLow),
   shared "MMIO_REG_QUEUE_DRIVER_HIGH" (mmioOffset .queueDriverHigh),
   shared "MMIO_REG_QUEUE_DEVICE_LOW" (mmioOffset .queueDeviceLow),
   shared "MMIO_REG_QUEUE_DEVICE_HIGH" (mmioOffset .queueDeviceHigh),
   entry "MMIO_REG_SHM_SEL" (mmioOffset .shmSel),
   entry "MMIO_REG_SHM_LEN_LOW" (mmioOffset .shmLenLow),
   entry "MMIO_REG_SHM_LEN_HIGH" (mmioOffset .shmLenHigh),
   entry "MMIO_REG_SHM_BASE_LOW" (mmioOffset .shmBaseLow),
   entry "MMIO_REG_SHM_BASE_HIGH" (mmioOffset .shmBaseHigh),
   shared "MMIO_REG_QUEUE_RESET" (mmioOffset .queueReset),
   entry "MMIO_REG_CONFIG_GENERATION" (mmioOffset .configGeneration),
   entry "MMIO_REG_CONFIG_BASE" mmioRegisterLayout.size]

private def ringConstants : List WireConstant :=
  [entry "WIRE_U8_BYTES" WireWidth.u8.bytes,
   entry "WIRE_LE16_BYTES" WireWidth.le16.bytes,
   entry "WIRE_LE32_BYTES" WireWidth.le32.bytes,
   entry "SPLIT_DESC_BYTES" splitDescStride,
   entry "SPLIT_DESC_ADDR" (splitDescLayout.offsetOf .addr (by decide)),
   entry "SPLIT_DESC_LEN" (splitDescLayout.offsetOf .len (by decide)),
   entry "SPLIT_DESC_FLAGS" (splitDescLayout.offsetOf .flags (by decide)),
   entry "SPLIT_DESC_NEXT" (splitDescLayout.offsetOf .next (by decide)),
   entry "SPLIT_RING_HEADER_BYTES" splitRingHeaderLayout.size,
   entry "SPLIT_RING_FLAGS" (splitRingHeaderLayout.offsetOf .flags (by decide)),
   entry "SPLIT_RING_IDX" (splitRingHeaderLayout.offsetOf .idx (by decide)),
   entry "SPLIT_AVAIL_ENTRY_BYTES" splitAvailEntryStride,
   entry "SPLIT_USED_ELEM_BYTES" splitUsedElemStride,
   entry "SPLIT_USED_ELEM_ID" (splitUsedElemLayout.offsetOf .id (by decide)),
   entry "SPLIT_USED_ELEM_LEN" (splitUsedElemLayout.offsetOf .len (by decide)),
   entry "SPLIT_EVENT_BYTES" splitEventBytes,
   entry "PACKED_DESC_BYTES" packedDescStride,
   entry "PACKED_DESC_ADDR" (packedDescLayout.offsetOf .addr (by decide)),
   entry "PACKED_DESC_LEN" (packedDescLayout.offsetOf .len (by decide)),
   entry "PACKED_DESC_ID" (packedDescLayout.offsetOf .id (by decide)),
   entry "PACKED_DESC_FLAGS" (packedDescLayout.offsetOf .flags (by decide)),
   entry "PACKED_EVENT_BYTES" packedEventBytes,
   entry "PACKED_EVENT_DESC" (packedEventLayout.offsetOf .desc (by decide)),
   entry "PACKED_EVENT_FLAGS" (packedEventLayout.offsetOf .flags (by decide))]

private def shadowConstants : List WireConstant :=
  let relative (offset : Nat) := offset - pciCommonOffset .queueSize
  let addressEnd := pciCommonOffset .queueDevice + pciCommonLayout.widthOf .queueDevice (by decide)
  [entry "PCI_COMMON_GFSELECT_END"
     (pciCommonOffset .driverFeatureSelect + pciCommonLayout.widthOf .driverFeatureSelect (by decide)),
   entry "PCI_COMMON_Q_SELECT_END"
     (pciCommonOffset .queueSelect + pciCommonLayout.widthOf .queueSelect (by decide)),
   entry "PCI_COMMON_Q_ADDR_END" addressEnd,
   entry "PCI_Q_SHADOW_BYTES" (relative addressEnd),
   entry "PCI_Q_SHADOW_ADDR_BYTES" (addressEnd - pciCommonOffset .queueDesc),
   entry "PCI_Q_SHADOW_SIZE" (relative (pciCommonOffset .queueSize)),
   entry "PCI_Q_SHADOW_ENABLE" (relative (pciCommonOffset .queueEnable)),
   entry "PCI_Q_SHADOW_DESCLO" (relative (pciCommonOffset .queueDesc)),
   entry "PCI_Q_SHADOW_DESCHI" (relative (pciHighOffset .queueDesc)),
   entry "PCI_Q_SHADOW_DRIVERLO" (relative (pciCommonOffset .queueDriver)),
   entry "PCI_Q_SHADOW_DRIVERHI" (relative (pciHighOffset .queueDriver)),
   entry "PCI_Q_SHADOW_DEVICELO" (relative (pciCommonOffset .queueDevice)),
   entry "PCI_Q_SHADOW_DEVICEHI" (relative (pciHighOffset .queueDevice))]

private def hex (value : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 value)

private structure Target where
  path : System.FilePath
  beginMarker : String
  endMarker : String
  lines : List String

private def targets : List Target :=
  let beginMarker := "BEGIN GENERATED WIRE OFFSETS (LeanVirtio/Tools/WireOffsets.lean)"
  let endMarker := "END GENERATED WIRE OFFSETS"
  let cConstants := registers.filter (·.usedByRecorder) ++ shadowConstants ++ ringConstants
  [{ path := "conformance/auditor/recorder/lv_trace_recorder.h"
     beginMarker := s!"/* {beginMarker} */"
     endMarker := s!"/* {endMarker} */"
     lines := cConstants.map fun c => s!"#define LV__{c.name} {hex c.value}u" },
   { path := "conformance/auditor/audit/lv_audit.py"
     beginMarker := s!"# {beginMarker}"
     endMarker := s!"# {endMarker}"
     lines := registers.map fun c => s!"{c.name} = {hex c.value}" }]

/-- Replace one marked block, preserving all bytes outside it. -/
private def replaceBlock (source beginMarker endMarker : String) (lines : List String) :
    Except String String := do
  let error := "expected exactly one ordered pair of wire offset marker lines"
  let (before, tail) := (source.splitOn "\n").span (· != beginMarker)
  let _ :: tail := tail | throw error
  let (_, rest) := tail.span fun line => line != beginMarker && line != endMarker
  let close :: after := rest | throw error
  if close != endMarker || before.contains endMarker ||
      after.any (fun line => line == beginMarker || line == endMarker) then
    throw error
  return String.intercalate "\n" (before ++ [beginMarker] ++ lines ++ [endMarker] ++ after)

#guard (replaceBlock "prefix\nBEGIN\nstale\nEND\nsuffix\n" "BEGIN" "END" ["new"]).toOption ==
  some "prefix\nBEGIN\nnew\nEND\nsuffix\n"

#guard match replaceBlock "BEGIN\na\nBEGIN\nb\nEND\n" "BEGIN" "END" [] with
  | .ok _ => false
  | .error message => message == "expected exactly one ordered pair of wire offset marker lines"

private def updateTarget (target : Target) (check : Bool) : IO Bool := do
  let bytes ← IO.FS.readBinFile target.path
  let some source := String.fromUTF8? bytes
    | throw (IO.userError s!"{target.path}: invalid UTF-8")
  let expected ← IO.ofExcept <|
    (replaceBlock source target.beginMarker target.endMarker target.lines).mapError
      fun message => s!"{target.path}: {message}"
  if expected == source then return true
  if check then
    IO.eprintln s!"{target.path}: generated wire offsets are stale; rerun with --write"
    return false
  IO.FS.writeBinFile target.path expected.toUTF8
  return true

public def main (args : List String) : IO UInt32 := do
  let check := args == ["--check"]
  if !check && args != ["--write"] then
    IO.eprintln "usage: lake env lean --run LeanVirtio/Tools/WireOffsets.lean [--check|--write]"
    return 2
  let mut clean := true
  for target in targets do
    let ok ← updateTarget target check
    clean := clean && ok
  return if clean then 0 else 1
