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
  [entry "PCI_COMMON_DFSELECT" PCI_COMMON_DFSELECT,
   entry "PCI_COMMON_DF" PCI_COMMON_DF,
   shared "PCI_COMMON_GFSELECT" PCI_COMMON_GFSELECT,
   shared "PCI_COMMON_GF" PCI_COMMON_GF,
   entry "PCI_COMMON_MSIX_CONFIG" PCI_COMMON_MSIX_CONFIG,
   entry "PCI_COMMON_NUM_QUEUES" PCI_COMMON_NUM_QUEUES,
   shared "PCI_COMMON_STATUS" PCI_COMMON_STATUS,
   entry "PCI_COMMON_CFGGENERATION" PCI_COMMON_CFGGENERATION,
   shared "PCI_COMMON_Q_SELECT" PCI_COMMON_Q_SELECT,
   shared "PCI_COMMON_Q_SIZE" PCI_COMMON_Q_SIZE,
   entry "PCI_COMMON_Q_MSIX" PCI_COMMON_Q_MSIX,
   shared "PCI_COMMON_Q_ENABLE" PCI_COMMON_Q_ENABLE,
   entry "PCI_COMMON_Q_NOFF" PCI_COMMON_Q_NOFF,
   shared "PCI_COMMON_Q_DESCLO" PCI_COMMON_Q_DESCLO,
   entry "PCI_COMMON_Q_DESCHI" PCI_COMMON_Q_DESCHI,
   entry "PCI_COMMON_Q_DRIVERLO" PCI_COMMON_Q_DRIVERLO,
   entry "PCI_COMMON_Q_DRIVERHI" PCI_COMMON_Q_DRIVERHI,
   entry "PCI_COMMON_Q_DEVICELO" PCI_COMMON_Q_DEVICELO,
   entry "PCI_COMMON_Q_DEVICEHI" PCI_COMMON_Q_DEVICEHI,
   entry "PCI_COMMON_Q_NOTIF_DATA" PCI_COMMON_Q_NOTIF_DATA,
   shared "PCI_COMMON_Q_RESET" PCI_COMMON_Q_RESET,
   entry "PCI_COMMON_ADMIN_Q_IDX" PCI_COMMON_ADMIN_Q_IDX,
   entry "PCI_COMMON_ADMIN_Q_NUM" PCI_COMMON_ADMIN_Q_NUM,
   entry "MMIO_REG_MAGIC_VALUE" MMIO_REG_MAGIC_VALUE,
   entry "MMIO_REG_VERSION" MMIO_REG_VERSION,
   entry "MMIO_REG_DEVICE_ID" MMIO_REG_DEVICE_ID,
   entry "MMIO_REG_VENDOR_ID" MMIO_REG_VENDOR_ID,
   entry "MMIO_REG_DEVICE_FEATURES" MMIO_REG_DEVICE_FEATURES,
   entry "MMIO_REG_DEVICE_FEATURES_SEL" MMIO_REG_DEVICE_FEATURES_SEL,
   shared "MMIO_REG_DRIVER_FEATURES" MMIO_REG_DRIVER_FEATURES,
   shared "MMIO_REG_DRIVER_FEATURES_SEL" MMIO_REG_DRIVER_FEATURES_SEL,
   shared "MMIO_REG_QUEUE_SEL" MMIO_REG_QUEUE_SEL,
   entry "MMIO_REG_QUEUE_SIZE_MAX" MMIO_REG_QUEUE_SIZE_MAX,
   shared "MMIO_REG_QUEUE_SIZE" MMIO_REG_QUEUE_SIZE,
   shared "MMIO_REG_QUEUE_READY" MMIO_REG_QUEUE_READY,
   entry "MMIO_REG_QUEUE_NOTIFY" MMIO_REG_QUEUE_NOTIFY,
   entry "MMIO_REG_INTERRUPT_STATUS" MMIO_REG_INTERRUPT_STATUS,
   entry "MMIO_REG_INTERRUPT_ACK" MMIO_REG_INTERRUPT_ACK,
   shared "MMIO_REG_STATUS" MMIO_REG_STATUS,
   shared "MMIO_REG_QUEUE_DESC_LOW" MMIO_REG_QUEUE_DESC_LOW,
   shared "MMIO_REG_QUEUE_DESC_HIGH" MMIO_REG_QUEUE_DESC_HIGH,
   shared "MMIO_REG_QUEUE_DRIVER_LOW" MMIO_REG_QUEUE_DRIVER_LOW,
   shared "MMIO_REG_QUEUE_DRIVER_HIGH" MMIO_REG_QUEUE_DRIVER_HIGH,
   shared "MMIO_REG_QUEUE_DEVICE_LOW" MMIO_REG_QUEUE_DEVICE_LOW,
   shared "MMIO_REG_QUEUE_DEVICE_HIGH" MMIO_REG_QUEUE_DEVICE_HIGH,
   entry "MMIO_REG_SHM_SEL" MMIO_REG_SHM_SEL,
   entry "MMIO_REG_SHM_LEN_LOW" MMIO_REG_SHM_LEN_LOW,
   entry "MMIO_REG_SHM_LEN_HIGH" MMIO_REG_SHM_LEN_HIGH,
   entry "MMIO_REG_SHM_BASE_LOW" MMIO_REG_SHM_BASE_LOW,
   entry "MMIO_REG_SHM_BASE_HIGH" MMIO_REG_SHM_BASE_HIGH,
   shared "MMIO_REG_QUEUE_RESET" MMIO_REG_QUEUE_RESET,
   entry "MMIO_REG_CONFIG_GENERATION" MMIO_REG_CONFIG_GENERATION,
   entry "MMIO_REG_CONFIG_BASE" MMIO_REG_CONFIG_BASE]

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
  let relative (offset : Nat) := offset - PCI_COMMON_Q_SIZE
  let addressEnd := PCI_COMMON_Q_DEVICELO + pciCommonLayout.widthOf .queueDevice (by decide)
  [entry "PCI_COMMON_GFSELECT_END"
     (PCI_COMMON_GFSELECT + pciCommonLayout.widthOf .driverFeatureSelect (by decide)),
   entry "PCI_COMMON_Q_SELECT_END"
     (PCI_COMMON_Q_SELECT + pciCommonLayout.widthOf .queueSelect (by decide)),
   entry "PCI_COMMON_Q_ADDR_END" addressEnd,
   entry "PCI_Q_SHADOW_BYTES" (relative addressEnd),
   entry "PCI_Q_SHADOW_ADDR_BYTES" (addressEnd - PCI_COMMON_Q_DESCLO),
   entry "PCI_Q_SHADOW_SIZE" (relative PCI_COMMON_Q_SIZE),
   entry "PCI_Q_SHADOW_ENABLE" (relative PCI_COMMON_Q_ENABLE),
   entry "PCI_Q_SHADOW_DESCLO" (relative PCI_COMMON_Q_DESCLO),
   entry "PCI_Q_SHADOW_DESCHI" (relative PCI_COMMON_Q_DESCHI),
   entry "PCI_Q_SHADOW_DRIVERLO" (relative PCI_COMMON_Q_DRIVERLO),
   entry "PCI_Q_SHADOW_DRIVERHI" (relative PCI_COMMON_Q_DRIVERHI),
   entry "PCI_Q_SHADOW_DEVICELO" (relative PCI_COMMON_Q_DEVICELO),
   entry "PCI_Q_SHADOW_DEVICEHI" (relative PCI_COMMON_Q_DEVICEHI)]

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
