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
# Device Specification Differential Oracle Schema (§5.4 Entropy Device)

Defines the wire protocol commands for evaluating OASIS VIRTIO 1.4 Chapter 5
device-layer specifications — starting with §5.4 Entropy Device configuration,
explicit request/response conformance & byte-memory execution, and bridged
PCI/MMIO Split/Packed lifecycle traces — via `lean_virtio_oracle` and
`liblean_virtio_ffi.so`.
-/

module

public import LeanVirtio.Spec.Device

@[expose] public section

namespace LeanVirtio.Oracle

/-- Protocol commands covering VirtIO 1.4 Chapter 5 Device specifications (§5.4 Entropy, §5.3 Console). -/
inductive DeviceCommandKind where
  | DeviceEntropyConfig
  | DeviceEntropyRequest
  | DeviceEntropyTrace
  | DeviceConsoleConfig
  | DeviceConsoleControl
  | DeviceConsoleTrace
  deriving DecidableEq, Repr, Inhabited

namespace DeviceCommandKind

/-- Canonical pipe-delimited wire opcode string. -/
def wireTag : DeviceCommandKind → String
  | .DeviceEntropyConfig  => "DEVICE_ENTROPY_CONFIG"
  | .DeviceEntropyRequest => "DEVICE_ENTROPY_REQUEST"
  | .DeviceEntropyTrace   => "DEVICE_ENTROPY_TRACE"
  | .DeviceConsoleConfig  => "DEVICE_CONSOLE_CONFIG"
  | .DeviceConsoleControl => "DEVICE_CONSOLE_CONTROL"
  | .DeviceConsoleTrace   => "DEVICE_CONSOLE_TRACE"

/-- Parse a wire opcode token into a typed `DeviceCommandKind`. -/
def fromWireTag? : String → Option DeviceCommandKind
  | "DEVICE_ENTROPY_CONFIG"  => some .DeviceEntropyConfig
  | "DEVICE_ENTROPY_REQUEST" => some .DeviceEntropyRequest
  | "DEVICE_ENTROPY_TRACE"   => some .DeviceEntropyTrace
  | "DEVICE_CONSOLE_CONFIG"  => some .DeviceConsoleConfig
  | "DEVICE_CONSOLE_CONTROL" => some .DeviceConsoleControl
  | "DEVICE_CONSOLE_TRACE"   => some .DeviceConsoleTrace
  | _                        => none

/-- Every `DeviceCommandKind` round-trips cleanly through `wireTag` and `fromWireTag?`. -/
theorem fromWireTag?_wireTag (k : DeviceCommandKind) :
    fromWireTag? k.wireTag = some k := by
  cases k <;> rfl

/-- Usage synopsis line displayed by `lean_virtio_oracle --help`. -/
def helpSynopsis : DeviceCommandKind → String
  | .DeviceEntropyConfig =>
    "DEVICE_ENTROPY_CONFIG|<pci|mmio>|<sriovCap:0|1>|<offeredHex>|<acceptedHex>|<cfgSteps:R:o:w;W:o:w:v|NONE>"
  | .DeviceEntropyRequest =>
    "DEVICE_ENTROPY_REQUEST|<readableRegs|->|<writableRegs|->|<entropyHex|->|<reportedUsedLen>[|exec]"
  | .DeviceEntropyTrace =>
    "DEVICE_ENTROPY_TRACE|<pci|mmio>|<offeredHex>|<qMaxSize>|<ramRanges>|<steps>[|<extCfg>]"
  | .DeviceConsoleConfig =>
    "DEVICE_CONSOLE_CONFIG|<pci|mmio>|<sriovCap:0|1>|<multiport:0|1>|<maxNrPorts>|<offeredHex>|<acceptedHex>|<cols>|<rows>|<emergWrHex>"
  | .DeviceConsoleControl =>
    "DEVICE_CONSOLE_CONTROL|<maxNrPorts>|<steps>"
  | .DeviceConsoleTrace =>
    "DEVICE_CONSOLE_TRACE|<pci|mmio>|<multiport:0|1>|<maxNrPorts>|<offeredHex>|<qMaxSize>|<ramRanges>|<steps>"

/-- Complete ordered catalog of all 6 device oracle commands. -/
def all : List DeviceCommandKind :=
  [ .DeviceEntropyConfig
  , .DeviceEntropyRequest
  , .DeviceEntropyTrace
  , .DeviceConsoleConfig
  , .DeviceConsoleControl
  , .DeviceConsoleTrace
  ]

end DeviceCommandKind

end LeanVirtio.Oracle
