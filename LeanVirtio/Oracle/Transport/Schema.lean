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
# Transport State Machine Differential Oracle Schema (§2.1–§2.5, §2.9, §3.1, §3.4, §4.1, §4.2, §6)

Defines the wire protocol commands for evaluating OASIS VIRTIO 1.4 transport-layer
lifecycle, PCI common-configuration, MMIO register traces, feature negotiation,
driver notification decoding, and configuration-space snapshot traces via
`lean_virtio_oracle` and `liblean_virtio_ffi.so`.
-/

module

public import LeanVirtio.Spec.Transport

@[expose] public section

namespace LeanVirtio.Oracle

/-- Protocol commands covering the VirtIO 1.4 Transport State Machine. -/
inductive TransportCommandKind where
  | TransportLifecycle
  | TransportPciTrace
  | TransportMmioTrace
  | TransportFeatureNegotiate
  | TransportNotifyDecode
  | TransportConfigTrace
  deriving DecidableEq, Repr, Inhabited

namespace TransportCommandKind

/-- Canonical pipe-delimited wire opcode string. -/
def wireTag : TransportCommandKind → String
  | .TransportLifecycle        => "TRANSPORT_LIFECYCLE"
  | .TransportPciTrace         => "TRANSPORT_PCI_TRACE"
  | .TransportMmioTrace        => "TRANSPORT_MMIO_TRACE"
  | .TransportFeatureNegotiate => "TRANSPORT_FEATURE_NEGOTIATE"
  | .TransportNotifyDecode     => "TRANSPORT_NOTIFY_DECODE"
  | .TransportConfigTrace      => "TRANSPORT_CONFIG_TRACE"

/-- Parse a wire opcode token into a typed `TransportCommandKind`. -/
def fromWireTag? : String → Option TransportCommandKind
  | "TRANSPORT_LIFECYCLE"         => some .TransportLifecycle
  | "TRANSPORT_PCI_TRACE"         => some .TransportPciTrace
  | "TRANSPORT_MMIO_TRACE"        => some .TransportMmioTrace
  | "TRANSPORT_FEATURE_NEGOTIATE" => some .TransportFeatureNegotiate
  | "TRANSPORT_NOTIFY_DECODE"     => some .TransportNotifyDecode
  | "TRANSPORT_CONFIG_TRACE"      => some .TransportConfigTrace
  | _                             => none

/-- Every `TransportCommandKind` round-trips cleanly through `wireTag` and `fromWireTag?`. -/
theorem fromWireTag?_wireTag (k : TransportCommandKind) :
    fromWireTag? k.wireTag = some k := by
  cases k <;> rfl

/-- Usage synopsis line displayed by `lean_virtio_oracle --help`. -/
def helpSynopsis : TransportCommandKind → String
  | .TransportLifecycle =>
    "TRANSPORT_LIFECYCLE|<pci|mmio>|<offeredHex>|<steps:WS:s;WF:w:v;NR;ACK;DC;CS:0|1;CR:0|1|NONE>[|<sriovCap:0|1>]"
  | .TransportPciTrace =>
    "TRANSPORT_PCI_TRACE|<offeredHex>|<maxSizes>|<ramRanges>|<msixEn:0|1>|<msixCnt>|<steps>[|<sriov:adminIdx:adminNum:notifyMult>]"
  | .TransportMmioTrace =>
    "TRANSPORT_MMIO_TRACE|<offeredHex>|<maxSizes>|<ramRanges>|<steps>[|<deviceId>[@<shmBase,shmLen;...>]]"
  | .TransportFeatureNegotiate =>
    "TRANSPORT_FEATURE_NEGOTIATE|<pci|mmio>|<sriovCap:0|1>|<deps:req:dep;...|->|<offered>|<accepted>"
  | .TransportNotifyDecode =>
    "TRANSPORT_NOTIFY_DECODE|<pci|mmio>|<notifData:0|1>|<notifCfgData:0|1>|<packed:0|1>|<vqIdx:u16>|<qCfgData:u16>|<widthBytes>|<rawU32>"
  | .TransportConfigTrace =>
    "TRANSPORT_CONFIG_TRACE|<pci|mmio>|<initHexBytes|->|<steps:R:o:w;W:o:w:v;UC:o:hex;BUMP:n;GEN;SNAP64:o:fuel:muts>"

/-- Complete list of all 6 transport oracle commands. -/
def all : List TransportCommandKind :=
  [ .TransportLifecycle
  , .TransportPciTrace
  , .TransportMmioTrace
  , .TransportFeatureNegotiate
  , .TransportNotifyDecode
  , .TransportConfigTrace
  ]

end TransportCommandKind

end LeanVirtio.Oracle
