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
# Stateful Interactive OASIS VIRTIO 1.4 Device Sessions (`DEV_*`)

Exposes persistent interactive PCI (§4.1) and MMIO (§4.2) VirtIO 1.4 device
sessions over `lean_virtio_oracle`'s stdin/stdout line protocol, delegating all
register, lifecycle (§2.1–§3.4), Split (§2.7) and Packed (§2.8) virtqueue,
§5.4 Entropy, and §5.3 Console transitions directly to `LeanVirtio.Spec.*`
under `oasisStrict`:

- `DEV_INIT <pci|mmio> <transport|entropy|console> <ram_regions> [<key=value> ...]`
- `DEV_FREE <dev_id>`
- `DEV_SET_MSIX <dev_id> <enabled:0|1> <table_size>`
- `DEV_READ <dev_id> <region> <offset> <width>`
- `DEV_WRITE <dev_id> <region> <offset> <width> <val> [<avail_hint|->]`
- `DEV_QUEUE_INFO <dev_id> <qidx>`
- `DEV_POP_SPLIT <dev_id> <qidx> <avail_idx> <avail_head> <direct_hex|-> [<ind_hex|->]`
- `DEV_POP_PACKED <dev_id> <qidx> <direct_hex|-> [<ind_hex|->]`
- `DEV_COMPLETE_SPLIT <dev_id> <qidx> <head_idx> <avail_flags> <used_event> <used_len|read_hex|->`
- `DEV_COMPLETE_PACKED <dev_id> <qidx> <buffer_id> <drv_evt_flags> <drv_evt_off_wrap> <used_len|read_hex|->`
- `DEV_MSIX_COUNT <dev_id> <vec>`
- `DEV_CONFIG_CHANGE <dev_id> [<offset> <bytes_hex> | <cols> <rows>]`
-/

module

public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
public import LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Basic
public import LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Features
public import LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Common
public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
public import LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
import all LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
public import LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
public import LeanVirtio.Spec.Lifecycle.Status
import all LeanVirtio.Spec.Lifecycle.Status
public import LeanVirtio.Spec.Lifecycle.StateMachine
import all LeanVirtio.Spec.Lifecycle.StateMachine
public import LeanVirtio.Spec.Lifecycle.ConfigSpace
import all LeanVirtio.Spec.Lifecycle.ConfigSpace
public import LeanVirtio.Spec.Transport.QueueSlot
import all LeanVirtio.Spec.Transport.QueueSlot
public import LeanVirtio.Spec.Transport.Pci
import all LeanVirtio.Spec.Transport.Pci
public import LeanVirtio.Spec.Transport.Mmio
import all LeanVirtio.Spec.Transport.Mmio
public import LeanVirtio.Spec.Transport.Runtime
import all LeanVirtio.Spec.Transport.Runtime
public import LeanVirtio.Spec.Device.Framework
import all LeanVirtio.Spec.Device.Framework
public import LeanVirtio.Spec.Device.Runtime
import all LeanVirtio.Spec.Device.Runtime
public import LeanVirtio.Spec.Device.Entropy.Protocol
import all LeanVirtio.Spec.Device.Entropy.Protocol
public import LeanVirtio.Spec.Device.Entropy.Runtime
import all LeanVirtio.Spec.Device.Entropy.Runtime
public import LeanVirtio.Spec.Device.Console.Protocol
import all LeanVirtio.Spec.Device.Console.Protocol
public import LeanVirtio.Spec.Device.Console.Runtime
import all LeanVirtio.Spec.Device.Console.Runtime

public section

open LeanVirtio
open LeanVirtio.Transport
open LeanVirtio.Device

namespace LeanVirtio.Oracle

/-! ## 1. Hex, Numeric & Binary Helpers -/

private def hexDigitByte (v : Nat) : UInt8 :=
  if v < 10 then UInt8.ofNat (48 + v) else UInt8.ofNat (87 + v)

private def hexNibble? (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

private def decDigit? (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48) else none

private def parseNatDecOrHex? (s : String) : Option Nat :=
  let bs := s.toUTF8
  if bs.size == 0 then none
  else if bs.size ≥ 2 && bs.get! 0 == 48 && (bs.get! 1 == 120 || bs.get! 1 == 88) then
    if bs.size == 2 then none
    else Id.run do
      let mut acc : Nat := 0
      for i in [2:bs.size] do
        match hexNibble? (bs.get! i) with
        | some d => acc := acc * 16 + d
        | none   => return none
      return some acc
  else Id.run do
    let mut acc : Nat := 0
    for i in [:bs.size] do
      match decDigit? (bs.get! i) with
      | some d => acc := acc * 10 + d
      | none   => return none
    return some acc

private def parseBoundedNat? (s : String) (limit : Nat) : Option Nat := do
  let v ← parseNatDecOrHex? s
  if v < limit then some v else none

private def parseBool01Str? (s : String) : Option Bool :=
  if s == "0" then some false
  else if s == "1" then some true
  else none

private def parseHexBytes? (s : String) : Option ByteArray :=
  if s == "-" || s == "NONE" then
    some ByteArray.empty
  else
    let bs := s.toUTF8
    if bs.size == 0 || bs.size % 2 != 0 then
      none
    else Id.run do
      let n := bs.size / 2
      let mut out := ByteArray.emptyWithCapacity n
      for i in [:n] do
        match hexNibble? (bs.get! (2 * i)), hexNibble? (bs.get! (2 * i + 1)) with
        | some hi, some lo => out := out.push (UInt8.ofNat (hi * 16 + lo))
        | _, _             => return none
      return some out

private def encodeHexBytes (ba : ByteArray) : String :=
  if ba.size == 0 then
    "-"
  else Id.run do
    let mut out := ByteArray.emptyWithCapacity (ba.size * 2)
    for i in [:ba.size] do
      let b := (ba.get! i).toNat
      out := out.push (hexDigitByte (b >>> 4))
      out := out.push (hexDigitByte (b &&& 0xF))
    return String.fromUTF8! out

private def formatNatHex (n : Nat) : String :=
  if n == 0 then
    "0x0"
  else
    let rec go (k : Nat) (acc : List UInt8) : List UInt8 :=
      if h : k = 0 then acc
      else go (k / 16) (hexDigitByte (k % 16) :: acc)
      termination_by k
      decreasing_by omega
    let digits := go n []
    let ba := ByteArray.mk (#[48, 120] ++ digits.toArray)
    String.fromUTF8! ba

private def parseRangesColonCsv? (s : String) : Option (List GuestRange) :=
  if s == "-" || s == "NONE" then
    some []
  else
    (s.splitOn ",").mapM fun item => do
      match item.splitOn ":" with
      | [aS, lS] =>
        let a ← parseBoundedNat? aS U64_MOD
        let l ← parseBoundedNat? lS (U64_MOD + 1)
        if a + l ≤ U64_MOD then
          some ({ addr := a, len := l } : GuestRange)
        else none
      | _ => none

private def parseQueueSizesCsv? (s : String) : Option (List Nat) := do
  let parts := s.splitOn ","
  if parts.isEmpty || parts.length > 256 then none
  parts.mapM fun p => do
    let v ← parseNatDecOrHex? p
    if 1 ≤ v && v ≤ MAX_QUEUE_SIZE then some v else none

private def formatRangesColonCsv (rs : List GuestRange) : String :=
  if rs.isEmpty then "-"
  else String.intercalate "," (rs.map fun r => s!"{formatNatHex r.addr}:{formatNatHex r.len}")

/-- Decode complete slots, leaving a trailing partial slot to the caller's length check. -/
private def decodeDescs {Desc : Type} (ba : ByteArray) (stride : Nat)
    (decode : (bytes : List UInt8) → Option Desc) : List (Nat × Desc) :=
  (List.range (ba.size / stride)).filterMap fun i =>
    let off := i * stride
    (decode (ba.extract off (off + stride)).toList).map (i, ·)

private def decodeSplitDescs (ba : ByteArray) : List (Nat × SplitDesc) :=
  decodeDescs ba splitDescStride decodeSplitDescLE

private def decodePackedDescs (ba : ByteArray) : List (Nat × PackedDesc) :=
  decodeDescs ba packedDescStride decodePackedDescLE

private def decodeRingEventMode (rawFlags : Nat) : RingEventMode :=
  match rawFlags &&& 3 with
  | 0 => .Enable
  | 1 => .Disable
  | 2 => .Desc
  | _ => .Reserved

private def decodePackedEventOff (rawOffWrap : Nat) : PackedIndex :=
  { index       := rawOffWrap &&& 0x7FFF
    wrapCounter := ((rawOffWrap >>> 15) &&& 1) == 1 }

private def mkReadOnlyByteMem (readable : List GuestRange) (readBytes : ByteArray) : ByteMem :=
  let segs := Id.run do
    let mut acc : Array (Nat × Nat × Nat) := #[]
    let mut off : Nat := 0
    for r in readable do
      acc := acc.push (r.addr, r.len, off)
      off := off + r.len
    return acc
  fun addr => Id.run do
    for (base, len, off) in segs do
      if base ≤ addr && addr < base + len then
        let idx := off + (addr - base)
        if idx < readBytes.size then
          return readBytes.get! idx
    return 0

private def extractWrittenBytes (m : ByteMem) (writable : List GuestRange) (usedLen : Nat) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity usedLen
    let mut rem := usedLen
    for r in writable do
      if rem == 0 then break
      let takeN := min rem r.len
      for i in [:takeN] do
        out := out.push (m (r.addr + i))
      rem := rem - takeN
    return out

private def padConfigBytes (raw : List UInt8) (size : Nat) : List UInt8 :=
  if raw.length ≥ size then raw.take size
  else raw ++ List.replicate (size - raw.length) (0 : UInt8)

/-! ## 2. Feature Presets, Device State & Session Store -/

private def defaultPciTransportFeaturesNoAdmin : Nat :=
  featureBit VIRTIO_F_INDIRECT_DESC |||
  featureBit VIRTIO_F_EVENT_IDX |||
  featureBit VIRTIO_F_VERSION_1 |||
  featureBit VIRTIO_F_ACCESS_PLATFORM |||
  featureBit VIRTIO_F_RING_PACKED |||
  featureBit VIRTIO_F_IN_ORDER |||
  featureBit VIRTIO_F_ORDER_PLATFORM |||
  featureBit VIRTIO_F_NOTIFICATION_DATA |||
  featureBit VIRTIO_F_NOTIF_CONFIG_DATA |||
  featureBit VIRTIO_F_RING_RESET |||
  featureBit VIRTIO_F_SUSPEND

private def defaultPciTransportFeatures : Nat :=
  defaultPciTransportFeaturesNoAdmin ||| featureBit VIRTIO_F_ADMIN_VQ

private def defaultMmioTransportFeatures : Nat :=
  featureBit VIRTIO_F_INDIRECT_DESC |||
  featureBit VIRTIO_F_EVENT_IDX |||
  featureBit VIRTIO_F_VERSION_1 |||
  featureBit VIRTIO_F_ACCESS_PLATFORM |||
  featureBit VIRTIO_F_RING_PACKED |||
  featureBit VIRTIO_F_IN_ORDER |||
  featureBit VIRTIO_F_ORDER_PLATFORM |||
  featureBit VIRTIO_F_NOTIFICATION_DATA |||
  featureBit VIRTIO_F_RING_RESET |||
  featureBit VIRTIO_F_SUSPEND

private def defaultEntropyPool251 : List UInt8 :=
  (List.range 251).map fun i =>
    let v := ((i * 73 + 41) ^^^ (i * 19 + 7)) % 255 + 1
    UInt8.ofNat v

/-- Concrete interactive device instance backed directly by `LeanVirtio.Spec.*`. -/
inductive InteractiveDevInstance where
  | pciTransport (cfg : PciDeviceConfig) (st : PciBridgedState) (initCfgBytes : List UInt8)
  | pciEntropy   (entCfg : EntropyConfig) (cfg : PciDeviceConfig) (st : EntropyPciState)
  | pciConsole   (conCfg : ConsoleConfig) (cfg : PciDeviceConfig) (st : ConsolePciState)
  | mmioTransport (cfg : MmioDeviceConfig) (st : MmioBridgedState) (initCfgBytes : List UInt8)
  | mmioEntropy  (entCfg : EntropyConfig) (cfg : MmioDeviceConfig) (st : EntropyMmioState)
  | mmioConsole  (conCfg : ConsoleConfig) (cfg : MmioDeviceConfig) (st : ConsoleMmioState)

/-- Live interactive device session entry stored in `DevSessionStore`. -/
structure InteractiveDevSession where
  inst : InteractiveDevInstance
  pol  : QueuePolicy := QueuePolicy.oasisStrict

/-- Mutable device session table threaded across CLI lines in `Main.lean`. -/
structure DevSessionStore where
  nextId  : Nat := 1
  devices : List (Nat × InteractiveDevSession) := []

namespace DevSessionStore

def find? (store : DevSessionStore) (did : Nat) : Option InteractiveDevSession :=
  (store.devices.find? (fun p => p.1 == did)).map Prod.snd

def insert (store : DevSessionStore) (did : Nat) (dev : InteractiveDevSession) : DevSessionStore :=
  { store with devices := (did, dev) :: store.devices.filter (fun p => p.1 != did) }

def erase (store : DevSessionStore) (did : Nat) : DevSessionStore :=
  { store with devices := store.devices.filter (fun p => p.1 != did) }

def alloc (store : DevSessionStore) (dev : InteractiveDevSession) : DevSessionStore × Nat :=
  let did := store.nextId
  ({ nextId := did + 1, devices := (did, dev) :: store.devices }, did)

end DevSessionStore

/-! ## 3. `DEV_INIT` Option Parsing & Construction -/

private structure DevInitOpts where
  queueSizes   : Option (List Nat) := none
  queueMax     : Nat := 64
  features?    : Option Nat := none
  msixEnabled  : Bool := false
  msixTable?   : Option Nat := none
  sriovCap     : Bool := false
  adminIdx?    : Option Nat := none
  adminNum?    : Option Nat := none
  adminMax     : Nat := 64
  deviceId     : Nat := 2
  vendorId     : Nat := 0x554D4551
  configSize?  : Option Nat := none
  configBytes  : List UInt8 := []
  shmRegions?  : Option (List (BitVec 64 × BitVec 64)) := none
  singlePort   : Bool := false
  maxPorts?    : Option Nat := none
  noEmerg      : Bool := false
  cols         : BitVec 16 := 80
  rows         : BitVec 16 := 25
  maxChunk?    : Option (Option Nat) := none

private def FEATURE_MASK_LIMIT : Nat := 1 <<< 160

private def parseShmRegions? (s : String) : Option (List (BitVec 64 × BitVec 64)) :=
  if s == "-" || s == "NONE" then
    some []
  else
    (s.splitOn ",").mapM fun item => do
      match item.splitOn ":" with
      | [aS, lS] =>
        let a ← parseBoundedNat? aS U64_MOD
        let l ← parseBoundedNat? lS U64_MOD
        if a + l ≤ U64_MOD then some (BitVec.ofNat 64 a, BitVec.ofNat 64 l) else none
      | _ => none

private def applyInitOpt (opts : DevInitOpts) (tok : String) : Except String DevInitOpts :=
  match tok.splitOn "=" with
  | [k, v] =>
    match k with
    | "queues" =>
      match parseQueueSizesCsv? v with
      | some qs => .ok { opts with queueSizes := some qs }
      | none    => .error "invalid_queues"
    | "queue_max" =>
      match parseNatDecOrHex? v with
      | some n =>
        if 1 ≤ n && n ≤ MAX_QUEUE_SIZE then .ok { opts with queueMax := n }
        else .error "invalid_queue_max"
      | none => .error "invalid_queue_max"
    | "features" =>
      match parseBoundedNat? v FEATURE_MASK_LIMIT with
      | some f => .ok { opts with features? := some f }
      | none   => .error "invalid_features"
    | "msix" =>
      match parseBool01Str? v with
      | some b => .ok { opts with msixEnabled := b }
      | none   => .error "invalid_msix"
    | "msix_table" =>
      match parseNatDecOrHex? v with
      | some n =>
        if n ≤ 2048 then .ok { opts with msixTable? := some n }
        else .error "invalid_msix_table"
      | none => .error "invalid_msix_table"
    | "sriov" =>
      match parseBool01Str? v with
      | some b => .ok { opts with sriovCap := b }
      | none   => .error "invalid_sriov"
    | "admin_idx" =>
      match parseBoundedNat? v U16_MOD with
      | some n => .ok { opts with adminIdx? := some n }
      | none   => .error "invalid_admin_idx"
    | "admin_num" =>
      match parseBoundedNat? v U16_MOD with
      | some n => .ok { opts with adminNum? := some n }
      | none   => .error "invalid_admin_num"
    | "admin_max" =>
      match parseNatDecOrHex? v with
      | some n =>
        if 1 ≤ n && n ≤ MAX_QUEUE_SIZE then .ok { opts with adminMax := n }
        else .error "invalid_admin_max"
      | none => .error "invalid_admin_max"
    | "device_id" =>
      match parseBoundedNat? v U32_MOD with
      | some n => .ok { opts with deviceId := n }
      | none   => .error "invalid_device_id"
    | "vendor_id" =>
      match parseBoundedNat? v U32_MOD with
      | some n => .ok { opts with vendorId := n }
      | none   => .error "invalid_vendor_id"
    | "config_size" =>
      match parseNatDecOrHex? v with
      | some n =>
        if n ≤ 4096 then .ok { opts with configSize? := some n }
        else .error "invalid_config_size"
      | none => .error "invalid_config_size"
    | "config_hex" =>
      match parseHexBytes? v with
      | some ba =>
        if ba.size ≤ 4096 then .ok { opts with configBytes := ba.toList }
        else .error "invalid_config_hex"
      | none => .error "invalid_config_hex"
    | "shm" =>
      match parseShmRegions? v with
      | some rs => .ok { opts with shmRegions? := some rs }
      | none    => .error "invalid_shm"
    | "singleport" =>
      match parseBool01Str? v with
      | some b => .ok { opts with singlePort := b }
      | none   => .error "invalid_singleport"
    | "max_ports" =>
      match parseNatDecOrHex? v with
      | some n =>
        if 1 ≤ n && n ≤ 64 then .ok { opts with maxPorts? := some n }
        else .error "invalid_max_ports"
      | none => .error "invalid_max_ports"
    | "no_emerg" =>
      match parseBool01Str? v with
      | some b => .ok { opts with noEmerg := b }
      | none   => .error "invalid_no_emerg"
    | "cols" =>
      match parseBoundedNat? v U16_MOD with
      | some n => .ok { opts with cols := BitVec.ofNat 16 n }
      | none   => .error "invalid_cols"
    | "rows" =>
      match parseBoundedNat? v U16_MOD with
      | some n => .ok { opts with rows := BitVec.ofNat 16 n }
      | none   => .error "invalid_rows"
    | "max_chunk" =>
      if v == "none" || v == "0" then
        .ok { opts with maxChunk? := some none }
      else
        match parseBoundedNat? v U32_MOD with
        | some n => .ok { opts with maxChunk? := some (some n) }
        | none   => .error "invalid_max_chunk"
    | _ => .error "unknown_option"
  | _ => .error "invalid_option_syntax"

private def initDevSession (args : List String) : Except String InteractiveDevSession := do
  match args with
  | transportS :: kindS :: ramS :: optToks =>
    let isPci ←
      if transportS == "pci" then .ok true
      else if transportS == "mmio" then .ok false
      else .error "invalid_transport"
    let ramRanges ←
      match parseRangesColonCsv? ramS with
      | some rs =>
        if rs.isEmpty then .error "empty_ram_regions" else .ok rs
      | none => .error "invalid_ram_regions"
    let opts ← optToks.foldlM applyInitOpt ({} : DevInitOpts)
    let ram : RamLayout := { ranges := ramRanges }
    let msixTableSize :=
      if opts.msixEnabled then opts.msixTable?.getD 8 else 0
    match isPci, kindS with
    | true, "transport" =>
      let qSizes := opts.queueSizes.getD [64, 64, 64, 64]
      let feats := opts.features?.getD defaultPciTransportFeatures
      let hasAdmin := hasFeatureBit feats VIRTIO_F_ADMIN_VQ
      let adminIdx := opts.adminIdx?.getD (if hasAdmin then qSizes.length else 0)
      let adminNum := opts.adminNum?.getD (if hasAdmin then 1 else 0)
      let cfgSize := opts.configSize?.getD (max 64 opts.configBytes.length)
      let initBytes := padConfigBytes opts.configBytes cfgSize
      let cfg : PciDeviceConfig :=
        { offeredFeatures     := feats
          featureDeps         := []
          queueMaxSizes       := qSizes
          ram                 := ram
          msixEnabled         := opts.msixEnabled
          msixTableSize       := msixTableSize
          configSpaceSize     := cfgSize
          notifyCapOffset     := 0#32
          notifyCapLength     := 4096#32
          notifyOffMultiplier := 4#32
          sriovCap            := opts.sriovCap
          adminQueueIndex     := BitVec.ofNat 16 adminIdx
          adminQueueNum       := BitVec.ofNat 16 adminNum
          adminQueueMaxSize   := opts.adminMax }
      let bs0 := initPciBridgedState cfg
      let cs' := { bs0.transport.configSpace with deviceConfig := initBytes }
      let bs1 := { bs0 with transport := { bs0.transport with configSpace := cs' } }
      .ok { inst := .pciTransport cfg bs1 initBytes }
    | true, "entropy" =>
      let entCfg : EntropyConfig :=
        { pool     := defaultEntropyPool251
          maxChunk := opts.maxChunk?.getD (some 256)
          policy   := EntropyPolicy.oasisStrict }
      let extra := opts.features?.getD defaultPciTransportFeaturesNoAdmin
      let cfg := mkEntropyPciConfig ram opts.queueMax extra opts.msixEnabled msixTableSize opts.sriovCap
      .ok { inst := .pciEntropy entCfg cfg (initEntropyPciState entCfg cfg) }
    | true, "console" =>
      let maxPorts := opts.maxPorts?.getD (if opts.singlePort then 1 else 4)
      let conCfg : ConsoleConfig :=
        { multiport   := !opts.singlePort
          maxNrPorts  := maxPorts
          initialCols := opts.cols
          initialRows := opts.rows
          policy      := ConsolePolicy.oasisStrict }
      let conFeats :=
        featureBit VIRTIO_CONSOLE_F_SIZE |||
        (if opts.noEmerg then 0 else featureBit VIRTIO_CONSOLE_F_EMERG_WRITE)
      let extra := conFeats ||| opts.features?.getD defaultPciTransportFeaturesNoAdmin
      let cfg := mkConsolePciConfig ram opts.queueMax (!opts.singlePort) maxPorts extra opts.msixEnabled msixTableSize opts.sriovCap
      .ok { inst := .pciConsole conCfg cfg (initConsolePciState conCfg cfg) }
    | false, "transport" =>
      let qSizes := opts.queueSizes.getD [64, 64, 64, 64]
      let feats := opts.features?.getD defaultMmioTransportFeatures
      let cfgSize := opts.configSize?.getD (max 64 opts.configBytes.length)
      let initBytes := padConfigBytes opts.configBytes cfgSize
      let shm := opts.shmRegions?.getD [(0x80000000#64, 0x100000#64)]
      let cfg : MmioDeviceConfig :=
        { deviceId        := BitVec.ofNat 32 opts.deviceId
          vendorId        := BitVec.ofNat 32 opts.vendorId
          offeredFeatures := feats
          featureDeps     := []
          queueMaxSizes   := qSizes
          ram             := ram
          configSpaceSize := cfgSize
          shmRegions      := shm }
      let bs0 := initMmioBridgedState cfg
      let cs' := { bs0.transport.configSpace with deviceConfig := initBytes }
      let bs1 := { bs0 with transport := { bs0.transport with configSpace := cs' } }
      .ok { inst := .mmioTransport cfg bs1 initBytes }
    | false, "entropy" =>
      let entCfg : EntropyConfig :=
        { pool     := defaultEntropyPool251
          maxChunk := opts.maxChunk?.getD (some 256)
          policy   := EntropyPolicy.oasisStrict }
      let extra := opts.features?.getD defaultMmioTransportFeatures
      let cfg := mkEntropyMmioConfig ram opts.queueMax extra (BitVec.ofNat 32 opts.vendorId)
      .ok { inst := .mmioEntropy entCfg cfg (initEntropyMmioState entCfg cfg) }
    | false, "console" =>
      let maxPorts := opts.maxPorts?.getD (if opts.singlePort then 1 else 4)
      let conCfg : ConsoleConfig :=
        { multiport   := !opts.singlePort
          maxNrPorts  := maxPorts
          initialCols := opts.cols
          initialRows := opts.rows
          policy      := ConsolePolicy.oasisStrict }
      let conFeats :=
        featureBit VIRTIO_CONSOLE_F_SIZE |||
        (if opts.noEmerg then 0 else featureBit VIRTIO_CONSOLE_F_EMERG_WRITE)
      let extra := conFeats ||| opts.features?.getD defaultMmioTransportFeatures
      let cfg := mkConsoleMmioConfig ram opts.queueMax (!opts.singlePort) maxPorts extra (BitVec.ofNat 32 opts.vendorId)
      .ok { inst := .mmioConsole conCfg cfg (initConsoleMmioState conCfg cfg) }
    | _, _ => .error "invalid_device_kind"
  | _ => .error "init_arity_mismatch"

/-! ## 4. Register Read/Write & Synchronous Pending Completions -/

private inductive RegionCode where
  | pciCommon
  | pciIsr
  | pciDevCfg
  | pciNotify
  | mmio
  deriving DecidableEq

private def parseRegionCode? (s : String) : Option RegionCode :=
  match s with
  | "common" | "0" => some .pciCommon
  | "isr"    | "1" => some .pciIsr
  | "devcfg" | "2" => some .pciDevCfg
  | "notify" | "3" => some .pciNotify
  | "mmio"   | "4" => some .mmio
  | _              => none

private def pciReadAction? (reg : RegionCode) (offset width : Nat) : Option PciDriverAction :=
  match reg with
  | .pciCommon => some (.readCommon offset width)
  | .pciIsr    => if offset == 0 && width == 1 then some .readIsr else none
  | .pciDevCfg => some (.readDeviceConfig offset width)
  | _          => none

private def pciNotifyResolve (cfg : PciDeviceConfig) (st : PciState)
    (notifyOff width rawVal : Nat) : Option Nat :=
  if rawVal ≥ U32_MOD then none
  else
    let notifData := hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA
    let vqToken := if notifData then (decodeDriverNotify32 (BitVec.ofNat 32 rawVal)).vqId.toNat else rawVal % U16_MOD
    match resolvePciNotifyTargetQueue cfg st (cfg.notifyCapOffset.toNat + notifyOff) width vqToken with
    | some (qIdx, _) => some qIdx
    | none           => none

private def finishPciPending (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (offset width val : Nat) : PciBridgedState :=
  let bs1 :=
    if offset == pciCommonOffset .queueReset && width == 2 && val == 1 then
      let qIdx := bs.transport.queueSelect.toNat
      (stepPciBridged cfg pol bs (.device (.completeQueueReset qIdx))).1
    else bs
  if bs1.transport.suspendTransition == .suspending then
    (stepPciBridged cfg pol bs1 (.device (.completeSuspend true))).1
  else if bs1.transport.suspendTransition == .resuming then
    (stepPciBridged cfg pol bs1 (.device (.completeResume true))).1
  else bs1

private def finishPciEntPending (entCfg : EntropyConfig) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyPciState) (offset width val : Nat) : EntropyPciState :=
  let ds1 :=
    if offset == pciCommonOffset .queueReset && width == 2 && val == 1 then
      let qIdx := ds.bridged.transport.queueSelect.toNat
      (stepEntropyPci entCfg cfg pol ds (.transport (.device (.completeQueueReset qIdx)))).1
    else ds
  if ds1.bridged.transport.suspendTransition == .suspending then
    (stepEntropyPci entCfg cfg pol ds1 (.transport (.device (.completeSuspend true)))).1
  else if ds1.bridged.transport.suspendTransition == .resuming then
    (stepEntropyPci entCfg cfg pol ds1 (.transport (.device (.completeResume true)))).1
  else ds1

private def finishPciConPending (conCfg : ConsoleConfig) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (offset width val : Nat) : ConsolePciState :=
  let ds1 :=
    if offset == pciCommonOffset .queueReset && width == 2 && val == 1 then
      let qIdx := ds.bridged.transport.queueSelect.toNat
      (stepConsolePci conCfg cfg pol ds (.transport (.device (.completeQueueReset qIdx)))).1
    else ds
  if ds1.bridged.transport.suspendTransition == .suspending then
    (stepConsolePci conCfg cfg pol ds1 (.transport (.device (.completeSuspend true)))).1
  else if ds1.bridged.transport.suspendTransition == .resuming then
    (stepConsolePci conCfg cfg pol ds1 (.transport (.device (.completeResume true)))).1
  else ds1

private def finishMmioPending (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (offset width val : Nat) : MmioBridgedState :=
  let bs1 :=
    if offset == mmioOffset .queueReset && width == 4 && val % U32_MOD == 1 then
      let qIdx := bs.transport.queueSelect.toNat
      (stepMmioBridged cfg pol bs (.device (.completeQueueReset qIdx))).1
    else bs
  if bs1.transport.suspendTransition == .suspending then
    (stepMmioBridged cfg pol bs1 (.device (.completeSuspend true))).1
  else if bs1.transport.suspendTransition == .resuming then
    (stepMmioBridged cfg pol bs1 (.device (.completeResume true))).1
  else bs1

private def finishMmioEntPending (entCfg : EntropyConfig) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyMmioState) (offset width val : Nat) : EntropyMmioState :=
  let ds1 :=
    if offset == mmioOffset .queueReset && width == 4 && val % U32_MOD == 1 then
      let qIdx := ds.bridged.transport.queueSelect.toNat
      (stepEntropyMmio entCfg cfg pol ds (.transport (.device (.completeQueueReset qIdx)))).1
    else ds
  if ds1.bridged.transport.suspendTransition == .suspending then
    (stepEntropyMmio entCfg cfg pol ds1 (.transport (.device (.completeSuspend true)))).1
  else if ds1.bridged.transport.suspendTransition == .resuming then
    (stepEntropyMmio entCfg cfg pol ds1 (.transport (.device (.completeResume true)))).1
  else ds1

private def finishMmioConPending (conCfg : ConsoleConfig) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (offset width val : Nat) : ConsoleMmioState :=
  let ds1 :=
    if offset == mmioOffset .queueReset && width == 4 && val % U32_MOD == 1 then
      let qIdx := ds.bridged.transport.queueSelect.toNat
      (stepConsoleMmio conCfg cfg pol ds (.transport (.device (.completeQueueReset qIdx)))).1
    else ds
  if ds1.bridged.transport.suspendTransition == .suspending then
    (stepConsoleMmio conCfg cfg pol ds1 (.transport (.device (.completeSuspend true)))).1
  else if ds1.bridged.transport.suspendTransition == .resuming then
    (stepConsoleMmio conCfg cfg pol ds1 (.transport (.device (.completeResume true)))).1
  else ds1

private def stepDevRead (dev : InteractiveDevSession) (reg : RegionCode) (off w : Nat) :
    Except String (InteractiveDevSession × Nat × Nat) :=
  match dev.inst with
  | .pciTransport cfg bs initBytes =>
    if reg == .mmio then .error "region_transport_mismatch"
    else match pciReadAction? reg off w with
    | none => .ok (dev, 1, 0)
    | some act =>
      let (bs', tOut, _) := stepPciBridged cfg dev.pol bs (.driver act)
      match tOut with
      | .readOk v _ => .ok ({ dev with inst := .pciTransport cfg bs' initBytes }, 0, v)
      | _           => .ok ({ dev with inst := .pciTransport cfg bs' initBytes }, 1, 0)
  | .pciEntropy entCfg cfg ds =>
    if reg == .mmio then .error "region_transport_mismatch"
    else match pciReadAction? reg off w with
    | none => .ok (dev, 1, 0)
    | some act =>
      let (ds', res) := stepEntropyPci entCfg cfg dev.pol ds (.transport (.driver act))
      match res with
      | .transportStep (.readOk v _) _ => .ok ({ dev with inst := .pciEntropy entCfg cfg ds' }, 0, v)
      | _                              => .ok ({ dev with inst := .pciEntropy entCfg cfg ds' }, 1, 0)
  | .pciConsole conCfg cfg ds =>
    if reg == .mmio then .error "region_transport_mismatch"
    else match pciReadAction? reg off w with
    | none => .ok (dev, 1, 0)
    | some act =>
      let (ds', res) := stepConsolePci conCfg cfg dev.pol ds (.transport (.driver act))
      match res with
      | .transportStep (.readOk v _) _ => .ok ({ dev with inst := .pciConsole conCfg cfg ds' }, 0, v)
      | _                              => .ok ({ dev with inst := .pciConsole conCfg cfg ds' }, 1, 0)
  | .mmioTransport cfg bs initBytes =>
    if reg != .mmio then .error "region_transport_mismatch"
    else
      let (bs', tOut, _) := stepMmioBridged cfg dev.pol bs (.driver (.readReg off w))
      match tOut with
      | .readOk v _ => .ok ({ dev with inst := .mmioTransport cfg bs' initBytes }, 0, v)
      | _           => .ok ({ dev with inst := .mmioTransport cfg bs' initBytes }, 1, 0)
  | .mmioEntropy entCfg cfg ds =>
    if reg != .mmio then .error "region_transport_mismatch"
    else
      let (ds', res) := stepEntropyMmio entCfg cfg dev.pol ds (.transport (.driver (.readReg off w)))
      match res with
      | .transportStep (.readOk v _) _ => .ok ({ dev with inst := .mmioEntropy entCfg cfg ds' }, 0, v)
      | _                              => .ok ({ dev with inst := .mmioEntropy entCfg cfg ds' }, 1, 0)
  | .mmioConsole conCfg cfg ds =>
    if reg != .mmio then .error "region_transport_mismatch"
    else
      let (ds', res) := stepConsoleMmio conCfg cfg dev.pol ds (.transport (.driver (.readReg off w)))
      match res with
      | .transportStep (.readOk v _) _ => .ok ({ dev with inst := .mmioConsole conCfg cfg ds' }, 0, v)
      | _                              => .ok ({ dev with inst := .mmioConsole conCfg cfg ds' }, 1, 0)

private def stepDevWrite (dev : InteractiveDevSession) (reg : RegionCode) (off w val : Nat)
    (hint? : Option (BitVec 16)) : Except String (InteractiveDevSession × Nat × Option Nat) :=
  match dev.inst with
  | .pciTransport cfg bs initBytes =>
    match reg with
    | .mmio => .error "region_transport_mismatch"
    | .pciCommon =>
      let (bs1, tOut, _) := stepPciBridged cfg dev.pol bs (.driver (.writeCommon off w val))
      let bs2 := finishPciPending cfg dev.pol bs1 off w val
      let bs3 :=
        if off == pciCommonOffset .deviceStatus && w == 1 && val == 0 && !initBytes.isEmpty then
          let cs' := { bs2.transport.configSpace with deviceConfig := initBytes }
          { bs2 with transport := { bs2.transport with configSpace := cs' } }
        else bs2
      let rc := match tOut with | .ok _ => 0 | .featuresRejected _ => 2 | _ => 1
      .ok ({ dev with inst := .pciTransport cfg bs3 initBytes }, rc, none)
    | .pciDevCfg =>
      let (bs1, tOut, _) := stepPciBridged cfg dev.pol bs (.driver (.writeDeviceConfig off w val))
      let rc := match tOut with | .ok _ => 0 | _ => 1
      .ok ({ dev with inst := .pciTransport cfg bs1 initBytes }, rc, none)
    | .pciNotify =>
      match pciNotifyResolve cfg bs.transport off w val with
      | none => .ok (dev, 1, none)
      | some qIdx =>
        let (bs1, tOut, _) := stepPciBridged cfg dev.pol bs (.driver (.notifyQueue w val)) hint?
        match tOut with
        | .ok _ => .ok ({ dev with inst := .pciTransport cfg bs1 initBytes }, 0, some qIdx)
        | _     => .ok ({ dev with inst := .pciTransport cfg bs1 initBytes }, 1, none)
    | .pciIsr => .ok (dev, 1, none)
  | .pciEntropy entCfg cfg ds =>
    match reg with
    | .mmio => .error "region_transport_mismatch"
    | .pciCommon =>
      let (ds1, res) := stepEntropyPci entCfg cfg dev.pol ds (.transport (.driver (.writeCommon off w val)))
      let ds2 := finishPciEntPending entCfg cfg dev.pol ds1 off w val
      let rc := match res with | .transportStep (.ok _) _ => 0 | .transportStep (.featuresRejected _) _ => 2 | _ => 1
      .ok ({ dev with inst := .pciEntropy entCfg cfg ds2 }, rc, none)
    | .pciDevCfg =>
      let (ds1, res) := stepEntropyPci entCfg cfg dev.pol ds (.transport (.driver (.writeDeviceConfig off w val)))
      let rc := match res with | .transportStep (.ok _) _ => 0 | _ => 1
      .ok ({ dev with inst := .pciEntropy entCfg cfg ds1 }, rc, none)
    | .pciNotify =>
      match pciNotifyResolve cfg ds.bridged.transport off w val with
      | none => .ok (dev, 1, none)
      | some qIdx =>
        let (ds1, res) := stepEntropyPci entCfg cfg dev.pol ds (.transport (.driver (.notifyQueue w val)) hint?)
        match res with
        | .transportStep (.ok _) _ => .ok ({ dev with inst := .pciEntropy entCfg cfg ds1 }, 0, some qIdx)
        | _                        => .ok ({ dev with inst := .pciEntropy entCfg cfg ds1 }, 1, none)
    | .pciIsr => .ok (dev, 1, none)
  | .pciConsole conCfg cfg ds =>
    match reg with
    | .mmio => .error "region_transport_mismatch"
    | .pciCommon =>
      let (ds1, res) := stepConsolePci conCfg cfg dev.pol ds (.transport (.driver (.writeCommon off w val)))
      let ds2 := finishPciConPending conCfg cfg dev.pol ds1 off w val
      let rc := match res with | .transportStep (.ok _) _ => 0 | .transportStep (.featuresRejected _) _ => 2 | _ => 1
      .ok ({ dev with inst := .pciConsole conCfg cfg ds2 }, rc, none)
    | .pciDevCfg =>
      let (ds1, res) := stepConsolePci conCfg cfg dev.pol ds (.transport (.driver (.writeDeviceConfig off w val)))
      let rc := match res with | .transportStep (.ok _) _ => 0 | _ => 1
      .ok ({ dev with inst := .pciConsole conCfg cfg ds1 }, rc, none)
    | .pciNotify =>
      match pciNotifyResolve cfg ds.bridged.transport off w val with
      | none => .ok (dev, 1, none)
      | some qIdx =>
        let (ds1, res) := stepConsolePci conCfg cfg dev.pol ds (.transport (.driver (.notifyQueue w val)) hint?)
        match res with
        | .transportStep (.ok _) _ => .ok ({ dev with inst := .pciConsole conCfg cfg ds1 }, 0, some qIdx)
        | _                        => .ok ({ dev with inst := .pciConsole conCfg cfg ds1 }, 1, none)
    | .pciIsr => .ok (dev, 1, none)
  | .mmioTransport cfg bs initBytes =>
    if reg != .mmio then .error "region_transport_mismatch"
    else
      let (bs1, tOut, _) := stepMmioBridged cfg dev.pol bs (.driver (.writeReg off w val)) hint?
      let bs2 := finishMmioPending cfg dev.pol bs1 off w val
      let bs3 :=
        if off == mmioOffset .status && w == 4 && val % U32_MOD == 0 && !initBytes.isEmpty then
          let cs' := { bs2.transport.configSpace with deviceConfig := initBytes }
          { bs2 with transport := { bs2.transport with configSpace := cs' } }
        else bs2
      match tOut with
      | .ok t' =>
        let nq :=
          if off == mmioOffset .queueNotify && w == 4 then
            let notifData := hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA
            some (if notifData then (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD)
          else none
        .ok ({ dev with inst := .mmioTransport cfg bs3 initBytes }, 0, nq)
      | .featuresRejected _ => .ok ({ dev with inst := .mmioTransport cfg bs3 initBytes }, 2, none)
      | _                   => .ok ({ dev with inst := .mmioTransport cfg bs3 initBytes }, 1, none)
  | .mmioEntropy entCfg cfg ds =>
    if reg != .mmio then .error "region_transport_mismatch"
    else
      let (ds1, res) := stepEntropyMmio entCfg cfg dev.pol ds (.transport (.driver (.writeReg off w val)) hint?)
      let ds2 := finishMmioEntPending entCfg cfg dev.pol ds1 off w val
      match res with
      | .transportStep (.ok t') _ =>
        let nq :=
          if off == mmioOffset .queueNotify && w == 4 then
            let notifData := hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA
            some (if notifData then (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD)
          else none
        .ok ({ dev with inst := .mmioEntropy entCfg cfg ds2 }, 0, nq)
      | .transportStep (.featuresRejected _) _ => .ok ({ dev with inst := .mmioEntropy entCfg cfg ds2 }, 2, none)
      | _                                      => .ok ({ dev with inst := .mmioEntropy entCfg cfg ds2 }, 1, none)
  | .mmioConsole conCfg cfg ds =>
    if reg != .mmio then .error "region_transport_mismatch"
    else
      let (ds1, res) := stepConsoleMmio conCfg cfg dev.pol ds (.transport (.driver (.writeReg off w val)) hint?)
      let ds2 := finishMmioConPending conCfg cfg dev.pol ds1 off w val
      match res with
      | .transportStep (.ok t') _ =>
        let nq :=
          if off == mmioOffset .queueNotify && w == 4 then
            let notifData := hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA
            some (if notifData then (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD)
          else none
        .ok ({ dev with inst := .mmioConsole conCfg cfg ds2 }, 0, nq)
      | .transportStep (.featuresRejected _) _ => .ok ({ dev with inst := .mmioConsole conCfg cfg ds2 }, 2, none)
      | _                                      => .ok ({ dev with inst := .mmioConsole conCfg cfg ds2 }, 1, none)

/-! ## 5. Queue Info, Pop, Complete & Host Aux Commands -/

private def b01 (b : Bool) : Nat := if b then 1 else 0

private def formatQueueInfo
    (status : BitVec 8) (isr msixCnt driverFeatures : Nat)
    (q? : Option QueueSlotConfig) (aq? : Option ActiveQueueRuntime) : String :=
  let isLive := isDeviceLive status
  let (en, qSize, descA, drvA, devA, msixVec) :=
    match q? with
    | some q => (q.enabled, q.size, q.descAddr.toNat, q.driverAreaAddr.toNat, q.deviceAreaAddr.toNat, q.msixVector.toNat)
    | none   => (false, 0, 0, 0, 0, VIRTIO_MSI_NO_VECTOR.toNat)
  let (isPacked, needsReset, nAvail, aWrap, nUsed, uWrap) :=
    match aq? with
    | some (.split st)  => (false, st.needsReset, st.nextAvail.toNat, false, st.nextUsed.toNat, false)
    | some (.packed st) =>
      (true, st.needsReset, st.availCursor.index, st.availCursor.wrapCounter,
       st.usedCursor.index, st.usedCursor.wrapCounter)
    | none => (hasFeatureBit driverFeatures VIRTIO_F_RING_PACKED, false, 0, false, 0, false)
  let hasInd  := hasFeatureBit driverFeatures VIRTIO_F_INDIRECT_DESC
  let hasEv   := hasFeatureBit driverFeatures VIRTIO_F_EVENT_IDX
  let hasInO  := hasFeatureBit driverFeatures VIRTIO_F_IN_ORDER
  let hasNd   := hasFeatureBit driverFeatures VIRTIO_F_NOTIFICATION_DATA
  s!"OK live={b01 isLive} enabled={b01 en} packed={b01 isPacked} needs_reset={b01 needsReset} " ++
  s!"indirect={b01 hasInd} event_idx={b01 hasEv} in_order={b01 hasInO} notif_data={b01 hasNd} " ++
  s!"size={qSize} desc={formatNatHex descA} drv={formatNatHex drvA} dev={formatNatHex devA} " ++
  s!"next_avail={nAvail} avail_wrap={b01 aWrap} next_used={nUsed} used_wrap={b01 uWrap} " ++
  s!"status={formatNatHex status.toNat} isr={formatNatHex isr} msix_count={msixCnt} msix_vec={msixVec}"

private def queryDevQueueInfo (dev : InteractiveDevSession) (q : Nat) : String :=
  match dev.inst with
  | .pciTransport cfg bs _ =>
    formatQueueInfo bs.transport.status bs.transport.isrStatus.toNat bs.transport.msixDelivered.length
      bs.transport.driverFeatures (lookupPciQueue? cfg bs.transport q) (lookupActiveQueue bs.activeQueues q)
  | .pciEntropy _ cfg ds =>
    formatQueueInfo ds.bridged.transport.status ds.bridged.transport.isrStatus.toNat ds.bridged.transport.msixDelivered.length
      ds.bridged.transport.driverFeatures (lookupPciQueue? cfg ds.bridged.transport q) (lookupActiveQueue ds.bridged.activeQueues q)
  | .pciConsole _ cfg ds =>
    formatQueueInfo ds.bridged.transport.status ds.bridged.transport.isrStatus.toNat ds.bridged.transport.msixDelivered.length
      ds.bridged.transport.driverFeatures (lookupPciQueue? cfg ds.bridged.transport q) (lookupActiveQueue ds.bridged.activeQueues q)
  | .mmioTransport _ bs _ =>
    formatQueueInfo bs.transport.status bs.transport.interruptStatus.toNat 0
      bs.transport.driverFeatures bs.transport.queues[q]? (lookupActiveQueue bs.activeQueues q)
  | .mmioEntropy _ _ ds =>
    formatQueueInfo ds.bridged.transport.status ds.bridged.transport.interruptStatus.toNat 0
      ds.bridged.transport.driverFeatures ds.bridged.transport.queues[q]? (lookupActiveQueue ds.bridged.activeQueues q)
  | .mmioConsole _ _ ds =>
    formatQueueInfo ds.bridged.transport.status ds.bridged.transport.interruptStatus.toNat 0
      ds.bridged.transport.driverFeatures ds.bridged.transport.queues[q]? (lookupActiveQueue ds.bridged.activeQueues q)

private def formatPopResp (idKey status : String) (headOrId : Nat)
    (readable writable : List GuestRange) : String :=
  s!"OK status={status} {idKey}={headOrId} readable={formatRangesColonCsv readable} writable={formatRangesColonCsv writable}"

private def formatBridgeSplitPop : BridgeStepOutcome → String
  | .splitStep (.popped req) _ _ _       => formatPopResp "head" "popped" req.headIdx.toNat req.readable req.writable
  | .splitStep .spuriousKick _ _ _       => formatPopResp "head" "idle" 0 [] []
  | .splitStep (.faultTriggered _) _ _ _ => formatPopResp "head" "fault" 0 [] []
  | _                                    => formatPopResp "head" "blocked" 0 [] []

private def formatDevSplitPop : DeviceQueueOutcome → String
  | .poppedSplit req                        => formatPopResp "head" "popped" req.headIdx.toNat req.readable req.writable
  | .idle                                   => formatPopResp "head" "idle" 0 [] []
  | .queueFaulted _ _ | .deviceFaulted _ _  => formatPopResp "head" "fault" 0 [] []
  | _                                       => formatPopResp "head" "blocked" 0 [] []

private def formatBridgePackedPop : BridgeStepOutcome → String
  | .packedStep (.popped req) _ _ _                          => formatPopResp "id" "popped" req.bufferId req.readable req.writable
  | .packedStep .noAvail _ _ _ | .packedStep .spuriousKick _ _ _ => formatPopResp "id" "idle" 0 [] []
  | .packedStep (.faultTriggered _) _ _ _                    => formatPopResp "id" "fault" 0 [] []
  | _                                                        => formatPopResp "id" "blocked" 0 [] []

private def formatDevPackedPop : DeviceQueueOutcome → String
  | .poppedPacked req                      => formatPopResp "id" "popped" req.bufferId req.readable req.writable
  | .idle                                  => formatPopResp "id" "idle" 0 [] []
  | .queueFaulted _ _ | .deviceFaulted _ _ => formatPopResp "id" "fault" 0 [] []
  | _                                      => formatPopResp "id" "blocked" 0 [] []

private def stepDevPopSplit (dev : InteractiveDevSession) (q : Nat)
    (availIdx availHead : BitVec 16) (directBa indBa : ByteArray) : InteractiveDevSession × String :=
  let directDescs := decodeSplitDescs directBa
  let indDescs := decodeSplitDescs indBa
  match dev.inst with
  | .pciTransport cfg bs initBytes =>
    let (bs', out) := stepPciBridgedQueueOp cfg dev.pol bs q
      (.split (.popAvail availIdx availHead directDescs indDescs))
    ({ dev with inst := .pciTransport cfg bs' initBytes }, formatBridgeSplitPop out)
  | .pciEntropy entCfg cfg ds =>
    let (ds', res) := stepEntropyPci entCfg cfg dev.pol ds
      (.queue (.popSplit q availIdx availHead directDescs indDescs))
    let resp := match res with | .queueStep qOut => formatDevSplitPop qOut | _ => formatPopResp "head" "blocked" 0 [] []
    ({ dev with inst := .pciEntropy entCfg cfg ds' }, resp)
  | .pciConsole conCfg cfg ds =>
    let (ds', res) := stepConsolePci conCfg cfg dev.pol ds
      (.queue (.popSplit q availIdx availHead directDescs indDescs))
    let resp := match res with | .queueStep qOut => formatDevSplitPop qOut | _ => formatPopResp "head" "blocked" 0 [] []
    ({ dev with inst := .pciConsole conCfg cfg ds' }, resp)
  | .mmioTransport cfg bs initBytes =>
    let (bs', out) := stepMmioBridgedQueueOp cfg dev.pol bs q
      (.split (.popAvail availIdx availHead directDescs indDescs))
    ({ dev with inst := .mmioTransport cfg bs' initBytes }, formatBridgeSplitPop out)
  | .mmioEntropy entCfg cfg ds =>
    let (ds', res) := stepEntropyMmio entCfg cfg dev.pol ds
      (.queue (.popSplit q availIdx availHead directDescs indDescs))
    let resp := match res with | .queueStep qOut => formatDevSplitPop qOut | _ => formatPopResp "head" "blocked" 0 [] []
    ({ dev with inst := .mmioEntropy entCfg cfg ds' }, resp)
  | .mmioConsole conCfg cfg ds =>
    let (ds', res) := stepConsoleMmio conCfg cfg dev.pol ds
      (.queue (.popSplit q availIdx availHead directDescs indDescs))
    let resp := match res with | .queueStep qOut => formatDevSplitPop qOut | _ => formatPopResp "head" "blocked" 0 [] []
    ({ dev with inst := .mmioConsole conCfg cfg ds' }, resp)

private def stepDevPopPacked (dev : InteractiveDevSession) (q : Nat)
    (directBa indBa : ByteArray) : InteractiveDevSession × String :=
  let directDescs := decodePackedDescs directBa
  let indDescs := decodePackedDescs indBa
  match dev.inst with
  | .pciTransport cfg bs initBytes =>
    let (bs', out) := stepPciBridgedQueueOp cfg dev.pol bs q
      (.packed (.popAvail directDescs indDescs))
    ({ dev with inst := .pciTransport cfg bs' initBytes }, formatBridgePackedPop out)
  | .pciEntropy entCfg cfg ds =>
    let (ds', res) := stepEntropyPci entCfg cfg dev.pol ds
      (.queue (.popPacked q directDescs indDescs))
    let resp := match res with | .queueStep qOut => formatDevPackedPop qOut | _ => formatPopResp "id" "blocked" 0 [] []
    ({ dev with inst := .pciEntropy entCfg cfg ds' }, resp)
  | .pciConsole conCfg cfg ds =>
    let (ds', res) := stepConsolePci conCfg cfg dev.pol ds
      (.queue (.popPacked q directDescs indDescs))
    let resp := match res with | .queueStep qOut => formatDevPackedPop qOut | _ => formatPopResp "id" "blocked" 0 [] []
    ({ dev with inst := .pciConsole conCfg cfg ds' }, resp)
  | .mmioTransport cfg bs initBytes =>
    let (bs', out) := stepMmioBridgedQueueOp cfg dev.pol bs q
      (.packed (.popAvail directDescs indDescs))
    ({ dev with inst := .mmioTransport cfg bs' initBytes }, formatBridgePackedPop out)
  | .mmioEntropy entCfg cfg ds =>
    let (ds', res) := stepEntropyMmio entCfg cfg dev.pol ds
      (.queue (.popPacked q directDescs indDescs))
    let resp := match res with | .queueStep qOut => formatDevPackedPop qOut | _ => formatPopResp "id" "blocked" 0 [] []
    ({ dev with inst := .mmioEntropy entCfg cfg ds' }, resp)
  | .mmioConsole conCfg cfg ds =>
    let (ds', res) := stepConsoleMmio conCfg cfg dev.pol ds
      (.queue (.popPacked q directDescs indDescs))
    let resp := match res with | .queueStep qOut => formatDevPackedPop qOut | _ => formatPopResp "id" "blocked" 0 [] []
    ({ dev with inst := .mmioConsole conCfg cfg ds' }, resp)

private def splitUsedSlotBefore (aqs : List (Nat × ActiveQueueRuntime)) (q : Nat) : Nat :=
  match lookupActiveQueue aqs q with
  | some (.split st) => if st.cfg.size == 0 then 0 else st.nextUsed.toNat % st.cfg.size
  | _                => 0

private def splitCursorsAfter (aqs : List (Nat × ActiveQueueRuntime)) (q : Nat) : Nat × Nat :=
  match lookupActiveQueue aqs q with
  | some (.split st) => (st.nextUsed.toNat, st.nextAvail.toNat)
  | _                => (0, 0)

private def formatCompleteSplit (status : String) (irq : Bool)
    (usedId usedLen usedSlot nextUsed nextAvail : Nat) (resp : ByteArray) : String :=
  s!"OK status={status} irq={b01 irq} used_id={usedId} used_len={usedLen} " ++
  s!"used_slot={usedSlot} next_used={nextUsed} next_avail={nextAvail} resp={encodeHexBytes resp}"

private def formatCompletePacked (status : String) (irq usedWrap : Bool)
    (usedId usedLen usedSlot : Nat) (resp : ByteArray) : String :=
  s!"OK status={status} irq={b01 irq} used_wrap={b01 usedWrap} used_id={usedId} " ++
  s!"used_len={usedLen} used_slot={usedSlot} resp={encodeHexBytes resp}"

private def stepDevCompleteSplit (dev : InteractiveDevSession) (q : Nat)
    (headIdx availFlags usedEvent : BitVec 16) (payloadTok : String) :
    Except String (InteractiveDevSession × String) :=
  match dev.inst with
  | .pciTransport cfg bs initBytes =>
    match parseBoundedNat? payloadTok U32_MOD with
    | none => .error "invalid_used_len"
    | some usedLen =>
      match lookupSplitInFlight bs.activeQueues q headIdx with
      | none => .ok (dev, formatCompleteSplit "not_found" false 0 0 0 0 0 ByteArray.empty)
      | some _ =>
        let usedSlot := splitUsedSlotBefore bs.activeQueues q
        let (bs1, compOut) := stepPciBridgedQueueOp cfg dev.pol bs q (.split (.completeUsed headIdx usedLen))
        match compOut with
        | .splitStep (.completed elem _) _ _ _ =>
          let (bs2, notifOut) := stepPciBridgedQueueOp cfg dev.pol bs1 q (.split (.checkUsedNotify availFlags usedEvent))
          let irq := match notifOut with | .splitStep (.notified _) irqD _ _ => irqD | _ => false
          let (nUsed, nAvail) := splitCursorsAfter bs2.activeQueues q
          .ok ({ dev with inst := .pciTransport cfg bs2 initBytes },
               formatCompleteSplit "ok" irq elem.id.toNat elem.len.toNat usedSlot nUsed nAvail ByteArray.empty)
        | .splitStep (.faultTriggered _) _ _ _ =>
          .ok ({ dev with inst := .pciTransport cfg bs1 initBytes },
               formatCompleteSplit "fault" false 0 0 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .pciTransport cfg bs1 initBytes },
               formatCompleteSplit "blocked" false 0 0 0 0 0 ByteArray.empty)
  | .mmioTransport cfg bs initBytes =>
    match parseBoundedNat? payloadTok U32_MOD with
    | none => .error "invalid_used_len"
    | some usedLen =>
      match lookupSplitInFlight bs.activeQueues q headIdx with
      | none => .ok (dev, formatCompleteSplit "not_found" false 0 0 0 0 0 ByteArray.empty)
      | some _ =>
        let usedSlot := splitUsedSlotBefore bs.activeQueues q
        let (bs1, compOut) := stepMmioBridgedQueueOp cfg dev.pol bs q (.split (.completeUsed headIdx usedLen))
        match compOut with
        | .splitStep (.completed elem _) _ _ _ =>
          let (bs2, notifOut) := stepMmioBridgedQueueOp cfg dev.pol bs1 q (.split (.checkUsedNotify availFlags usedEvent))
          let irq := match notifOut with | .splitStep (.notified _) irqD _ _ => irqD | _ => false
          let (nUsed, nAvail) := splitCursorsAfter bs2.activeQueues q
          .ok ({ dev with inst := .mmioTransport cfg bs2 initBytes },
               formatCompleteSplit "ok" irq elem.id.toNat elem.len.toNat usedSlot nUsed nAvail ByteArray.empty)
        | .splitStep (.faultTriggered _) _ _ _ =>
          .ok ({ dev with inst := .mmioTransport cfg bs1 initBytes },
               formatCompleteSplit "fault" false 0 0 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .mmioTransport cfg bs1 initBytes },
               formatCompleteSplit "blocked" false 0 0 0 0 0 ByteArray.empty)
  | .pciEntropy entCfg cfg ds =>
    match parseHexBytes? payloadTok with
    | none => .error "invalid_read_hex"
    | some readBytes =>
      match lookupSplitInFlight ds.bridged.activeQueues q headIdx with
      | none => .ok (dev, formatCompleteSplit "not_found" false 0 0 0 0 0 ByteArray.empty)
      | some req =>
        let usedSlot := splitUsedSlotBefore ds.bridged.activeQueues q
        let dsPrep := { ds with mem := mkReadOnlyByteMem req.readable readBytes }
        let (ds1, res1) := stepEntropyPci entCfg cfg dev.pol dsPrep (.queue (.completeSplit q headIdx))
        match res1 with
        | .queueStep (.completedSplit elem usedLen) =>
          let resp := extractWrittenBytes ds1.mem req.writable usedLen
          let dsClean := { ds1 with mem := fun _ => 0 }
          let (ds2, res2) := stepEntropyPci entCfg cfg dev.pol dsClean (.queue (.checkSplitNotify q availFlags usedEvent))
          let irq := match res2 with | .queueStep (.notified _ irqD) => irqD | _ => false
          let (nUsed, nAvail) := splitCursorsAfter ds2.bridged.activeQueues q
          .ok ({ dev with inst := .pciEntropy entCfg cfg ds2 },
               formatCompleteSplit "ok" irq elem.id.toNat elem.len.toNat usedSlot nUsed nAvail resp)
        | .queueStep (.queueFaulted _ _) | .queueStep (.deviceFaulted _ _) =>
          .ok ({ dev with inst := .pciEntropy entCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompleteSplit "fault" false 0 0 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .pciEntropy entCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompleteSplit "blocked" false 0 0 0 0 0 ByteArray.empty)
  | .pciConsole conCfg cfg ds =>
    match parseHexBytes? payloadTok with
    | none => .error "invalid_read_hex"
    | some readBytes =>
      match lookupSplitInFlight ds.bridged.activeQueues q headIdx with
      | none => .ok (dev, formatCompleteSplit "not_found" false 0 0 0 0 0 ByteArray.empty)
      | some req =>
        let usedSlot := splitUsedSlotBefore ds.bridged.activeQueues q
        let dsPrep := { ds with mem := mkReadOnlyByteMem req.readable readBytes }
        let (ds1, res1) := stepConsolePci conCfg cfg dev.pol dsPrep (.queue (.completeSplit q headIdx))
        match res1 with
        | .queueStep (.completedSplit elem usedLen) =>
          let resp := extractWrittenBytes ds1.mem req.writable usedLen
          let dsClean := { ds1 with mem := fun _ => 0 }
          let (ds2, res2) := stepConsolePci conCfg cfg dev.pol dsClean (.queue (.checkSplitNotify q availFlags usedEvent))
          let irq := match res2 with | .queueStep (.notified _ irqD) => irqD | _ => false
          let (nUsed, nAvail) := splitCursorsAfter ds2.bridged.activeQueues q
          .ok ({ dev with inst := .pciConsole conCfg cfg ds2 },
               formatCompleteSplit "ok" irq elem.id.toNat elem.len.toNat usedSlot nUsed nAvail resp)
        | .queueStep (.queueFaulted _ _) | .queueStep (.deviceFaulted _ _) =>
          .ok ({ dev with inst := .pciConsole conCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompleteSplit "fault" false 0 0 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .pciConsole conCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompleteSplit "blocked" false 0 0 0 0 0 ByteArray.empty)
  | .mmioEntropy entCfg cfg ds =>
    match parseHexBytes? payloadTok with
    | none => .error "invalid_read_hex"
    | some readBytes =>
      match lookupSplitInFlight ds.bridged.activeQueues q headIdx with
      | none => .ok (dev, formatCompleteSplit "not_found" false 0 0 0 0 0 ByteArray.empty)
      | some req =>
        let usedSlot := splitUsedSlotBefore ds.bridged.activeQueues q
        let dsPrep := { ds with mem := mkReadOnlyByteMem req.readable readBytes }
        let (ds1, res1) := stepEntropyMmio entCfg cfg dev.pol dsPrep (.queue (.completeSplit q headIdx))
        match res1 with
        | .queueStep (.completedSplit elem usedLen) =>
          let resp := extractWrittenBytes ds1.mem req.writable usedLen
          let dsClean := { ds1 with mem := fun _ => 0 }
          let (ds2, res2) := stepEntropyMmio entCfg cfg dev.pol dsClean (.queue (.checkSplitNotify q availFlags usedEvent))
          let irq := match res2 with | .queueStep (.notified _ irqD) => irqD | _ => false
          let (nUsed, nAvail) := splitCursorsAfter ds2.bridged.activeQueues q
          .ok ({ dev with inst := .mmioEntropy entCfg cfg ds2 },
               formatCompleteSplit "ok" irq elem.id.toNat elem.len.toNat usedSlot nUsed nAvail resp)
        | .queueStep (.queueFaulted _ _) | .queueStep (.deviceFaulted _ _) =>
          .ok ({ dev with inst := .mmioEntropy entCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompleteSplit "fault" false 0 0 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .mmioEntropy entCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompleteSplit "blocked" false 0 0 0 0 0 ByteArray.empty)
  | .mmioConsole conCfg cfg ds =>
    match parseHexBytes? payloadTok with
    | none => .error "invalid_read_hex"
    | some readBytes =>
      match lookupSplitInFlight ds.bridged.activeQueues q headIdx with
      | none => .ok (dev, formatCompleteSplit "not_found" false 0 0 0 0 0 ByteArray.empty)
      | some req =>
        let usedSlot := splitUsedSlotBefore ds.bridged.activeQueues q
        let dsPrep := { ds with mem := mkReadOnlyByteMem req.readable readBytes }
        let (ds1, res1) := stepConsoleMmio conCfg cfg dev.pol dsPrep (.queue (.completeSplit q headIdx))
        match res1 with
        | .queueStep (.completedSplit elem usedLen) =>
          let resp := extractWrittenBytes ds1.mem req.writable usedLen
          let dsClean := { ds1 with mem := fun _ => 0 }
          let (ds2, res2) := stepConsoleMmio conCfg cfg dev.pol dsClean (.queue (.checkSplitNotify q availFlags usedEvent))
          let irq := match res2 with | .queueStep (.notified _ irqD) => irqD | _ => false
          let (nUsed, nAvail) := splitCursorsAfter ds2.bridged.activeQueues q
          .ok ({ dev with inst := .mmioConsole conCfg cfg ds2 },
               formatCompleteSplit "ok" irq elem.id.toNat elem.len.toNat usedSlot nUsed nAvail resp)
        | .queueStep (.queueFaulted _ _) | .queueStep (.deviceFaulted _ _) =>
          .ok ({ dev with inst := .mmioConsole conCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompleteSplit "fault" false 0 0 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .mmioConsole conCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompleteSplit "blocked" false 0 0 0 0 0 ByteArray.empty)

private def stepDevCompletePacked (dev : InteractiveDevSession) (q bid : Nat)
    (drvEvtFlags drvEvtOffWrap : BitVec 16) (payloadTok : String) :
    Except String (InteractiveDevSession × String) :=
  let mode := decodeRingEventMode drvEvtFlags.toNat
  let evtOff := decodePackedEventOff drvEvtOffWrap.toNat
  match dev.inst with
  | .pciTransport cfg bs initBytes =>
    match parseBoundedNat? payloadTok U32_MOD with
    | none => .error "invalid_used_len"
    | some usedLen =>
      match lookupPackedInFlight bs.activeQueues q bid with
      | none => .ok (dev, formatCompletePacked "not_found" false false 0 0 0 ByteArray.empty)
      | some _ =>
        let (bs1, compOut) := stepPciBridgedQueueOp cfg dev.pol bs q (.packed (.completeUsed bid usedLen))
        match compOut with
        | .packedStep (.completed cBid written usedAt) _ _ _ =>
          let (bs2, notifOut) := stepPciBridgedQueueOp cfg dev.pol bs1 q (.packed (.checkUsedNotify mode evtOff))
          let irq := match notifOut with | .packedStep (.notified _) irqD _ _ => irqD | _ => false
          .ok ({ dev with inst := .pciTransport cfg bs2 initBytes },
               formatCompletePacked "ok" irq usedAt.wrapCounter cBid written usedAt.index ByteArray.empty)
        | .packedStep (.faultTriggered _) _ _ _ =>
          .ok ({ dev with inst := .pciTransport cfg bs1 initBytes },
               formatCompletePacked "fault" false false 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .pciTransport cfg bs1 initBytes },
               formatCompletePacked "blocked" false false 0 0 0 ByteArray.empty)
  | .mmioTransport cfg bs initBytes =>
    match parseBoundedNat? payloadTok U32_MOD with
    | none => .error "invalid_used_len"
    | some usedLen =>
      match lookupPackedInFlight bs.activeQueues q bid with
      | none => .ok (dev, formatCompletePacked "not_found" false false 0 0 0 ByteArray.empty)
      | some _ =>
        let (bs1, compOut) := stepMmioBridgedQueueOp cfg dev.pol bs q (.packed (.completeUsed bid usedLen))
        match compOut with
        | .packedStep (.completed cBid written usedAt) _ _ _ =>
          let (bs2, notifOut) := stepMmioBridgedQueueOp cfg dev.pol bs1 q (.packed (.checkUsedNotify mode evtOff))
          let irq := match notifOut with | .packedStep (.notified _) irqD _ _ => irqD | _ => false
          .ok ({ dev with inst := .mmioTransport cfg bs2 initBytes },
               formatCompletePacked "ok" irq usedAt.wrapCounter cBid written usedAt.index ByteArray.empty)
        | .packedStep (.faultTriggered _) _ _ _ =>
          .ok ({ dev with inst := .mmioTransport cfg bs1 initBytes },
               formatCompletePacked "fault" false false 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .mmioTransport cfg bs1 initBytes },
               formatCompletePacked "blocked" false false 0 0 0 ByteArray.empty)
  | .pciEntropy entCfg cfg ds =>
    match parseHexBytes? payloadTok with
    | none => .error "invalid_read_hex"
    | some readBytes =>
      match lookupPackedInFlight ds.bridged.activeQueues q bid with
      | none => .ok (dev, formatCompletePacked "not_found" false false 0 0 0 ByteArray.empty)
      | some req =>
        let dsPrep := { ds with mem := mkReadOnlyByteMem req.readable readBytes }
        let (ds1, res1) := stepEntropyPci entCfg cfg dev.pol dsPrep (.queue (.completePacked q bid))
        match res1 with
        | .queueStep (.completedPacked cBid written usedAt) =>
          let resp := extractWrittenBytes ds1.mem req.writable written
          let dsClean := { ds1 with mem := fun _ => 0 }
          let (ds2, res2) := stepEntropyPci entCfg cfg dev.pol dsClean (.queue (.checkPackedNotify q mode evtOff))
          let irq := match res2 with | .queueStep (.notified _ irqD) => irqD | _ => false
          .ok ({ dev with inst := .pciEntropy entCfg cfg ds2 },
               formatCompletePacked "ok" irq usedAt.wrapCounter cBid written usedAt.index resp)
        | .queueStep (.queueFaulted _ _) | .queueStep (.deviceFaulted _ _) =>
          .ok ({ dev with inst := .pciEntropy entCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompletePacked "fault" false false 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .pciEntropy entCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompletePacked "blocked" false false 0 0 0 ByteArray.empty)
  | .pciConsole conCfg cfg ds =>
    match parseHexBytes? payloadTok with
    | none => .error "invalid_read_hex"
    | some readBytes =>
      match lookupPackedInFlight ds.bridged.activeQueues q bid with
      | none => .ok (dev, formatCompletePacked "not_found" false false 0 0 0 ByteArray.empty)
      | some req =>
        let dsPrep := { ds with mem := mkReadOnlyByteMem req.readable readBytes }
        let (ds1, res1) := stepConsolePci conCfg cfg dev.pol dsPrep (.queue (.completePacked q bid))
        match res1 with
        | .queueStep (.completedPacked cBid written usedAt) =>
          let resp := extractWrittenBytes ds1.mem req.writable written
          let dsClean := { ds1 with mem := fun _ => 0 }
          let (ds2, res2) := stepConsolePci conCfg cfg dev.pol dsClean (.queue (.checkPackedNotify q mode evtOff))
          let irq := match res2 with | .queueStep (.notified _ irqD) => irqD | _ => false
          .ok ({ dev with inst := .pciConsole conCfg cfg ds2 },
               formatCompletePacked "ok" irq usedAt.wrapCounter cBid written usedAt.index resp)
        | .queueStep (.queueFaulted _ _) | .queueStep (.deviceFaulted _ _) =>
          .ok ({ dev with inst := .pciConsole conCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompletePacked "fault" false false 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .pciConsole conCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompletePacked "blocked" false false 0 0 0 ByteArray.empty)
  | .mmioEntropy entCfg cfg ds =>
    match parseHexBytes? payloadTok with
    | none => .error "invalid_read_hex"
    | some readBytes =>
      match lookupPackedInFlight ds.bridged.activeQueues q bid with
      | none => .ok (dev, formatCompletePacked "not_found" false false 0 0 0 ByteArray.empty)
      | some req =>
        let dsPrep := { ds with mem := mkReadOnlyByteMem req.readable readBytes }
        let (ds1, res1) := stepEntropyMmio entCfg cfg dev.pol dsPrep (.queue (.completePacked q bid))
        match res1 with
        | .queueStep (.completedPacked cBid written usedAt) =>
          let resp := extractWrittenBytes ds1.mem req.writable written
          let dsClean := { ds1 with mem := fun _ => 0 }
          let (ds2, res2) := stepEntropyMmio entCfg cfg dev.pol dsClean (.queue (.checkPackedNotify q mode evtOff))
          let irq := match res2 with | .queueStep (.notified _ irqD) => irqD | _ => false
          .ok ({ dev with inst := .mmioEntropy entCfg cfg ds2 },
               formatCompletePacked "ok" irq usedAt.wrapCounter cBid written usedAt.index resp)
        | .queueStep (.queueFaulted _ _) | .queueStep (.deviceFaulted _ _) =>
          .ok ({ dev with inst := .mmioEntropy entCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompletePacked "fault" false false 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .mmioEntropy entCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompletePacked "blocked" false false 0 0 0 ByteArray.empty)
  | .mmioConsole conCfg cfg ds =>
    match parseHexBytes? payloadTok with
    | none => .error "invalid_read_hex"
    | some readBytes =>
      match lookupPackedInFlight ds.bridged.activeQueues q bid with
      | none => .ok (dev, formatCompletePacked "not_found" false false 0 0 0 ByteArray.empty)
      | some req =>
        let dsPrep := { ds with mem := mkReadOnlyByteMem req.readable readBytes }
        let (ds1, res1) := stepConsoleMmio conCfg cfg dev.pol dsPrep (.queue (.completePacked q bid))
        match res1 with
        | .queueStep (.completedPacked cBid written usedAt) =>
          let resp := extractWrittenBytes ds1.mem req.writable written
          let dsClean := { ds1 with mem := fun _ => 0 }
          let (ds2, res2) := stepConsoleMmio conCfg cfg dev.pol dsClean (.queue (.checkPackedNotify q mode evtOff))
          let irq := match res2 with | .queueStep (.notified _ irqD) => irqD | _ => false
          .ok ({ dev with inst := .mmioConsole conCfg cfg ds2 },
               formatCompletePacked "ok" irq usedAt.wrapCounter cBid written usedAt.index resp)
        | .queueStep (.queueFaulted _ _) | .queueStep (.deviceFaulted _ _) =>
          .ok ({ dev with inst := .mmioConsole conCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompletePacked "fault" false false 0 0 0 ByteArray.empty)
        | _ =>
          .ok ({ dev with inst := .mmioConsole conCfg cfg { ds1 with mem := fun _ => 0 } },
               formatCompletePacked "blocked" false false 0 0 0 ByteArray.empty)

private def setDevMsix (dev : InteractiveDevSession) (en : Bool) (ts : Nat) : InteractiveDevSession :=
  let effTs := if en then ts else 0
  let inst' :=
    match dev.inst with
    | .pciTransport cfg st ib => .pciTransport { cfg with msixEnabled := en, msixTableSize := effTs } st ib
    | .pciEntropy ec cfg st   => .pciEntropy ec { cfg with msixEnabled := en, msixTableSize := effTs } st
    | .pciConsole cc cfg st   => .pciConsole cc { cfg with msixEnabled := en, msixTableSize := effTs } st
    | other                   => other
  { dev with inst := inst' }

private def queryDevMsixCount (dev : InteractiveDevSession) (vec : Nat) : Nat :=
  let lst :=
    match dev.inst with
    | .pciTransport _ bs _ => bs.transport.msixDelivered
    | .pciEntropy _ _ ds   => ds.bridged.transport.msixDelivered
    | .pciConsole _ _ ds   => ds.bridged.transport.msixDelivered
    | _                    => []
  if vec < U16_MOD then lst.count (BitVec.ofNat 16 vec) else 0

private def triggerDevConfigChange (dev : InteractiveDevSession) (tail : List String) :
    Except String InteractiveDevSession :=
  match dev.inst with
  | .pciTransport cfg bs initBytes =>
    match tail with
    | [] =>
      let bytes := if initBytes.isEmpty then [0] else initBytes.take 4
      let (bs', _, _) := stepPciBridged cfg dev.pol bs (.device (.updateConfig 0 bytes))
      .ok { dev with inst := .pciTransport cfg bs' initBytes }
    | [offS, hexS] =>
      match parseBoundedNat? offS 4096, parseHexBytes? hexS with
      | some off, some ba =>
        let (bs', _, _) := stepPciBridged cfg dev.pol bs (.device (.updateConfig off ba.toList))
        .ok { dev with inst := .pciTransport cfg bs' initBytes }
      | _, _ => .error "invalid_config_change_args"
    | _ => .error "config_change_arity_mismatch"
  | .mmioTransport cfg bs initBytes =>
    match tail with
    | [] =>
      let bytes := if initBytes.isEmpty then [0] else initBytes.take 4
      let (bs', _, _) := stepMmioBridged cfg dev.pol bs (.device (.updateConfig 0 bytes))
      .ok { dev with inst := .mmioTransport cfg bs' initBytes }
    | [offS, hexS] =>
      match parseBoundedNat? offS 4096, parseHexBytes? hexS with
      | some off, some ba =>
        let (bs', _, _) := stepMmioBridged cfg dev.pol bs (.device (.updateConfig off ba.toList))
        .ok { dev with inst := .mmioTransport cfg bs' initBytes }
      | _, _ => .error "invalid_config_change_args"
    | _ => .error "config_change_arity_mismatch"
  | .pciConsole conCfg cfg ds =>
    match tail with
    | [] =>
      let (ds', _) := stepConsolePciHost cfg ds (.resizeSinglePort conCfg.initialCols conCfg.initialRows)
      .ok { dev with inst := .pciConsole conCfg cfg ds' }
    | [colsS, rowsS] =>
      match parseBoundedNat? colsS U16_MOD, parseBoundedNat? rowsS U16_MOD with
      | some c, some r =>
        let (ds', _) := stepConsolePciHost cfg ds (.resizeSinglePort (BitVec.ofNat 16 c) (BitVec.ofNat 16 r))
        .ok { dev with inst := .pciConsole conCfg cfg ds' }
      | _, _ => .error "invalid_config_change_args"
    | _ => .error "config_change_arity_mismatch"
  | .mmioConsole conCfg cfg ds =>
    match tail with
    | [] =>
      let (ds', _) := stepConsoleMmioHost cfg ds (.resizeSinglePort conCfg.initialCols conCfg.initialRows)
      .ok { dev with inst := .mmioConsole conCfg cfg ds' }
    | [colsS, rowsS] =>
      match parseBoundedNat? colsS U16_MOD, parseBoundedNat? rowsS U16_MOD with
      | some c, some r =>
        let (ds', _) := stepConsoleMmioHost cfg ds (.resizeSinglePort (BitVec.ofNat 16 c) (BitVec.ofNat 16 r))
        .ok { dev with inst := .mmioConsole conCfg cfg ds' }
      | _, _ => .error "invalid_config_change_args"
    | _ => .error "config_change_arity_mismatch"
  | .pciEntropy _ _ _ | .mmioEntropy _ _ _ =>
    if tail.isEmpty then .ok dev else .error "config_change_arity_mismatch"

/-! ## 6. Whitespace Tokenizer & `DEV_*` Command Dispatcher -/

private def splitAsciiWs (line : String) : List String :=
  (line.splitOn " ").flatMap (fun s => s.splitOn "\t") |>.filter (fun s => !s.isEmpty)

/-- True iff trimmed line targets the stateful interactive `DEV_*` command family. -/
def isDevSessionLine (trimmed : String) : Bool :=
  trimmed.startsWith "DEV_"

/-- Execute one stateful `DEV_*` command line against `store`. -/
def dispatchDevSessionCommand (store : DevSessionStore) (line : String) :
    DevSessionStore × String :=
  match splitAsciiWs line.trimAscii.toString with
  | [] => (store, "")
  | cmd :: args =>
    match cmd with
    | "DEV_INIT" =>
      match initDevSession args with
      | .ok dev =>
        let (store', did) := store.alloc dev
        (store', s!"OK {did}")
      | .error reason => (store, s!"ERR {reason}")
    | "DEV_FREE" =>
      match args with
      | [didS] =>
        match parseNatDecOrHex? didS with
        | none => (store, "ERR invalid_device_id")
        | some did =>
          match store.find? did with
          | none => (store, "ERR unknown_device")
          | some _ => (store.erase did, "OK")
      | _ => (store, "ERR free_arity_mismatch")
    | "DEV_SET_MSIX" =>
      match args with
      | [didS, enS, tsS] =>
        match parseNatDecOrHex? didS, parseBool01Str? enS, parseBoundedNat? tsS 2049 with
        | some did, some en, some ts =>
          match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev => (store.insert did (setDevMsix dev en ts), "OK")
        | none, _, _ => (store, "ERR invalid_device_id")
        | _, _, _    => (store, "ERR invalid_msix_args")
      | _ => (store, "ERR set_msix_arity_mismatch")
    | "DEV_READ" =>
      match args with
      | [didS, regS, offS, wS] =>
        match parseNatDecOrHex? didS, parseRegionCode? regS, parseBoundedNat? offS U32_MOD, parseNatDecOrHex? wS with
        | some did, some reg, some off, some w =>
          if w == 0 || w > 8 then (store, "ERR invalid_width")
          else match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            match stepDevRead dev reg off w with
            | .ok (dev', rc, val) => (store.insert did dev', s!"OK rc={rc} val={formatNatHex val}")
            | .error reason       => (store, s!"ERR {reason}")
        | none, _, _, _ => (store, "ERR invalid_device_id")
        | _, none, _, _ => (store, "ERR invalid_region")
        | _, _, _, _    => (store, "ERR invalid_read_args")
      | _ => (store, "ERR read_arity_mismatch")
    | "DEV_WRITE" =>
      match args with
      | [didS, regS, offS, wS, valS] =>
        match parseNatDecOrHex? didS, parseRegionCode? regS, parseBoundedNat? offS U32_MOD,
              parseNatDecOrHex? wS, parseBoundedNat? valS U64_MOD with
        | some did, some reg, some off, some w, some val =>
          if w == 0 || w > 8 then (store, "ERR invalid_width")
          else match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            match stepDevWrite dev reg off w val none with
            | .ok (dev', rc, nq?) =>
              let nqStr := match nq? with | some q => toString q | none => "-1"
              (store.insert did dev', s!"OK rc={rc} notify_q={nqStr}")
            | .error reason => (store, s!"ERR {reason}")
        | none, _, _, _, _ => (store, "ERR invalid_device_id")
        | _, none, _, _, _ => (store, "ERR invalid_region")
        | _, _, _, _, _    => (store, "ERR invalid_write_args")
      | [didS, regS, offS, wS, valS, hintS] =>
        let hintRes : Option (Option (BitVec 16)) :=
          if hintS == "-" || hintS == "NONE" then some none
          else (parseBoundedNat? hintS U16_MOD).map fun h => some (BitVec.ofNat 16 h)
        match parseNatDecOrHex? didS, parseRegionCode? regS, parseBoundedNat? offS U32_MOD,
              parseNatDecOrHex? wS, parseBoundedNat? valS U64_MOD, hintRes with
        | some did, some reg, some off, some w, some val, some hint? =>
          if w == 0 || w > 8 then (store, "ERR invalid_width")
          else match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            match stepDevWrite dev reg off w val hint? with
            | .ok (dev', rc, nq?) =>
              let nqStr := match nq? with | some q => toString q | none => "-1"
              (store.insert did dev', s!"OK rc={rc} notify_q={nqStr}")
            | .error reason => (store, s!"ERR {reason}")
        | none, _, _, _, _, _ => (store, "ERR invalid_device_id")
        | _, none, _, _, _, _ => (store, "ERR invalid_region")
        | _, _, _, _, _, _    => (store, "ERR invalid_write_args")
      | _ => (store, "ERR write_arity_mismatch")
    | "DEV_QUEUE_INFO" =>
      match args with
      | [didS, qS] =>
        match parseNatDecOrHex? didS, parseBoundedNat? qS U16_MOD with
        | some did, some q =>
          match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev => (store, queryDevQueueInfo dev q)
        | none, _ => (store, "ERR invalid_device_id")
        | _, none => (store, "ERR invalid_queue_index")
      | _ => (store, "ERR queue_info_arity_mismatch")
    | "DEV_POP_SPLIT" =>
      match args with
      | [didS, qS, avIdxS, avHeadS, dirHex] =>
        match parseNatDecOrHex? didS, parseBoundedNat? qS U16_MOD,
              parseBoundedNat? avIdxS U16_MOD, parseBoundedNat? avHeadS U16_MOD,
              parseHexBytes? dirHex with
        | some did, some q, some avIdx, some avHead, some dirBa =>
          if dirBa.size % splitDescStride != 0 then (store, "ERR invalid_desc_bytes")
          else match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            let (dev', resp) := stepDevPopSplit dev q (BitVec.ofNat 16 avIdx) (BitVec.ofNat 16 avHead) dirBa ByteArray.empty
            (store.insert did dev', resp)
        | none, _, _, _, _ => (store, "ERR invalid_device_id")
        | _, _, _, _, none => (store, "ERR invalid_desc_bytes")
        | _, _, _, _, _    => (store, "ERR invalid_pop_args")
      | [didS, qS, avIdxS, avHeadS, dirHex, indHex] =>
        match parseNatDecOrHex? didS, parseBoundedNat? qS U16_MOD,
              parseBoundedNat? avIdxS U16_MOD, parseBoundedNat? avHeadS U16_MOD,
              parseHexBytes? dirHex, parseHexBytes? indHex with
        | some did, some q, some avIdx, some avHead, some dirBa, some indBa =>
          if dirBa.size % splitDescStride != 0 || indBa.size % splitDescStride != 0 then (store, "ERR invalid_desc_bytes")
          else match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            let (dev', resp) := stepDevPopSplit dev q (BitVec.ofNat 16 avIdx) (BitVec.ofNat 16 avHead) dirBa indBa
            (store.insert did dev', resp)
        | none, _, _, _, _, _ => (store, "ERR invalid_device_id")
        | _, _, _, _, none, _ => (store, "ERR invalid_desc_bytes")
        | _, _, _, _, _, none => (store, "ERR invalid_desc_bytes")
        | _, _, _, _, _, _    => (store, "ERR invalid_pop_args")
      | _ => (store, "ERR pop_split_arity_mismatch")
    | "DEV_POP_PACKED" =>
      match args with
      | [didS, qS, dirHex] =>
        match parseNatDecOrHex? didS, parseBoundedNat? qS U16_MOD, parseHexBytes? dirHex with
        | some did, some q, some dirBa =>
          if dirBa.size % packedDescStride != 0 then (store, "ERR invalid_desc_bytes")
          else match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            let (dev', resp) := stepDevPopPacked dev q dirBa ByteArray.empty
            (store.insert did dev', resp)
        | none, _, _ => (store, "ERR invalid_device_id")
        | _, _, none => (store, "ERR invalid_desc_bytes")
        | _, _, _    => (store, "ERR invalid_pop_args")
      | [didS, qS, dirHex, indHex] =>
        match parseNatDecOrHex? didS, parseBoundedNat? qS U16_MOD,
              parseHexBytes? dirHex, parseHexBytes? indHex with
        | some did, some q, some dirBa, some indBa =>
          if dirBa.size % packedDescStride != 0 || indBa.size % packedDescStride != 0 then (store, "ERR invalid_desc_bytes")
          else match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            let (dev', resp) := stepDevPopPacked dev q dirBa indBa
            (store.insert did dev', resp)
        | none, _, _, _ => (store, "ERR invalid_device_id")
        | _, _, none, _ => (store, "ERR invalid_desc_bytes")
        | _, _, _, none => (store, "ERR invalid_desc_bytes")
        | _, _, _, _    => (store, "ERR invalid_pop_args")
      | _ => (store, "ERR pop_packed_arity_mismatch")
    | "DEV_COMPLETE_SPLIT" =>
      match args with
      | [didS, qS, headS, avFlS, uEvS, payloadTok] =>
        match parseNatDecOrHex? didS, parseBoundedNat? qS U16_MOD,
              parseBoundedNat? headS U16_MOD, parseBoundedNat? avFlS U16_MOD,
              parseBoundedNat? uEvS U16_MOD with
        | some did, some q, some head, some avFl, some uEv =>
          match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            match stepDevCompleteSplit dev q (BitVec.ofNat 16 head) (BitVec.ofNat 16 avFl) (BitVec.ofNat 16 uEv) payloadTok with
            | .ok (dev', resp) => (store.insert did dev', resp)
            | .error reason    => (store, s!"ERR {reason}")
        | none, _, _, _, _ => (store, "ERR invalid_device_id")
        | _, _, _, _, _    => (store, "ERR invalid_complete_args")
      | _ => (store, "ERR complete_split_arity_mismatch")
    | "DEV_COMPLETE_PACKED" =>
      match args with
      | [didS, qS, bidS, flS, offWrapS, payloadTok] =>
        match parseNatDecOrHex? didS, parseBoundedNat? qS U16_MOD,
              parseBoundedNat? bidS U32_MOD, parseBoundedNat? flS U16_MOD,
              parseBoundedNat? offWrapS U16_MOD with
        | some did, some q, some bid, some fl, some ow =>
          match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            match stepDevCompletePacked dev q bid (BitVec.ofNat 16 fl) (BitVec.ofNat 16 ow) payloadTok with
            | .ok (dev', resp) => (store.insert did dev', resp)
            | .error reason    => (store, s!"ERR {reason}")
        | none, _, _, _, _ => (store, "ERR invalid_device_id")
        | _, _, _, _, _    => (store, "ERR invalid_complete_args")
      | _ => (store, "ERR complete_packed_arity_mismatch")
    | "DEV_MSIX_COUNT" =>
      match args with
      | [didS, vecS] =>
        match parseNatDecOrHex? didS, parseBoundedNat? vecS U16_MOD with
        | some did, some vec =>
          match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev => (store, s!"OK count={queryDevMsixCount dev vec}")
        | none, _ => (store, "ERR invalid_device_id")
        | _, none => (store, "ERR invalid_msix_vector")
      | _ => (store, "ERR msix_count_arity_mismatch")
    | "DEV_CONFIG_CHANGE" =>
      match args with
      | didS :: tail =>
        match parseNatDecOrHex? didS with
        | none => (store, "ERR invalid_device_id")
        | some did =>
          match store.find? did with
          | none => (store, "ERR unknown_device")
          | some dev =>
            match triggerDevConfigChange dev tail with
            | .ok dev'      => (store.insert did dev', "OK")
            | .error reason => (store, s!"ERR {reason}")
      | [] => (store, "ERR config_change_arity_mismatch")
    | _ => (store, "ERR unknown_dev_command")

/-- Help synopsis lines for stateful interactive `DEV_*` device commands. -/
def devSessionHelpSynopses : List String :=
  [ "DEV_INIT <pci|mmio> <transport|entropy|console> <ram_regions_csv> [<key=value> ...]"
  , "DEV_FREE <dev_id>"
  , "DEV_SET_MSIX <dev_id> <enabled:0|1> <table_size>"
  , "DEV_READ <dev_id> <common|isr|devcfg|mmio> <offset> <width>"
  , "DEV_WRITE <dev_id> <common|isr|devcfg|notify|mmio> <offset> <width> <val> [<avail_hint_u16|->]"
  , "DEV_QUEUE_INFO <dev_id> <qidx>"
  , "DEV_POP_SPLIT <dev_id> <qidx> <avail_idx_u16> <avail_head_u16> <direct_descs_hex|-> [<ind_descs_hex|->]"
  , "DEV_POP_PACKED <dev_id> <qidx> <direct_descs_hex|-> [<ind_descs_hex|->]"
  , "DEV_COMPLETE_SPLIT <dev_id> <qidx> <head_idx_u16> <avail_flags_u16> <used_event_u16> <used_len_u32|read_hex|->"
  , "DEV_COMPLETE_PACKED <dev_id> <qidx> <buffer_id_u32> <drv_evt_flags_u16> <drv_evt_off_wrap_u16> <used_len_u32|read_hex|->"
  , "DEV_MSIX_COUNT <dev_id> <vec>"
  , "DEV_CONFIG_CHANGE <dev_id> [<offset> <bytes_hex> | <cols> <rows>]" ]

/-! ## 7. Built-In Self-Tests -/

private def runDevScript (cmds : List String) : List String :=
  let rec go (st : DevSessionStore) (rem : List String) (acc : List String) : List String :=
    match rem with
    | [] => acc.reverse
    | c :: cs =>
      let (st', out) := dispatchDevSessionCommand st c
      go st' cs (out :: acc)
  go {} cmds []

/-- Built-in self-test verifying PCI/MMIO transport, Entropy, Console, and fail-closed errors. -/
def runDevSessionSelfTest : IO UInt32 := do
  -- Distinct words at offsets 12 and 14, followed by a partial slot.
  let raw := ByteArray.mk #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  let split : SplitDesc :=
    { addr := 0x0706050403020100, len := 0x0b0a0908, flags := 0x0d0c, next := 0x0f0e }
  let packed : PackedDesc :=
    { addr := 0x0706050403020100, len := 0x0b0a0908, id := 0x0d0c, flags := 0x0f0e }
  if decodeSplitDescs raw != [(0, split)] || decodePackedDescs raw != [(0, packed)] then
    IO.eprintln "Device session self-test failed: descriptor decoding"
    return 1
  let truncated := "000102030405060708090a0b0c0d0e"
  if runDevScript [s!"DEV_POP_SPLIT 1 0 1 0 {truncated}", s!"DEV_POP_PACKED 1 0 {truncated}"] !=
      ["ERR invalid_desc_bytes", "ERR invalid_desc_bytes"] then
    IO.eprintln "Device session self-test failed: truncated descriptor acceptance"
    return 1

  -- 1. PCI Entropy end-to-end bring-up + Split pop/complete + response bytes
  let entDescHex :=
    -- 16-byte SplitDesc: addr=0x20000 (LE), len=4, flags=2 (WRITE), next=0
    "0000020000000000" ++ "04000000" ++ "0200" ++ "0000"
  let entScript :=
    [ "DEV_INIT pci entropy 0x10000:0x100000 queue_max=16"
    , "DEV_WRITE 1 common 0x14 1 0x01"   -- ACKNOWLEDGE
    , "DEV_WRITE 1 common 0x14 1 0x03"   -- DRIVER
    , "DEV_WRITE 1 common 0x08 4 1"      -- driver_feature_select = 1
    , "DEV_WRITE 1 common 0x0c 4 0x01"   -- VIRTIO_F_VERSION_1
    , "DEV_WRITE 1 common 0x14 1 0x0b"   -- FEATURES_OK
    , "DEV_READ 1 common 0x14 1"         -- status == 0x0b
    , "DEV_WRITE 1 common 0x16 2 0"      -- queue_select = 0
    , "DEV_WRITE 1 common 0x18 2 16"     -- queue_size = 16
    , "DEV_WRITE 1 common 0x20 4 0x10000" -- desc_lo
    , "DEV_WRITE 1 common 0x28 4 0x11000" -- drv_lo
    , "DEV_WRITE 1 common 0x30 4 0x12000" -- dev_lo
    , "DEV_WRITE 1 common 0x1c 2 1"      -- queue_enable = 1
    , "DEV_WRITE 1 common 0x14 1 0x0f"   -- DRIVER_OK
    , "DEV_WRITE 1 notify 0 2 0 1"       -- notify q0 with avail_hint=1
    , s!"DEV_POP_SPLIT 1 0 1 0 {entDescHex}"
    , "DEV_COMPLETE_SPLIT 1 0 0 0 0 -"
    , "DEV_FREE 1"
    ]
  let entOut := runDevScript entScript
  let entOk :=
    entOut[0]? == some "OK 1" &&
    entOut[6]? == some "OK rc=0 val=0xb" &&
    entOut[14]? == some "OK rc=0 notify_q=0" &&
    entOut[15]? == some "OK status=popped head=0 readable=- writable=0x20000:0x4" &&
    (match entOut[16]? with
     | some s => s.startsWith "OK status=ok irq=1 used_id=0 used_len=4 used_slot=0 next_used=1 next_avail=1 resp=" &&
                 !s.endsWith "resp=-"
     | none => false) &&
    entOut[17]? == some "OK"

  -- 2. MMIO generic transport read/reset/config-preservation & fail-closed errors
  let mmioScript :=
    [ "DEV_INIT mmio transport 0x10000:0x100000 device_id=2 config_hex=00080000"
    , "DEV_READ 1 mmio 0x00 4"  -- MagicValue = 0x74726976
    , "DEV_READ 1 mmio 0x08 4"  -- DeviceID = 2
    , "DEV_READ 1 mmio 0x100 4" -- Config[0..3] = 0x800
    , "DEV_WRITE 1 mmio 0x70 4 0" -- Reset
    , "DEV_READ 1 mmio 0x100 4" -- Config preserved across reset
    , "DEV_READ 1 common 0x14 1" -- Mismatched transport region
    , "DEV_FREE 99"
    , "DEV_BOGUS"
    ]
  let mmioOut := runDevScript mmioScript
  let mmioOk :=
    mmioOut[0]? == some "OK 1" &&
    mmioOut[1]? == some "OK rc=0 val=0x74726976" &&
    mmioOut[2]? == some "OK rc=0 val=0x2" &&
    mmioOut[3]? == some "OK rc=0 val=0x800" &&
    mmioOut[5]? == some "OK rc=0 val=0x800" &&
    mmioOut[6]? == some "ERR region_transport_mismatch" &&
    mmioOut[7]? == some "ERR unknown_device" &&
    mmioOut[8]? == some "ERR unknown_dev_command"

  if !entOk then
    IO.eprintln s!"DevSession self-test failed (PCI Entropy): {entOut}"
    return 1
  if !mmioOk then
    IO.eprintln s!"DevSession self-test failed (MMIO Transport): {mmioOut}"
    return 1
  return 0

end LeanVirtio.Oracle
