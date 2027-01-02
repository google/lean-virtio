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
# Generic Transport-Bridged Device Execution Proofs (§2.1, §2.4, §2.6.1, §2.7, §2.8, §4.1, §4.2, §5)

Re-exports the parallel PCI and MMIO device runtime proof suites
(`LeanVirtio.Proofs.Device.Runtime.{Common,Pci,Mmio,CertifiedPci,CertifiedMmio}`).
-/

module

public import LeanVirtio.Proofs.Device.Runtime.Common
public import LeanVirtio.Proofs.Device.Runtime.Pci
public import LeanVirtio.Proofs.Device.Runtime.Mmio
public import LeanVirtio.Proofs.Device.Runtime.CertifiedPci
public import LeanVirtio.Proofs.Device.Runtime.CertifiedMmio
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-- **Universal PCI Zero-Config-Space Invariant (§2.5, §4.1)**:
    when `d.profile.hasConfigSpace = false`, the runtime rejects device configuration updates
    without mutating state. -/
@[oasis_helper] theorem T_device_pci_zero_config_space_invariant {Cfg St : Type}
    (d : DeviceSpec Cfg St)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St)
    (hNoCfg : d.profile.hasConfigSpace = false)
    (offset : Nat) (newBytes : List UInt8) :
    let (ds', outcome) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.transport (.device (.updateConfig offset newBytes)))
    ds' = ds ∧
    outcome = .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none := by
  unfold stepPciDevice
  simp [hNoCfg]

/-- **Universal MMIO Zero-Config-Space Invariant (§2.5, §4.2)**. -/
@[oasis_helper] theorem T_device_mmio_zero_config_space_invariant {Cfg St : Type}
    (d : DeviceSpec Cfg St)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St)
    (hNoCfg : d.profile.hasConfigSpace = false)
    (offset : Nat) (newBytes : List UInt8) :
    let (ds', outcome) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.transport (.device (.updateConfig offset newBytes)))
    ds' = ds ∧
    outcome = .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none := by
  unfold stepMmioDevice
  simp [hNoCfg]

end LeanVirtio.Device
