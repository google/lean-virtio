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
Constructive Multi-Step Trace & Indirect Descriptor Witnesses (§2.7, §2.8):
Provides concrete executable witnesses for raw 16-byte little-endian descriptor decoding,
1-level `VIRTIO_F_INDIRECT_DESC` Split and Packed chains, stateful multi-step `SplitDevState`
and `PackedDevState` traces, `DEVICE_NEEDS_RESET` absorbing halt transitions, `QueuePolicy`
parameter enforcement, and multi-lap notification suppression.
-/

module

public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
meta import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
public import LeanVirtio.Proofs.Witnesses.Virtqueue
import all LeanVirtio.Proofs.Witnesses.Virtqueue
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed

@[expose] public section

namespace LeanVirtio

/-! ## 1. Raw 16-Byte LE Descriptor Encoding & Decoding Witnesses (§2.7.5, §2.8.15) -/

/-- Witness: 16-byte LE round-trip encoding and decoding of a Split descriptor (§2.7.5). -/
theorem witness_split_desc_le_roundtrip :
    let d : SplitDesc := { addr := 0x1000_0000, len := 512, flags := VIRTQ_DESC_F_NEXT ||| VIRTQ_DESC_F_WRITE, next := 7 }
    (encodeSplitDescLE d).length = 16 ∧
    decodeSplitDescLE (encodeSplitDescLE d) = some d := by
  decide

/-- Witness: 16-byte LE round-trip encoding and decoding of a Packed descriptor (§2.8.15). -/
theorem witness_packed_desc_le_roundtrip :
    let d : PackedDesc := { addr := 0x2000_0000#64, len := 4096#32, id := 42#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_WRITE }
    (encodePackedDescLE d).length = 16 ∧
    decodePackedDescLE (encodePackedDescLE d) = some d := by
  decide

/-! ## 2. 1-Level `VIRTIO_F_INDIRECT_DESC` Split & Packed Chain Witnesses (§2.7.5.3, §2.8.7) -/

/-- Split configuration with `VIRTIO_F_INDIRECT_DESC` negotiated. -/
def sampleSplitIndirectCfg : VqConfig :=
  { sampleSplitCfg with features := { eventIdx := true, indirectDesc := true } }

/-- Packed configuration with `VIRTIO_F_INDIRECT_DESC` negotiated. -/
def samplePackedIndirectCfg : VqConfig :=
  { samplePackedCfg with features := { eventIdx := true, ringPacked := true, indirectDesc := true } }

/-- Witness (§2.7.5.3.2): Split chain with 1 direct readable header descriptor followed by a
    terminal `VIRTQ_DESC_F_INDIRECT` pointer descriptor referencing a 2-entry indirect table
    (1 readable + 1 writable), demonstrating that `VIRTQ_DESC_F_WRITE` on the indirect pointer
    descriptor is ignored. -/
@[oasis "split.indirect.device_table_handling" witness]
theorem witness_split_direct_plus_indirect_accepts :
    let directDescs : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x50000, len := 32, flags := VIRTQ_DESC_F_INDIRECT ||| VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let indDescs : List (Nat × SplitDesc) := [
      (0, { addr := 0x20000, len := 512, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x30000, len := 1,   flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    chainSpecWithIndirect (ChainPolicy.oasis true) sampleSplitIndirectCfg sampleGuestRam256MiB
      (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) 0 =
      .ok {
        readable            := [⟨0x10000, 16⟩, ⟨0x20000, 512⟩]
        writable            := [⟨0x30000, 1⟩]
        totalBytes          := 529
        stepsVisited        := 3
        indirectTableRange := some ⟨0x50000, 32⟩
      } := rfl

/-- Witness (§2.7.5.3.1): Nested `VIRTQ_DESC_F_INDIRECT` inside an indirect table is rejected
    with `.nestedIndirectForbidden`, and `VIRTQ_DESC_F_INDIRECT ||| VIRTQ_DESC_F_NEXT` on a direct
    descriptor is rejected with `.indirectWithNext`. -/
@[oasis "split.indirect.driver_table_rules" witness]
theorem witness_split_indirect_violations_rejected :
    let directBoth : List (Nat × SplitDesc) := [
      (0, { addr := 0x50000, len := 16, flags := VIRTQ_DESC_F_INDIRECT ||| VIRTQ_DESC_F_NEXT, next := 1 })
    ]
    let directOk : List (Nat × SplitDesc) := [
      (0, { addr := 0x50000, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 })
    ]
    let indNested : List (Nat × SplitDesc) := [
      (0, { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 })
    ]
    chainSpecWithIndirect (ChainPolicy.oasis true) sampleSplitIndirectCfg sampleGuestRam256MiB
      (oracleOfSplitList directBoth) (oracleOfSplitList indNested) 0 =
      .error (.indirectWithNext 0 0) ∧
    chainSpecWithIndirect (ChainPolicy.oasis true) sampleSplitIndirectCfg sampleGuestRam256MiB
      (oracleOfSplitList directOk) (oracleOfSplitList indNested) 0 =
      .error (.nestedIndirectForbidden 1 0) :=
  ⟨rfl, rfl⟩

/-- Witness (§2.8.7, §2.8.19): Packed 1-level `VIRTIO_F_INDIRECT_DESC` chain accepts a 2-entry
    sequential indirect table (1 readable + 1 writable) and rejects an indirect entry that sets
    `VIRTQ_DESC_F_NEXT` (`flags & ~VIRTQ_DESC_F_WRITE != 0`). -/
@[oasis "packed.indirect.table_and_chaining_rules" witness]
theorem witness_packed_indirect_accepts_and_rejects_bad_flags :
    let directPtr : List (Nat × PackedDesc) := [
      (0, { addr := 0x50000#64, len := 32#32, id := 99#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT })
    ]
    let indValid : List (Nat × PackedDesc) := [
      (0, { addr := 0x20000#64, len := 256#32, id := 0#16, flags := 0#16 }),
      (1, { addr := 0x30000#64, len := 64#32,  id := 0#16, flags := VIRTQ_DESC_F_WRITE })
    ]
    let indBadFlags : List (Nat × PackedDesc) := [
      (0, { addr := 0x20000#64, len := 256#32, id := 0#16, flags := VIRTQ_DESC_F_NEXT })
    ]
    let startIdx : PackedIndex := { index := 0, wrapCounter := true }
    packedChainSpecWithIndirect (ChainPolicy.oasis true) samplePackedIndirectCfg sampleGuestRam256MiB
      (oracleOfPackedList directPtr) (oracleOfPackedList indValid) startIdx =
      .ok (some {
        wireId              := 99#16
        readable            := [⟨0x20000, 256⟩]
        writable            := [⟨0x30000, 64⟩]
        totalBytes          := 320
        nextAvail           := { index := 1, wrapCounter := true }
        stepsVisited        := 2
        indirectTableRange := some ⟨0x50000, 32⟩
      }) ∧
    packedChainSpecWithIndirect (ChainPolicy.oasis true) samplePackedIndirectCfg sampleGuestRam256MiB
      (oracleOfPackedList directPtr) (oracleOfPackedList indBadFlags) startIdx =
      .error (.invalidIndirectEntryFlags 1 0 VIRTQ_DESC_F_NEXT.toNat) :=
  ⟨rfl, rfl⟩

/-! ## 3. Multi-Step Stateful Split & Packed Queue Trace Witnesses (§2.7, §2.8) -/

/-- Witness (§2.7): Multi-step Split queue execution trace:
    1. Pop request #0 (`head = 0`)
    2. Pop request #1 (`head = 1`)
    3. Out-of-order completion of request #1 (`head = 1`, `len = 64`)
    4. Completion of request #0 (`head = 0`, `len = 32`)
    5. Notification check (`EVENT_IDX` fires because `nextUsed` crossed `usedEvent = 1`). -/
theorem witness_split_multistep_out_of_order_trace :
    let d0 : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 128, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let d1 : List (Nat × SplitDesc) := [
      (1, { addr := 0x20000, len := 128, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let trace : List SplitQueueAction := [
      .popAvail 2 0 d0 [],
      .popAvail 2 1 d1 [],
      .completeUsed 1 64,
      .completeUsed 0 32,
      .checkUsedNotify 0 1
    ]
    let (stFinal, outs) :=
      runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
        (initSplitDevState sampleSplitCfg) trace
    stFinal.nextAvail = 2 ∧
    stFinal.nextUsed = 2 ∧
    stFinal.lastCheckedUsed = 2 ∧
    stFinal.inFlight = [] ∧
    stFinal.needsReset = false ∧
    outs.getLast? = some (.notified true) := by
  decide

/-- Witness (§2.7.6.1, §2.7.9): Policy dichotomy on `checkAvailIdxBounds` and absorbing
    `DEVICE_NEEDS_RESET` halt:
    When `avail.idx` jumps ahead by `300 > sampleSplitCfg.size (256)`:
    - Under `QueuePolicy.oasisStrict` (`checkAvailIdxBounds = true`), `stepSplitQueue`
      transitions to `needsReset = true`, and subsequent actions return `.haltedNeedsReset`
      without mutating state.
    - When `checkAvailIdxBounds = false`, the jump is tolerated without setting `needsReset`. -/
theorem witness_split_needsReset_halt_and_policy_dichotomy :
    let d0 : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 64, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let d1 : List (Nat × SplitDesc) := [
      (1, { addr := 0x20000, len := 64, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let trace : List SplitQueueAction := [
      .popAvail 300 0 d0 [],
      .popAvail 300 1 d1 []
    ]
    let (stStrict, outsStrict) :=
      runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
        (initSplitDevState sampleSplitCfg) trace
    let polUncheckedAvail : QueuePolicy :=
      { QueuePolicy.oasisStrict with checkAvailIdxBounds := false }
    let (stPerm, _) :=
      runSplitQueueTrace polUncheckedAvail sampleGuestRam256MiB
        (initSplitDevState sampleSplitCfg) trace
    stStrict.needsReset = true ∧
    stStrict.nextAvail = 0 ∧
    outsStrict = [
      .faultTriggered (.availJumpBeyondQueueSize 300 0 256),
      .haltedNeedsReset
    ] ∧
    stPerm.needsReset = false ∧
    stPerm.nextAvail = 2 := by
  decide

/-- Witness (`AMB-07`): Buffer-Ring Aliasing rejection:
    A descriptor chain whose writable buffer overlaps `sampleSplitCfg.splitUsedArea` (`0x4000`)
    is rejected with `.bufferAliasesRing` under `QueuePolicy.oasisStrict` (`needsReset = true`),
    preventing a guest-supplied writable slice from overwriting the Used Ring. -/
theorem witness_amb07_buffer_ring_aliasing_rejected :
    let aliasingDescs : List (Nat × SplitDesc) := [
      (0, { addr := 0x4000, len := 64, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let (stStrict, outStrict) :=
      stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB
        (initSplitDevState sampleSplitCfg) (.popAvail 1 0 aliasingDescs [])
    stStrict.needsReset = true ∧
    stStrict.inFlight = [] ∧
    outStrict = .faultTriggered .bufferAliasesRing := by
  decide

/-- Witness (§2.8, §2.8.10): Multi-step Packed Virtqueue trace & multi-lap
    `DISABLE -> DESC` notification guarantee:
    Even when `usedCursor` wraps around a full `2 * size` cycle (`completedSinceCheck = 2 * 256 = 512`)
    so that `usedCursor == lastCheckedUsed` (`{ index := 0, wrapCounter := true }`),
    `packedStatefulShouldNotify` fires `true` when the driver re-arms `RING_EVENT_FLAGS_DESC`,
    whereas stateless `packedShouldSendNotify` returns `false` because `totalAdvance == 0`! -/
theorem witness_packed_multilap_disable_to_desc_no_lost_notify :
    let stLap : PackedDevState := {
      (initPackedDevState samplePackedCfg) with
      usedCursor          := { index := 0, wrapCounter := true }
      lastCheckedUsed     := { index := 0, wrapCounter := true }
      completedSinceCheck := 512
    }
    let evOff : PackedIndex := { index := 0, wrapCounter := true }
    packedStatefulShouldNotify stLap .Desc evOff = true ∧
    packedShouldSendNotify .Desc samplePackedCfg.size evOff stLap.lastCheckedUsed stLap.usedCursor = false := by
  decide

/-! ## 4. Promoted OASIS §2.7 / §2.8 Clause Witnesses -/

/-- Witness (§2.7.4.1 `split.framing.device_chain_limit`): With `maxChainDescriptors = some 2`,
    a 2-descriptor Split chain is accepted (`splitDeviceChainLimitCheck = true`), whereas a
    3-descriptor chain is rejected (`splitDeviceChainLimitCheck = false`, faulting with
    `.chainLimitExceeded 3 2` in `stepSplitQueue`). -/
@[oasis "split.framing.device_chain_limit" witness]
theorem witness_split_device_chain_limit :
    let polLim : QueuePolicy := { QueuePolicy.oasisStrict with maxChainDescriptors := some 2 }
    let descs3 : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 }),
      (2, { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    splitDeviceChainLimitCheck polLim 2 = true ∧
    splitDeviceChainLimitCheck polLim 3 = false ∧
    (stepSplitQueue polLim sampleGuestRam256MiB (initSplitDevState sampleSplitCfg)
      (.popAvail 1 0 descs3 [])).2 =
      .faultTriggered (.chainLimitExceeded 3 2) := by
  decide

/-- Witness (§2.7.5.2 `split.desc.in_order_next_offsets`): Under `VIRTIO_F_IN_ORDER`
    (`cfg.features.inOrder = true`) on a 4-entry Split table, wraparound `next` offsets `3 -> 0 -> 1`
    (`next = 0` at `x = queue_size - 1 = 3` and `next = x + 1` otherwise) are accepted, whereas
    a non-sequential jump `0 -> 2` is rejected. -/
@[oasis "split.desc.in_order_next_offsets" witness]
theorem witness_split_in_order_next_offsets :
    let cfgInOrder : VqConfig := { sampleSplitCfg with size := 4, features := { inOrder := true } }
    let validWrapChain : List (Nat × SplitDesc) := [
      (3, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 0 }),
      (0, { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let badJumpChain : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 }),
      (2, { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    splitChainInOrderNextOffsetsCheck cfgInOrder validWrapChain = true ∧
    splitChainInOrderNextOffsetsCheck cfgInOrder badJumpChain = false := by
  decide

/-- Witness (§2.7.5.3.1 `split.indirect.driver_table_rules`): Under `VIRTIO_F_IN_ORDER`, a
    3-entry Split indirect table with sequential `next = 1` (1st descriptor) and `next = 2`
    (2nd descriptor) is accepted, whereas non-sequential `next = 2` on the 1st descriptor is
    rejected both by `splitIndirectDriverRulesCheck` and `chainSpecWithIndirect`. -/
@[oasis "split.indirect.driver_table_rules" witness]
theorem witness_split_indirect_in_order_sequential_and_rejection :
    let cfgInOrder : VqConfig :=
      { sampleSplitIndirectCfg with features := { eventIdx := true, indirectDesc := true, inOrder := true } }
    let ptr : SplitDesc := { addr := 0x50000, len := 48, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    let indSeq : List SplitDesc := [
      { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 },
      { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 },
      { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    ]
    let indBadOrder : List SplitDesc := [
      { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 },
      { addr := 0x20000, len := 16, flags := 0, next := 0 },
      { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    ]
    splitIndirectDriverRulesCheck cfgInOrder ptr indSeq = true ∧
    splitIndirectDriverRulesCheck cfgInOrder ptr indBadOrder = false ∧
    chainSpecWithIndirect (ChainPolicy.oasis true) cfgInOrder sampleGuestRam256MiB
      (oracleOfSplitList [(0, ptr)])
      (oracleOfSplitList [(0, indBadOrder[0]!), (1, indBadOrder[1]!), (2, indBadOrder[2]!)]) 0 =
      .error (.indirectInOrderViolation 1 0 2) :=
  ⟨by decide, by decide, rfl⟩

/-- Witness (§2.7.5.3.2 `split.indirect.device_table_handling`): Toggling `VIRTQ_DESC_F_WRITE` on
    a terminal indirect pointer descriptor after zero or more chained direct descriptors yields the
    identical `ValidatedChain`. -/
@[oasis "split.indirect.device_table_handling" witness]
theorem witness_split_indirect_pointer_write_flag_ignored :
    let directPtrWrite : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x18000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 }),
      (2, { addr := 0x50000, len := 32, flags := VIRTQ_DESC_F_INDIRECT ||| VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let directPtrNoWrite : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x18000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 }),
      (2, { addr := 0x50000, len := 32, flags := VIRTQ_DESC_F_INDIRECT, next := 0 })
    ]
    let indDescs : List (Nat × SplitDesc) := [
      (0, { addr := 0x20000, len := 64, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x30000, len := 32, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    chainSpecWithIndirect (ChainPolicy.oasis true) sampleSplitIndirectCfg sampleGuestRam256MiB
      (oracleOfSplitList directPtrWrite) (oracleOfSplitList indDescs) 0 =
    chainSpecWithIndirect (ChainPolicy.oasis true) sampleSplitIndirectCfg sampleGuestRam256MiB
      (oracleOfSplitList directPtrNoWrite) (oracleOfSplitList indDescs) 0 := rfl

/-- Witness (§2.7.6.1 `split.avail.monotonic_idx`): Forward 16-bit wraparound progression
    `65535 -> 1` is accepted, whereas decrementing `avail.idx` (`10 -> 9` with `inFlightCount = 4`
    or `inFlightCount = 0`, `0 -> 65535`, or an out-of-range `size = 65536 > MAX_QUEUE_SIZE`) is
    rejected. -/
@[oasis "split.avail.monotonic_idx" witness]
theorem witness_split_avail_monotonic_idx :
    splitAvailMonotonicOk 256 4 65535 1 = true ∧
    splitAvailMonotonicOk 256 4 10 9 = false ∧
    splitAvailMonotonicOk 256 0 10 9 = false ∧
    splitAvailMonotonicOk 65536 0 10 9 = false ∧
    splitAvailMonotonicOk 256 4 0 65535 = false := by
  decide

/-- Witness (§2.7.7.1 `split.notify.drv_handle_spurious`): A spurious device notification
    (`devUsedIdx == lastConsumedUsed`) is a state-preserving no-op (`consumed = 0`), while a
    genuine wraparound advance (`65535 -> 2`) consumes `3` entries. -/
@[oasis "split.notify.drv_handle_spurious" witness]
theorem witness_split_drv_spurious_notification :
    let st : SplitDrvState := { initSplitDrvState sampleSplitCfg with lastConsumedUsed := 42 }
    let stWrap : SplitDrvState := { initSplitDrvState sampleSplitCfg with lastConsumedUsed := 65535 }
    splitDrvHandleNotification st 42 = (st, 0) ∧
    splitDrvHandleNotification stWrap 2 =
      ({ stWrap with lastConsumedUsed := 2 }, 3) := by
  decide

/-- Witness (§2.7.8.2 `split.used.len_prior_to_idx`): Writing `used.ring[slot].len` before
    updating `used.idx` (`emitSplitUsedCommit`) passes `splitUsedLenPriorToIdxCheck`, whereas both
    updating `used.idx` prior to writing `len` and overwriting `len` with `0 ≠ elem.len` before
    `writeUsedIdx` are rejected. -/
@[oasis "split.used.len_prior_to_idx" witness]
theorem witness_split_used_len_prior_to_idx :
    let elem : UsedElem := { id := 7, len := 128 }
    splitUsedLenPriorToIdxCheck 3 elem 4 (emitSplitUsedCommit 3 elem 4) = true ∧
    splitUsedLenPriorToIdxCheck 3 elem 4
      [.writeUsedId 3 7, .writeUsedIdx 4, .writeUsedLen 3 128] = false ∧
    splitUsedLenPriorToIdxCheck 3 elem 4
      [.writeUsedId 3 7, .writeUsedLen 3 128, .writeUsedLen 3 0, .writeUsedIdx 4] = false := by
  decide

/-- Witness (§2.7.8.3 `split.used.drv_ignore_beyond_len`): Driver post-completion slicing takes at
    most `elem.len` bytes, ignores arbitrary trailing garbage beyond `elem.len`, and rejects slices
    that read beyond `elem.len`. -/
@[oasis "split.used.drv_ignore_beyond_len" witness]
theorem witness_split_drv_ignore_beyond_len :
    let elem : UsedElem := { id := 0, len := 3 }
    splitDrvUsedSliceCheck elem [10, 20, 30, 99, 88] [10, 20, 30] = true ∧
    splitDrvConsumeUsedBytes elem [10, 20, 30, 99, 88] =
      splitDrvConsumeUsedBytes elem [10, 20, 30, 0, 1] ∧
    splitDrvUsedSliceCheck elem [10, 20, 30, 99, 88] [10, 20, 30, 99] = false := by
  decide

/-- Witness (§2.7.10.2 `split.notify.dev_handle_spurious`): Spurious driver notifications
    (`.kick availIdx` with `availIdx == st.nextAvail`) leave `SplitDevState` intact with outcome
    `.spuriousKick`. -/
@[oasis "split.notify.dev_handle_spurious" witness]
theorem witness_split_dev_spurious_kick :
    let st0 := initSplitDevState sampleSplitCfg
    splitDevKickStepCheck QueuePolicy.oasisStrict sampleGuestRam256MiB st0 0 st0 .spuriousKick = true ∧
    runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB st0 [.kick 0, .kick 0] =
      (st0, [.spuriousKick, .spuriousKick]) := by
  decide

/-- Witness (§2.8.1, §2.8.13 `packed.init.wrap_counter_and_zero_ring`): A Packed Virtqueue
    initialized with `drvWrap = true`, `devWrap = true`, and `size` zero-initialized descriptors is
    accepted, whereas `drvWrap = false` or any non-zero descriptor field is rejected. -/
@[oasis "packed.init.wrap_counter_and_zero_ring" witness]
theorem witness_packed_init_wrap_and_zero_ring :
    let cfg4 : VqConfig := { samplePackedCfg with size := 4 }
    let zeroRing := List.replicate 4 zeroPackedDesc
    let dirtyRing := [{ zeroPackedDesc with flags := VIRTQ_DESC_F_AVAIL }] ++
      List.replicate 3 zeroPackedDesc
    packedQueueInitCheck cfg4 true true zeroRing = true ∧
    packedQueueInitCheck cfg4 false true zeroRing = false ∧
    packedQueueInitCheck cfg4 true true dirtyRing = false := by
  decide

/-- Witness (§2.8.6 `packed.chaining.used_next_ignored`): Setting or clearing the reserved
    `VIRTQ_DESC_F_NEXT` bit on a used Packed descriptor yields the exact same driver consumption
    result `some (17, 64)`. -/
@[oasis "packed.chaining.used_next_ignored" witness]
theorem witness_packed_used_next_flag_ignored :
    let baseFlags : BitVec 16 := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_USED ||| VIRTQ_DESC_F_WRITE
    let usedClean : PackedDesc := { addr := 0x20000#64, len := 64#32, id := 17#16, flags := baseFlags }
    let usedWithNext : PackedDesc :=
      { addr := 0x20000#64, len := 64#32, id := 17#16, flags := baseFlags ||| VIRTQ_DESC_F_NEXT }
    packedDrvUsedNextIgnoredCheck true usedClean (some (17, 64)) = true ∧
    packedDrvUsedNextIgnoredCheck true usedWithNext (some (17, 64)) = true ∧
    packedDrvConsumeUsedDesc true usedClean = packedDrvConsumeUsedDesc true usedWithNext := by
  decide

/-- Witness (§2.8.12 `packed.ring.processing_and_completion_order`): Accepts starting processing in
    ring order (`req 10` at `0`, `req 11` at `1`), starting completion writes in completion order
    (`req 11` at used `0`, then `req 10` at used `1`), and finishing started writes in reordered
    sequence (`req 10` finishes before `req 11`), while rejecting out-of-order processing start and
    reusing `reqId` while its used-descriptor write is still unfinished. -/
@[oasis "packed.ring.processing_and_completion_order" witness]
theorem witness_packed_processing_and_completion_order :
    let c0 : PackedIndex := { index := 0, wrapCounter := true }
    let c1 : PackedIndex := { index := 1, wrapCounter := true }
    let validTrace : List PackedOrderEvent := [
      .startProcess 10 c0 1,
      .startProcess 11 c1 1,
      .startWriteUsed 11 c0 1,
      .startWriteUsed 10 c1 1,
      .finishWriteUsed 10 1,
      .finishWriteUsed 11 0
    ]
    let badStartOrder : List PackedOrderEvent := [
      .startProcess 11 c1 1
    ]
    let badUnfinishedWriteIdCollision : List PackedOrderEvent := [
      .startProcess 10 c0 1,
      .startWriteUsed 10 c0 1,
      .startProcess 10 c1 1
    ]
    packedOrderTraceCheck 4 c0 c0 [] [] validTrace = true ∧
    packedOrderTraceCheck 4 c0 c0 [] [] badStartOrder = false ∧
    packedOrderTraceCheck 4 c0 c0 [] [] badUnfinishedWriteIdCollision = false := by
  decide

/-- Witness (§2.8.15, §2.8.16 `packed.desc.ownership_transitions`): Accepts a full
    `driver -> AVAIL -> device -> USED -> driver` slot cycle, and rejects both device mutation
    after `deviceFlipUsed` and driver mutation after `driverFlipAvail` prior to `deviceFlipUsed`. -/
@[oasis "packed.desc.ownership_transitions" witness]
theorem witness_packed_slot_ownership_transitions :
    packedSlotOwnershipTraceCheck .driverOwned
      [.driverWriteFields, .driverFlipAvail, .deviceWriteFields, .deviceFlipUsed, .driverWriteFields] = true ∧
    packedSlotOwnershipTraceCheck .driverOwned
      [.driverFlipAvail, .deviceFlipUsed, .deviceWriteFields] = false ∧
    packedSlotOwnershipTraceCheck .driverOwned
      [.driverFlipAvail, .driverWriteFields] = false := by
  decide

/-- Witness (§2.8.16 `packed.notify.drv_notification_payload_and_repeats`): Accepts repeated driver
    notifications without new descriptors as well as wraparound `(next_off, next_wrap)` payloads,
    while rejecting stale `next_off` or `next_wrap` values. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" witness]
theorem witness_packed_drv_notification_payload_and_repeats :
    let c0 : PackedIndex := { index := 0, wrapCounter := true }
    packedDrvNotifyTraceCheck 4 c0
      [.publishAvail 3, .notifyDevice 3 true, .notifyDevice 3 true,
       .publishAvail 2, .notifyDevice 1 false] = true ∧
    packedDrvNotifyTraceCheck 4 c0 [.publishAvail 3, .notifyDevice 2 true] = false ∧
    packedDrvNotifyTraceCheck 4 c0
      [.publishAvail 3, .publishAvail 2, .notifyDevice 1 true] = false := by
  decide

/-- Witness (§2.8.17, §2.8.18, §2.8.19 `packed.sg.device_list_limit`): With
    `maxChainDescriptors = some 2`, direct lists and indirect chains of length `2` are accepted,
    whereas length `3` exceeds the device limit (`packedSgDeviceListLimitCheck = false`), including
    when a 3-descriptor Packed chain contains a `len = 0` descriptor in `stepPackedQueue`. -/
@[oasis "packed.sg.device_list_limit" witness]
theorem witness_packed_sg_device_list_limit :
    let polLim : QueuePolicy := { QueuePolicy.oasisStrict with maxChainDescriptors := some 2 }
    let zeroLenDescs3 : List (Nat × PackedDesc) := [
      (0, { addr := 0x10000#64, len := 16#32, id := 1#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }),
      (1, { addr := 0x20000#64, len := 0#32,  id := 2#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }),
      (2, { addr := 0x30000#64, len := 16#32, id := 3#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_WRITE })
    ]
    packedSgDeviceListLimitCheck samplePackedCfg polLim 2 2 = true ∧
    packedSgDeviceListLimitCheck samplePackedCfg polLim 3 1 = false ∧
    packedSgDeviceListLimitCheck samplePackedCfg polLim 1 3 = false ∧
    (stepPackedQueue polLim sampleGuestRam256MiB (initPackedDevState samplePackedCfg)
      (.popAvail zeroLenDescs3 [])).2 =
      .faultTriggered (.chainLimitExceeded 3 2) := by
  decide

/-- Witness (§2.8.17 `packed.sg.ring_space_before_publish`): On a 4-slot ring with 1 published slot
    in flight, staging a 3-slot scatter-gather list upfront, writing its 2 tail slots without device
    completions, and publishing the head descriptor succeeds, whereas both starting a 4-slot list
    exceeding free capacity (`1 + 4 > 4`) and prematurely reclaiming unpublished staged slots via
    `.deviceMarkUsed` before `.publishHead` are rejected. -/
@[oasis "packed.sg.ring_space_before_publish" witness]
theorem witness_packed_sg_ring_space_before_publish :
    packedRingSpaceTraceCheck 4 1 none
      [.beginList 3, .writeTailSlot, .writeTailSlot, .publishHead, .deviceMarkUsed 4] = true ∧
    packedRingSpaceTraceCheck 4 1 none
      [.beginList 4, .deviceMarkUsed 1, .writeTailSlot, .writeTailSlot, .writeTailSlot, .publishHead] = false ∧
    packedRingSpaceTraceCheck 4 0 none
      [.beginList 3, .deviceMarkUsed 1, .writeTailSlot, .writeTailSlot, .publishHead] = false := by
  decide

/-- Witness (§2.8.19 `packed.indirect.table_and_chaining_rules`): Placing `VIRTQ_DESC_F_INDIRECT`
    in a `VIRTQ_DESC_F_NEXT`-linked scatter-gather list is rejected by both
    `packedIndirectAndChainingRulesCheck` and `packedChainSpecWithIndirect` (`.indirectInChainedList`). -/
@[oasis "packed.indirect.table_and_chaining_rules" witness]
theorem witness_packed_indirect_in_chained_list_rejected :
    let d0 : PackedDesc :=
      { addr := 0x10000#64, len := 16#32, id := 1#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
    let d1Ind : PackedDesc :=
      { addr := 0x50000#64, len := 32#32, id := 2#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT }
    let startIdx : PackedIndex := { index := 0, wrapCounter := true }
    packedIndirectAndChainingRulesCheck samplePackedIndirectCfg [d0, d1Ind] [] = false ∧
    packedChainSpecWithIndirect (ChainPolicy.oasis true) samplePackedIndirectCfg sampleGuestRam256MiB
      (oracleOfPackedList [(0, d0), (1, d1Ind)]) (oracleOfPackedList []) startIdx =
      .error (.indirectInChainedList 1 1) :=
  ⟨by decide, rfl⟩

/-! ## Completion 32-Bit Bounds, Notification Wrap, and `.Desc` Mode Witnesses -/

/-- `.completeUsed` with `bytesWritten = U32_MOD` (`2^32`, even when `writableCap ≥ 2^32`)
    is rejected with `QueueFaultReason.writeLengthOverflow32` on both Split and Packed Virtqueues,
    preventing silent 32-bit `len = 0` wraparound truncation. -/
@[oasis "split.used.len_and_write_bounds" witness]
theorem witness_completeUsed_u32_overflow_rejected :
    let stSplit : SplitDevState := {
      initSplitDevState sampleSplitCfg with
      inFlight := [{
        headIdx := 0, readable := [], writable := [],
        writableCap := U32_MOD + 64, stepsVisited := 1 }]
    }
    let stPacked : PackedDevState := {
      initPackedDevState samplePackedCfg with
      inFlight := [{
        wireId := 7#16, headSlot := 0, slotCount := 1,
        readable := [], writable := [], writableCap := U32_MOD + 64 }]
    }
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB stSplit
      (.completeUsed 0 U32_MOD)).2 =
      .faultTriggered (.writeLengthOverflow32 U32_MOD) ∧
    (stepPackedQueue QueuePolicy.oasisStrict sampleGuestRam256MiB stPacked
      (.completeUsed 7 U32_MOD)).2 =
      .faultTriggered (.writeLengthOverflow32 U32_MOD) := by
  decide

/-- Witness (§2.7.5.3.2, §2.7.5.2): On a Split Virtqueue of `size = 4`, a head indirect pointer
    descriptor (`step = 0`) referencing a full `4`-entry (`64`-byte) indirect table is accepted
    (`stepsVisited = 4`), whereas direct descriptors violating `VIRTIO_F_IN_ORDER` (`0 -> 2`)
    when `cfg.features.inOrder = true` are rejected. -/
@[oasis "split.indirect.device_table_handling" witness]
theorem witness_split_full_indirect_table_and_direct_inorder_violation :
    let cfg4 : VqConfig := { sampleSplitIndirectCfg with size := 4 }
    let cfg4InOrd : VqConfig := { cfg4 with features := { cfg4.features with inOrder := true } }
    let ptr4 : SplitDesc := { addr := 0x50000, len := 64, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    let ind4 : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x11000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 }),
      (2, { addr := 0x12000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 3 }),
      (3, { addr := 0x13000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let badInOrd : List (Nat × SplitDesc) := [
      (0, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 }),
      (2, { addr := 0x12000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    (match chainSpecWithIndirect (ChainPolicy.oasis true) cfg4 sampleGuestRam256MiB
        (oracleOfSplitList [(0, ptr4)]) (oracleOfSplitList ind4) 0 with
      | .ok vc => vc.stepsVisited == 4 && vc.totalBytes == 64
      | .error _ => false) = true ∧
    chainSpecWithIndirect (ChainPolicy.oasis true) cfg4InOrd sampleGuestRam256MiB
      (oracleOfSplitList badInOrd) (oracleOfSplitList []) 0 =
      .error (.directInOrderViolation 0 0 2) :=
  ⟨by decide, rfl⟩

/-- Witness (`AMB-07`): Under `QueuePolicy.oasisStrict`, an indirect descriptor table whose
    memory range overlaps the Split Used Ring (`.bufferAliasesRing`) or overlaps a writable payload
    buffer in the same chain (`.bufferSelfAliasing`) is strictly rejected by `stepSplitQueue`. -/
theorem witness_indirect_table_aliasing_rejected :
    let ptrAliasesUsed : SplitDesc :=
      { addr := BitVec.ofNat 64 sampleSplitIndirectCfg.usedRingAddr, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    let indClean : List (Nat × SplitDesc) := [
      (0, { addr := 0x80000, len := 64, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    let ptrAt50000 : SplitDesc :=
      { addr := 0x50000, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    let indOverlapsTable : List (Nat × SplitDesc) := [
      (0, { addr := 0x50000, len := 64, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitIndirectCfg)
      (.popAvail 1 0 [(0, ptrAliasesUsed)] indClean)).2 =
      .faultTriggered .bufferAliasesRing ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitIndirectCfg)
      (.popAvail 1 0 [(0, ptrAt50000)] indOverlapsTable)).2 =
      .faultTriggered .bufferSelfAliasing := by
  decide

/-! ## Split available-buffer notification checks (§2.7.10.1) -/

-- Infer the post-state from the constructor instead of reconstructing its updates.
private def afterStep {w w' : DriverWorld} (_ : DriverStep sampleGuestRam256MiB w w') :
    DriverWorld := w'

private def kickWorld (eventIdx : Bool) : DriverWorld :=
  DriverWorld.init (fun _ => 0) ⟨4, 0x1000, 0x2000, 0x3000, { eventIdx }⟩

private def publishOne (eventIdx : Bool) : DriverWorld :=
  let w := kickWorld eventIdx
  let d : SplitDesc := ⟨0x4000, 1, 0, 0⟩
  let staged := afterStep (DriverStep.stageDesc (w := w) 0 d (Nat.zero_lt_succ _)
    (by intro _ h; cases h))
  let ready := afterStep (DriverStep.stageAvailSlot (w := staged) 0 (Nat.zero_lt_succ _))
  afterStep (DriverStep.publishAvail (w := ready) ⟨0, [(0, d)]⟩ (Nat.zero_lt_succ _)
    (by intro h; cases h) (by intro _ h; cases h)
    (by
      dsimp only [ready, staged, afterStep, w, kickWorld, DriverWorld.init, initSplitDriverState,
        availSlotAddr, VqConfig.availRingAddr, VqConfig.descTableAddr]
      decide +kernel)
    { head_eq := rfl
      inBounds := by change ∀ p ∈ [(0, d)], p.1 < 4; simp
      fetched := by
        intro k h
        cases k with
        | zero =>
          dsimp only [ready, staged, afterStep, w, kickWorld, DriverWorld.init, initSplitDriverState,
            availSlotAddr, VqConfig.availRingAddr, VqConfig.descTableAddr, List.getElem_cons_zero]
          decide +kernel
        | succ k => simp at h
      linked := by simp
      last := by decide +kernel
      length_le := by change 1 ≤ 4; decide }
    { local_ok := by
        simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq]
        exact ⟨by decide +kernel, fun _ => RamLayout.validRange_sound (by decide +kernel)⟩
      order := by simp
      total := by change 1 ≤ U32_MOD; decide })

private def withSuppression (w : DriverWorld) (usedFlags availEvent : BitVec 16) : DriverWorld :=
  let mem := writeSpan w.mem w.drv.cfg.usedRingAddr (encodeLE16 usedFlags)
  { w with
    mem := writeSpan mem (availEventAddr w.drv.cfg) (encodeLE16 availEvent)
    ring := { w.ring with usedFlags, availEvent } }

private def checkKick (w : DriverWorld) : DriverWorld :=
  afterStep (DriverStep.checkAvailNotify (w := w))

#guard (kickWorld false).lastAvailKick == none
#guard (checkKick (kickWorld false)).lastAvailKick == some false
#guard (checkKick (publishOne false)).lastAvailKick == some true
#guard (checkKick (publishOne true)).lastAvailKick == some true
#guard (checkKick (withSuppression (publishOne false) 1 0)).lastAvailKick == some false
#guard (checkKick (withSuppression (publishOne true) 0 1)).lastAvailKick == some false

private theorem firstPublicationKicksOnce (eventIdx : Bool) :
    let checked := checkKick (publishOne eventIdx)
    checked.lastAvailKick = some true ∧ (checkKick checked).lastAvailKick = some false := by
  cases eventIdx <;> decide +kernel

end LeanVirtio
