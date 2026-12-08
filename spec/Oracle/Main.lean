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
# Standalone OASIS VIRTIO 1.4 Differential & Stateful Inspector Oracle CLI
-/
module

public import Oracle.Virtqueue.Eval
import all Oracle.Virtqueue.Eval
public import Oracle.Transport.Eval
import all Oracle.Transport.Eval
public import Oracle.Device.Eval
import all Oracle.Device.Eval
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
import all LeanVirtio.Core.Basic
import all LeanVirtio.Core.Features
import all LeanVirtio.Virtqueue.Common
import all LeanVirtio.Virtqueue.Split.Spec
import all LeanVirtio.Virtqueue.Packed.Spec
import all LeanVirtio.Virtqueue.State.QueueState
import all LeanVirtio.Virtqueue.State.Driver
import all LeanVirtio.Virtqueue.State.Device
import all LeanVirtio.Virtqueue.State.Coupled
import all LeanVirtio.Virtqueue.Consumer.Contracts
import all LeanVirtio.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Virtqueue.Ordering.Contract
import all LeanVirtio.Virtqueue.Ordering.Split
import all LeanVirtio.Virtqueue.Ordering.Packed
import all Oracle.Virtqueue.Schema
import all Oracle.Virtqueue.FastEval
import all Oracle.Virtqueue.Clauses
import all LeanVirtio.Transport.Lifecycle
import all LeanVirtio.Transport.ConfigSpace
import all LeanVirtio.Transport.Bridge
import all LeanVirtio.Transport.Pci
import all LeanVirtio.Transport.Mmio
import all LeanVirtio.Transport.BridgedRuntime
import all Oracle.Transport.Schema
import all LeanVirtio.Device.Common
import all LeanVirtio.Device.Entropy
import all LeanVirtio.Device.Console
import all LeanVirtio.Device.Bridged
import all LeanVirtio.Device.EntropyBridged
import all LeanVirtio.Device.ConsoleBridged
import all Oracle.Device.Schema

public section

def printHelp : IO Unit := do
  IO.println "lean_virtio_oracle: Standalone OASIS VIRTIO 1.4 Specification Differential Oracle"
  IO.println "Usage: lean_virtio_oracle [OPTIONS]"
  IO.println ""
  IO.println "Options:"
  IO.println "  --help       Show this help message"
  IO.println "  --version    Print version information"
  IO.println "  --self-test  Execute internal test vectors"
  IO.println ""
  IO.println "Protocol commands (stdin -> stdout):"
  for kind in LeanVirtio.Oracle.CommandKind.all do
    IO.println s!"  {kind.helpSynopsis}"
  IO.println ""
  IO.println "Transport state machine commands (stdin -> stdout):"
  for kind in LeanVirtio.Oracle.TransportCommandKind.all do
    IO.println s!"  {kind.helpSynopsis}"
  IO.println ""
  IO.println "Device specification commands (stdin -> stdout):"
  for kind in LeanVirtio.Oracle.DeviceCommandKind.all do
    IO.println s!"  {kind.helpSynopsis}"
  IO.println ""
  IO.println "Stateful inspector session commands (stdin -> stdout):"
  for syn in LeanVirtio.Oracle.sessionHelpSynopses do
    IO.println s!"  {syn}"

partial def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    printHelp
    return 0
  if args.contains "--version" || args.contains "-v" then
    IO.println "lean_virtio_oracle 1.4.0 (OASIS VIRTIO 1.4 Machine-Checked Specification)"
    return 0
  if args.contains "--self-test" then
    let rc0 ← LeanVirtio.Oracle.runDeviceSelfTest
    if rc0 != 0 then
      return rc0
    let rc1 ← LeanVirtio.Oracle.runTransportSelfTest
    if rc1 != 0 then
      return rc1
    LeanVirtio.Oracle.runSelfTest
  else
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    let rec loop (store : LeanVirtio.Oracle.SessionStore) : IO Unit := do
      let line ← stdin.getLine
      if line.isEmpty then
        pure ()
      else
        let trimmed := line.trimAscii.toString
        let (store', resp) :=
          match LeanVirtio.Oracle.dispatchDeviceLine? trimmed with
          | some out => (store, out)
          | none =>
            match LeanVirtio.Oracle.dispatchTransportLine? trimmed with
            | some out => (store, out)
            | none     => LeanVirtio.Oracle.dispatchLineStateful store line
        if !resp.isEmpty then
          stdout.putStrLn resp
          stdout.flush
        loop store'
    loop {}
    return 0
