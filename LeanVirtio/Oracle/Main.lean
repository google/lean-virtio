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

public import LeanVirtio.Oracle.Virtqueue.Eval
import all LeanVirtio.Oracle.Virtqueue.Eval
public import LeanVirtio.Oracle.Transport.Eval
import all LeanVirtio.Oracle.Transport.Eval
public import LeanVirtio.Oracle.Device.Eval
import all LeanVirtio.Oracle.Device.Eval
public import LeanVirtio.Oracle.Device.Session
import all LeanVirtio.Oracle.Device.Session
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed
import all LeanVirtio.Oracle.Virtqueue.Schema
import all LeanVirtio.Oracle.Virtqueue.FastEval
import all LeanVirtio.Oracle.Virtqueue.Clauses
import all LeanVirtio.Spec.Lifecycle.Status
import all LeanVirtio.Spec.Lifecycle.StateMachine
import all LeanVirtio.Spec.Lifecycle.ConfigSpace
import all LeanVirtio.Spec.Transport.QueueSlot
import all LeanVirtio.Spec.Transport.Pci
import all LeanVirtio.Spec.Transport.Mmio
import all LeanVirtio.Spec.Transport.Runtime
import all LeanVirtio.Oracle.Transport.Schema
import all LeanVirtio.Spec.Device.Framework
import all LeanVirtio.Spec.Device.Entropy.Protocol
import all LeanVirtio.Spec.Device.Console.Protocol
import all LeanVirtio.Spec.Device.Runtime
import all LeanVirtio.Spec.Device.Entropy.Runtime
import all LeanVirtio.Spec.Device.Console.Runtime
import all LeanVirtio.Oracle.Device.Schema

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
  IO.println ""
  IO.println "Stateful interactive device commands (stdin -> stdout):"
  for syn in LeanVirtio.Oracle.devSessionHelpSynopses do
    IO.println s!"  {syn}"

partial def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    printHelp
    return 0
  if args.contains "--version" || args.contains "-v" then
    IO.println "lean_virtio_oracle 1.4.0 (OASIS VIRTIO 1.4 Machine-Checked Specification)"
    return 0
  if args.contains "--self-test" then
    let rcDevSess ← LeanVirtio.Oracle.runDevSessionSelfTest
    if rcDevSess != 0 then
      return rcDevSess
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
    let rec loop (store : LeanVirtio.Oracle.SessionStore) (devStore : LeanVirtio.Oracle.DevSessionStore) : IO Unit := do
      let line ← stdin.getLine
      if line.isEmpty then
        pure ()
      else
        let trimmed := line.trimAscii.toString
        let (store', devStore', resp) :=
          if LeanVirtio.Oracle.isDevSessionLine trimmed then
            let (devStore', out) := LeanVirtio.Oracle.dispatchDevSessionCommand devStore trimmed
            (store, devStore', out)
          else
            match LeanVirtio.Oracle.dispatchDeviceLine? trimmed with
            | some out => (store, devStore, out)
            | none =>
              match LeanVirtio.Oracle.dispatchTransportLine? trimmed with
              | some out => (store, devStore, out)
              | none =>
                let (store', out) := LeanVirtio.Oracle.dispatchLineStateful store line
                (store', devStore, out)
        if !resp.isEmpty then
          stdout.putStrLn resp
          stdout.flush
        loop store' devStore'
    loop {} {}
    return 0
