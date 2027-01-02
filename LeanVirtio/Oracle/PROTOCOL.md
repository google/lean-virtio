<!--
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
-->

# `lean_virtio_oracle` Line Protocol — Contract v1

This document is the versioned contract between the compiled oracle
(`lean_virtio_oracle`, built from `LeanVirtio/Oracle/`) and any client: the tools in
`conformance/`, or your own harness in any language. It describes **protocol
v1**, the protocol shipped with lean-virtio **v0.1.x**.

The authoritative list of command synopses is always
`lean_virtio_oracle --help`. This file states the framing rules and stability
guarantees that hold across all of them.

## 1. Process model

| Invocation | Behavior | Exit code |
|---|---|---|
| `lean_virtio_oracle --help` (`-h`) | Prints the command synopses. | `0` |
| `lean_virtio_oracle --version` (`-v`) | Prints one line: `lean_virtio_oracle <x.y.z> (...)`. | `0` |
| `lean_virtio_oracle --self-test` | Runs the built-in device, transport and queue self-tests. | `0` on pass, non-zero on failure |
| `lean_virtio_oracle` (no flags) | Line-protocol server on stdin/stdout (below). | `0` at EOF |

The server is a single-threaded, deterministic, pure function of its input
stream. It performs no file or network I/O, keeps no state across processes,
and never reads guest memory: clients send it *observations*, and it returns
*verdicts*. One long-lived process may serve an unbounded number of requests;
one subprocess open per run.

## 2. Framing

1. **One line in, one line out.** Each request is a single line of printable
   ASCII terminated by `\n`. For every non-blank request the oracle writes
   exactly one response line terminated by `\n` and flushes stdout before
   reading the next request. Responses arrive in request order.
2. **Whitespace.** Leading and trailing ASCII whitespace (including a trailing
   `\r`) is trimmed before dispatch.
3. **Blank and comment lines produce no response.** A request that is empty
   after trimming, or whose first non-whitespace character is `#`, is ignored
   with no output. Clients that count responses must therefore never send blank
   or `#`-prefixed lines.
4. **EOF ends the session.** Closing stdin makes the server exit with code `0`.
   All in-memory sessions are discarded.
5. **No stderr protocol.** Nothing on stderr is part of the contract.
6. **Numbers.** Unless a synopsis says otherwise, integers are unsigned
   decimal. Virtqueue pipe commands accept decimal integers only (except fields
   explicitly documented as hex); Transport and Device pipe commands,
   `SESSION_*`, and `DEV_*` commands also accept a `0x`/`0X` hex prefix on numeric fields.
   A value outside a field's documented width (e.g. `70000` for a `u16`, or a
   feature mask at or above `2^160` in Transport commands) is answered with
   `ERR|RANGE` (or `ERR invalid_init_args` for `SESSION_INIT*`).

### 2.1 Two grammar families

The oracle hosts two request grammars, distinguished by the first token:

- Use **Pipe commands** for stateless, one-shot checks (layout validation, single-step arithmetic, transport/device trace replay, or unit test vectors).
- Use **Session commands** (`SESSION_*`, `DEV_*`) when auditing a sequence of virtqueue service steps against persistent shadow ring state (as `lv_audit.py` does) or driving an interactive PCI/MMIO VIRTIO 1.4 device instance over stdin/stdout.

| Family | Request shape | Success response | Error response |
|---|---|---|---|
| **Pipe commands** (stateless): every command in `--help` except the session blocks | `CMD\|field\|field\|...` | `RES\|...` (or `<strict>\t<perm>` on dual-lane commands below) | `ERR\|<CODE>` (or `<strict>\t<perm>`) |
| **Session commands** (stateful): `SESSION_*`, `DEV_*`, `CLAUSE_CATALOG` | `CMD arg arg ...` (ASCII whitespace; `CLAUSE_CATALOG` also accepts `\|`) | `OK [<id> \| key=val ...]`, `VERDICT ...`, `CLAUSE ...`, `CLAUSES ...` | `ERR <reason>` |

Two Virtqueue pipe commands — `PACKED_CHAIN_WALK` and `SPLIT_CONSUMER_STEP` —
evaluate both strict and permissive specification lanes in one request and emit
two tab-separated responses on the single output line (`RES|...\tRES|...`, or
`ERR|<CODE>\tERR|<CODE>` on error).

**`ERR|` framing (pipe family).** A response beginning with `ERR|` means the
request was *not evaluated*. The token after `|` is an upper-case machine code;
v1 defines:

| Code | Meaning |
|---|---|
| `ERR\|UNKNOWN_CMD` | The first token is not a known command (except unknown `SESSION_*`-prefixed lines, which return `ERR unknown_session_command`, and unknown `DEV_*`-prefixed lines, which return `ERR unknown_dev_command`). |
| `ERR\|PARSE` | Wrong arity, a non-numeric field, or a malformed sub-list. |
| `ERR\|RANGE` | A field parsed but is outside its documented domain (e.g. a `u16` above 65535, or a Transport feature mask `>= 2^160`). |
| `ERR\|DIV_ZERO` | A zero divisor or ring size was passed to modular arithmetic (e.g. `PACKED_CURSOR_ADVANCE` with `queue_size = 0`). |
| `ERR\|QUEUE` | The ring layout in the request is not well formed, for a command that requires a well-formed layout before it can evaluate anything. |

Match on the `ERR|` prefix and the code token, which runs up to the next
`|`, tab or end of line. Do not match the whole line: some commands append
further detail after the code, and dual-lane commands emit a second response
after `\t`.

A spec **violation is never an `ERR|`**. Violations are reported inside a
`RES|...` payload (e.g. per-step `E:<TOKEN>` markers in transport and device
traces), because the oracle did evaluate the request.

**`ERR ` framing (session family).** Session-management failures use a single
space and a lower-case `snake_case` reason, e.g. `ERR unknown_session`,
`ERR unknown_session_command`, `ERR invalid_session_id`, `ERR invalid_init_args`,
`ERR unknown_device`, `ERR unknown_dev_command`, `ERR region_transport_mismatch`,
`ERR clause_id_out_of_range`. `CLAUSE_CATALOG` accepts no arguments (returns
`CLAUSES <n>`), `<id>`, or `ALL` (and accepts either space or `|` as separator).
A malformed `SESSION_STEP[_PACKED]` is *not* framed as `ERR`. It is answered
with a `VERDICT` whose `outcome=4` (protocol error) and whose `reason=` names
the problem, so that a step always yields exactly one `VERDICT` line.

Clients should treat any response that starts with `ERR` (either form) as "not
evaluated" and report it as a harness or input error, not as a conformance
verdict. The suite's tools map it to exit code `2`.

### 2.2 The `VERDICT` line

`SESSION_STEP` and `SESSION_STEP_PACKED` answer with a single line of
space-separated `key=value` pairs, in this order:

```
VERDICT outcome=<0..4> needs_reset=<0|1> fault=<n> obligation=<n> err=<n> clauses=<c0>,<c1>,<c2>,<c3> used_id=<n> used_len=<n> writable_cap=<n> reason=<token>
```

| Key | Meaning |
|---|---|
| `outcome` | `0` ok, `1` driver violation tolerated, `2` spec violation, `3` safety or consumer-contract bug, `4` protocol error |
| `clauses` | Up to four queue clause ids. `65535` means "empty slot". Resolve an id with `CLAUSE_CATALOG <id>`, or with `conformance/auditor/explain/`. |
| `reason` | A `snake_case` token, and the last key on the line. |

The remaining codes (`fault`, `obligation`, `err`) are defined in
`LeanVirtio/Oracle/Virtqueue/Session.lean`. New keys may only ever be *appended*
before `reason=` in a later minor protocol version (see §4), so parse by key,
not by position.

### 2.3 Interactive `DEV_*` device sessions

The `DEV_*` family exposes stateful PCI (§4.1) and MMIO (§4.2) VIRTIO 1.4
devices backed directly by `LeanVirtio.Spec.*` (`oasisStrict`), allowing
external harnesses in any language to drive the executable specification
interactively over stdin/stdout without linking Lean:

- `DEV_INIT <pci|mmio> <transport|entropy|console> <ram_regions_csv> [<key=value> ...]`
  allocates a device handle (`OK <dev_id>`). Optional `key=value` knobs include
  `queues=<csv>`, `queue_max=<n>`, `features=<mask>`, `msix=<0|1>`,
  `msix_table=<n>`, `sriov=<0|1>`, `admin_idx=<n>`, `admin_num=<n>`,
  `admin_max=<n>`, `device_id=<n>`, `vendor_id=<n>`, `config_size=<n>`,
  `config_hex=<hex>`, `shm=<base:len,...|->`, `singleport=<0|1>`,
  `max_ports=<n>`, `no_emerg=<0|1>`, `cols=<n>`, `rows=<n>`, and
  `max_chunk=<n|none>`.
- `DEV_READ`, `DEV_WRITE`, `DEV_QUEUE_INFO`, `DEV_POP_{SPLIT,PACKED}`,
  `DEV_COMPLETE_{SPLIT,PACKED}`, and `DEV_MSIX_COUNT` return `OK key=value ...`
  lines (parse by key, not position).
- For `transport` devices, `DEV_POP_*` validates descriptor chains and returns
  guest physical `readable`/`writable` ranges, and `DEV_COMPLETE_*` takes the
  caller-supplied `<used_len_u32>` (`resp=-`). For `entropy` (§5.4) and
  `console` (§5.3) devices, `DEV_COMPLETE_*` takes `<read_hex|->` and returns
  device-generated response bytes in `resp=<hex|->`.
- Register writes to `queue_reset = 1` (§2.6.1) or §3.4 `SUSPEND`/`RESUME`
  transitions complete synchronously inside `DEV_WRITE`.

## 3. Command families (v1)

These families are part of the v1 contract. Run `lean_virtio_oracle --help`
for the exact field list of each command.

| Family | Commands | Spec area |
|---|---|---|
| Notification arithmetic | `VIRTQ_NEED_EVENT`, `PACKED_NOTIFY_OBLIGATION`, `SPLIT_STATEFUL_NOTIFY`, `PACKED_STATEFUL_NOTIFY` | §2.7.7, §2.7.10, §2.8.10 |
| Ring layout and descriptors | `SPLIT_LAYOUT_WF`, `PACKED_LAYOUT_WF`, `DECODE_SPLIT_DESC_LE`, `DECODE_PACKED_DESC_LE`, `PACKED_CURSOR_ADVANCE` | §2.7.1–§2.7.5, §2.8.1–§2.8.7 |
| Chain walking | `SPLIT_INDIRECT_CHAIN_WALK`, `PACKED_INDIRECT_CHAIN_WALK`, `PACKED_CHAIN_WALK` | §2.7.5.3, §2.8.7 |
| Queue traces | `SPLIT_QUEUE_TRACE`, `PACKED_QUEUE_TRACE`, `PACKED_STATEFUL_TRACE` | §2.7, §2.8 |
| Consumer contracts | `CONSUMER_ACCESS_AUDIT`, `SPLIT_CONSUMER_STEP`, `CONSUMER_WORKER_TRACE` | §2.7.4, §2.8.4 |
| Transport | `TRANSPORT_LIFECYCLE`, `TRANSPORT_PCI_TRACE`, `TRANSPORT_MMIO_TRACE`, `TRANSPORT_FEATURE_NEGOTIATE`, `TRANSPORT_NOTIFY_DECODE`, `TRANSPORT_CONFIG_TRACE` | §2.1–§2.6, §3.1–§3.4, §4.1–§4.2, §6 |
| Devices | `DEVICE_ENTROPY_CONFIG`, `DEVICE_ENTROPY_REQUEST`, `DEVICE_ENTROPY_TRACE`, `DEVICE_CONSOLE_CONFIG`, `DEVICE_CONSOLE_CONTROL`, `DEVICE_CONSOLE_TRACE` | §5.3, §5.4 |
| Stateful inspector sessions | `SESSION_INIT`, `SESSION_INIT_PACKED`, `SESSION_STEP`, `SESSION_STEP_PACKED`, `SESSION_RESET`, `SESSION_FREE` | §2.7, §2.8 (device side) |
| Stateful interactive devices | `DEV_INIT`, `DEV_FREE`, `DEV_SET_MSIX`, `DEV_READ`, `DEV_WRITE`, `DEV_QUEUE_INFO`, `DEV_POP_SPLIT`, `DEV_POP_PACKED`, `DEV_COMPLETE_SPLIT`, `DEV_COMPLETE_PACKED`, `DEV_MSIX_COUNT`, `DEV_CONFIG_CHANGE` | §2.1–§4.2, §5.3, §5.4 (interactive PCI/MMIO device) |
| Clause catalog | `CLAUSE_CATALOG [<id>]` | queue clause ids |

Worked request and response pairs for most families are in `tests/oracle/vectors/*.json`.

**Not part of the contract.** Any command that the binary accepts but that
`--help` does not list (internal generator, filter, and arbitration helpers)
is unstable. It may change or disappear in any release. Clients must not
depend on it.

### Device queue responses (unreleased)

The oracle built from this source uses v1 framing. Its device queue rejection
tag is not compatible with the v0.1.x contract (§4).

`DEVICE_CONSOLE_TRACE` and `DEVICE_ENTROPY_TRACE` report `D_REJECTED` when
an `EPOP_*`, `ECOMP_*`, `ENOTIFY_*` or `ESERVE_*` step cannot run because of
device status, queue state, queue index or ring format. The result does not
identify which check failed. `D_IDLE` means the queue had no available request.
Transport operations, kicks and explicit entropy fills (`EFILL`) have their
own result tags.

### Console control responses

`DEVICE_CONSOLE_CONTROL` reports `RES|ready|activePorts|unansweredPorts|queued|results`.
`RXC:capacity` reads one control message. Only delivery of `CONSOLE_PORT` counts as
receipt. `unansweredPorts` lists distinct port IDs with no later driver `GOPEN:id:1`
in the observed trace, or `-` if none. Device `DOPEN` messages do not count.
An unanswered receipt in a trace prefix is not a verdict on driver compliance.

### Configuration generation

`UC` marks device-specific configuration data dirty. The next successful data
read increments the generation once and clears the flag. Reading the generation
register or attempting an invalid read leaves the flag unchanged. The register
is 8 bits on PCI and 32 bits on MMIO.

`TRANSPORT_CONFIG_TRACE` reports the unwrapped increment count and the register
value separately. `BUMP:n` advances both directly. `SNAP64` runs an isolated
probe: each attempt reads generation, low word, high word, then generation.
Scheduled updates apply before the corresponding step, in input order for ties.

### 3.1 Example session

```text
> VIRTQ_NEED_EVENT|65533|3|65530
< RES|1
> NOT_A_COMMAND
< ERR|UNKNOWN_CMD
> CLAUSE_CATALOG 0
< CLAUSE 0 split.layout.queue_size_power_of_two 2.7.1
> SESSION_FREE 99
< ERR unknown_session
> DEV_INIT mmio transport 0x10000:0x100000 device_id=2
< OK 1
> DEV_READ 1 mmio 0x00 4
< OK rc=0 val=0x74726976
> DEV_FREE 1
< OK
```

## 4. Stability policy for v0.1.x

The protocol version is `1` for every lean-virtio `v0.1.x` release. Within
v0.1.x:

**Guaranteed (no breaking changes):**

- The framing rules in §2: one line in and one line out, trimming, blank-line
  silence, EOF exit, the two error framings, and `ERR`-prefixed means "not
  evaluated".
- The name, field order and field meaning of every command listed by `--help`
  in the families of §3.
- The leading token of every response (`RES|`, `ERR|`, `OK`, `ERR `, `VERDICT`,
  `CLAUSE`, `CLAUSES`), and the position and meaning of existing `RES|` fields.
- Existing `VERDICT` keys and the numeric codes of `outcome`. Queue clause ids
  0..63 keep their names and meanings.
- `ERR|` codes listed in §2.1 keep their meaning.

**Allowed in a v0.1.x patch release (additive only):**

- New commands, which `--help` lists once they are stable.
- New optional *trailing* request fields, such as the `[|...]` suffixes
  already present on several commands.
- New `VERDICT` keys inserted before `reason=`.
- New `ERR|` codes and new `ERR <reason>` tokens.
- New queue clause ids above 63.
- Verdict corrections: when a spec bug fix in `LeanVirtio/Spec/` changes the verdict for
  some input, the release notes say so explicitly. The *format* stays stable;
  the *verdict* follows the machine-checked specification.

**Requires a new protocol version (v0.2 or later):** removing or renaming a
command, reordering fields, or changing response framing.

**Client guidance:** parse `VERDICT` by key, ignore unknown keys and trailing
fields, and treat any `ERR` prefix as a harness error.

**Identifying a binary.** `lean_virtio_oracle --version` reports the OASIS
specification version the oracle implements (`1.4.0`), not the suite release.
Record the release tag or source commit (`git rev-parse HEAD`) and the
`--version` line next to your results.

## 5. Obtaining the oracle

- **From source.** Install [`elan`](https://github.com/leanprover/elan) (the
  Lean toolchain is pinned in `lean-toolchain`) and run
  `lake build lean_virtio_oracle`. This produces
  `.lake/build/bin/lean_virtio_oracle`, which is the default path for every
  tool in `conformance/`.
- **Relocating a built binary.** Prebuilt binaries are not currently published
  as GitHub Release assets. Once built from source, `lean_virtio_oracle` is a
  standalone executable that can be copied to hosts without Lean and passed to
  the tools with `--oracle PATH` or `LEAN_VIRTIO_ORACLE=PATH`.
