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

# `convert_log.py`: Zero-Code Text Log to `lv-trace-v1` Converter

If your VIRTIO device already logs register accesses (and optionally queue
activity) as structured text, `convert_log.py` maps those log lines into an
[`lv-trace-v1`](../audit/TRACE_FORMAT.md) JSONL trace using a JSON or TOML regex
rule file — **without modifying the device**.

> **Scope note:** Existing device logs rarely capture full descriptor chains,
> ring cursors, and written guest-memory byte spans. In practice this path is
> best suited to **transport-layer** audits (register accesses plus `used_irq`).
> Use [`lv_trace_recorder.h`](README.md) when you also want full queue-layer
> auditing.

Requires **Python 3.11+** (stdlib only; uses `tomllib`).

## Quickstart

Run from the repository root (the example log is a synthetic log matching
`toy_device --mmio`):

```bash
python3 -B conformance/auditor/recorder/convert_log.py \
    conformance/auditor/recorder/examples/example_rules.json \
    conformance/auditor/recorder/examples/example_device.log \
    -o /tmp/from_log.jsonl --stats

python3 -B conformance/auditor/audit/lv_audit.py audit --explain /tmp/from_log.jsonl
```

## Rule File Format (JSON or TOML)

Each rule pairs a Python regular expression (with named capture groups) with one
action:

| Action | Effect |
| :--- | :--- |
| `"emit": {...}` | Write one record immediately (e.g. a `reg` record per register log line). |
| `"header": {...}` | Build the trace header from a log line, merged over the optional static `"header"` object. |
| `"begin": {...}` | Start a pending record (e.g. a `split` service step) under `"key"` (e.g. `"{q}"`). |
| `"append": {"<list field>": item}` | Append to a list field of the pending record (`descs`, `avail_ring`, `used`, `dirty`, ...). The field name may itself be a template. |
| `"set": {...}` | Merge fields into the pending record. |
| `"end": true` | Flush and emit the pending record. |

### Template Rules

- A template string that is exactly `"{name}"` becomes the value of capture group
  `name`. Decimal text becomes an integer and `true`/`false` become booleans;
  other text stays a string (`0x` hex strings are valid `lv-trace-v1` integers).
- `"values"` maps raw log text to JSON values per group, e.g.
  `{"irq": {"yes": true, "no": false}}`.
- Fields whose capture group did not participate in the match are omitted.
- The first matching rule wins; lines matching no rule are ignored.
- Logs are read as UTF-8, replacing undecodable bytes with `U+FFFD`.

## Diagnostics & Exit Codes

The converter reports warnings for the following problems and exits `1` when
`--strict` is passed (**use `--strict` in CI**):

- A matched line whose rule cannot be applied (e.g. unknown capture group, or
  `append`/`set`/`end` with no pending record) — skipped and counted as
  `dropped` in `--stats`.
- A pending record that never received an `end` rule.
- **No log line matched any rule, or no record besides the header was produced**
  (catches silent log-format drift that would otherwise look like an empty
  conformant trace).

| Exit code | Meaning |
| :---: | :--- |
| `0` | Success. |
| `1` | One or more problems detected with `--strict`. |
| `2` | Bad or unreadable rule file (malformed JSON/TOML, non-UTF-8, invalid schema), missing input, or I/O error. |
