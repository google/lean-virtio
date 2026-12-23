# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Execute static test vectors in `tests/oracle/vectors/*.json` and negative parser/range checks against `lean_virtio_oracle`."""

from __future__ import annotations

import json
import os
import subprocess
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
LEAN_VIRTIO_DIR = TESTS_DIR.parents[1]
SPEC_DIR = LEAN_VIRTIO_DIR
VECTORS_DIR = TESTS_DIR / "vectors"


def _run_oracle_lines(lines: list[str]) -> list[str]:
    oracle_env = os.environ.get("LEAN_VIRTIO_ORACLE", "")
    oracle_bin = Path(oracle_env) if oracle_env else (LEAN_VIRTIO_DIR / ".lake" / "build" / "bin" / "lean_virtio_oracle")
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    cmd = [str(oracle_bin)] if oracle_bin.is_file() else ["lake", "exe", "lean_virtio_oracle"]
    proc = subprocess.run(
        cmd,
        cwd=str(LEAN_VIRTIO_DIR),
        env=env,
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    return [ln for ln in proc.stdout.splitlines() if ln.strip()]


def _b(v: bool) -> str:
    return "1" if v else "0"


class TestOracleVectors(unittest.TestCase):
    def test_virtq_need_event_vectors(self) -> None:
        doc = json.loads((VECTORS_DIR / "virtq_need_event.json").read_text(encoding="utf-8"))
        cmds = [
            f"VIRTQ_NEED_EVENT|{v['event_idx']}|{v['new_idx']}|{v['old_idx']}"
            for v in doc["vectors"]
        ]
        out = _run_oracle_lines(cmds)
        expected = [f"RES|{_b(v['expected'])}" for v in doc["vectors"]]
        self.assertEqual(out, expected)

    def test_packed_cursor_advance_vectors(self) -> None:
        doc = json.loads((VECTORS_DIR / "packed_cursor_advance.json").read_text(encoding="utf-8"))
        cmds = [
            f"PACKED_CURSOR_ADVANCE|{v['cur_idx']}|{_b(v['cur_wrap'])}|{v['add_val']}|{v['size']}"
            for v in doc["vectors"]
        ]
        out = _run_oracle_lines(cmds)
        expected = [f"RES|{v['expected_idx']}|{_b(v['expected_wrap'])}" for v in doc["vectors"]]
        self.assertEqual(out, expected)

    def test_packed_notify_obligation_vectors(self) -> None:
        doc = json.loads((VECTORS_DIR / "packed_notify_obligation.json").read_text(encoding="utf-8"))
        cmds = [
            "PACKED_NOTIFY_OBLIGATION|1|"
            f"{v['mode']}|{v['ring_size']}|{v['event_idx']}|{_b(v['event_wrap'])}|"
            f"{v['old_idx']}|{_b(v['old_wrap'])}|{v['new_idx']}|{_b(v['new_wrap'])}"
            for v in doc["vectors"]
        ]
        out = _run_oracle_lines(cmds)
        expected = [
            f"RES|{_b(v['expected'])}|{'MUST' if v['expected'] else 'SHOULD_NOT'}"
            for v in doc["vectors"]
        ]
        self.assertEqual(out, expected)
        # Reserved (mode=3) and unnegotiated Desc (ei=0, mode=2) emit MAY
        extra_out = _run_oracle_lines([
            "PACKED_NOTIFY_OBLIGATION|1|3|256|0|1|0|1|5|1",
            "PACKED_NOTIFY_OBLIGATION|0|2|256|254|1|250|1|4|0",
        ])
        self.assertEqual(extra_out, ["RES|0|MAY", "RES|0|MAY"])

    def test_layout_and_decode_commands(self) -> None:
        cmds = [
            "SPLIT_LAYOUT_WF|256|4096|12288|16384|0,268435456",
            "SPLIT_LAYOUT_WF|300|4096|12288|16384|0,268435456",
            "PACKED_LAYOUT_WF|300|4096|12288|12304|0,268435456",
            "PACKED_LAYOUT_WF|300|4098|12288|12304|0,268435456",
            "DECODE_SPLIT_DESC_LE|0,16,0,0,0,0,0,0,64,0,0,0,2,0,1,0",
            "DECODE_PACKED_DESC_LE|0010000000000000400000002a008200",
            "DECODE_SPLIT_DESC_LE|ffffffffffffffffffffffff0080ffff",
            "DECODE_PACKED_DESC_LE|000000000000008000000080ffff0080",
        ]
        expected = [
            "RES|1",
            "RES|0",
            "RES|1",
            "RES|0",
            "RES|OK|4096|64|2|1",
            "RES|OK|4096|64|42|130",
            "RES|OK|18446744073709551615|4294967295|32768|65535",
            "RES|OK|9223372036854775808|2147483648|65535|32768",
        ]
        self.assertEqual(_run_oracle_lines(cmds), expected)

    def test_consumer_contract_vectors(self) -> None:
        doc = json.loads((VECTORS_DIR / "consumer_contracts.json").read_text(encoding="utf-8"))
        cmds = [
            f"CONSUMER_ACCESS_AUDIT|{v['readable']}|{v['writable']}|"
            f"{v['payload_len']}|{v['reported_used_len']}|{v['ops']}"
            for v in doc["vectors"]
        ]
        out = _run_oracle_lines(cmds)
        expected = [
            f"RES|{_b(v['expected_access'])}|{_b(v['expected_used_len'])}|"
            f"{_b(v['expected_access'] and v['expected_used_len'])}"
            for v in doc["vectors"]
        ]
        self.assertEqual(out, expected)
        exec_out = _run_oracle_lines([
            "CONSUMER_ACCESS_AUDIT|65536,8|131072,8|4|4|R:65536,4;W:131072,4,4;D:131076,4|exec",
        ])
        self.assertEqual(
            exec_out,
            ["RES|1|1|1|9723801650969583565|12146076553082977013|2779289874170529865"],
        )

    def test_consumer_worker_trace(self) -> None:
        cmds = [
            "CONSUMER_WORKER_TRACE|packed|8|0|0|0|1|POP:10:3;UNPOP;POP:10:3",
            "CONSUMER_WORKER_TRACE|packed|8|1|0|0|1|POP:10:2;POP:11:3;SAVE_LOAD;COMPLETE:11:4;COMPLETE:10:4",
            "CONSUMER_WORKER_TRACE|packed|8|0|0|0|1|NOTIFY_DATA:8",
            "CONSUMER_WORKER_TRACE|split|256|0|4|65530|1|PENDING;BATCH:OK,REJ_RET",
            "CONSUMER_WORKER_TRACE|split_exec|4|1|65535|65535|0|PUB:0:4:4;STEP:4:4:16;PUB:2:32:4;STEP:4:4:16",
            "CONSUMER_WORKER_TRACE|packed_exec|4|1|3|3|1|PUB:42:4:1:3;STEP:0:3:16",
        ]
        expected = [
            "RES|3:1|0:1|1|6|3|0|0|POP_10@0.1->3.1,UNPOP_10@0.1,POP_10@0.1->3.1",
            "RES|5:1|5:1|0|5|0|5|0|POP_10@0.1->2.1,POP_11@2.1->5.1,MIGRATED,COMP_0.1,COMP_5.1",
            "RES|0:1|0:1|0|0|0|0|1|NOTIFY_OOB_REJECT",
            "RES|4|65532|65532|0|2|2|0|PEND_1,BATCH_65532_0",
            "RES|1|1|1|0|0|0|PUB_0,COMP_0_4_0_1_4_11633817594370276473,PUB_2,COMP_2_0_1_0_0_14695981039346656037",
            "RES|0:0|0:0|0|3|0|PUB_42@3,COMP_42_3_0_1_3_1574973551312246902",
        ]
        self.assertEqual(_run_oracle_lines(cmds), expected)

    def test_strict_parser_and_range_rejections(self) -> None:
        cmds_and_expected = [
            ("NO_SUCH_COMMAND|1|2", "ERR|UNKNOWN_CMD"),
            ("VIRTQ_NEED_EVENT|6 5|1|0", "ERR|PARSE"),
            ("VIRTQ_NEED_EVENT|abc|1|0", "ERR|PARSE"),
            ("VIRTQ_NEED_EVENT|65536|1|0", "ERR|RANGE"),
            ("VIRTQ_NEED_EVENT|0|65536|0", "ERR|RANGE"),
            ("PACKED_CURSOR_ADVANCE|0|1|5|0", "ERR|DIV_ZERO"),
            ("PACKED_CURSOR_ADVANCE|256|1|5|256", "ERR|RANGE"),
            ("PACKED_CURSOR_ADVANCE|0|2|5|256", "ERR|RANGE"),
            ("PACKED_CURSOR_ADVANCE|0|true|5|256", "ERR|PARSE"),
            ("PACKED_NOTIFY_OBLIGATION|1|4|256|0|1|0|1|1|1", "ERR|RANGE"),
            ("PACKED_NOTIFY_OBLIGATION|1|2|0|0|1|0|1|0|1", "ERR|RANGE"),
            ("PACKED_NOTIFY_OBLIGATION|1|2|256|256|1|0|1|1|1", "ERR|RANGE"),
            ("SPLIT_STATEFUL_NOTIFY|1|0|0|65536|0|1", "ERR|RANGE"),
            ("SPLIT_QUEUE_TRACE|invalid_pol|16|K:0", "ERR|PARSE"),
            ("SPLIT_QUEUE_TRACE|0|16|K:0", "ERR|PARSE"),
            ("SPLIT_QUEUE_TRACE|1|16|K:0", "ERR|PARSE"),
            ("SPLIT_QUEUE_TRACE|oasis|0|K:0", "ERR|RANGE"),
            ("SPLIT_QUEUE_TRACE|oasis|8|P:1:0:18446744073709551616:1:0", "ERR|RANGE"),
            ("SPLIT_QUEUE_TRACE|oasis|8|P:1:0:65536:4294967296:0", "ERR|RANGE"),
            ("PACKED_QUEUE_TRACE|oasis|8|PM:0,65536,1,65536,128:NONE", "ERR|RANGE"),
            ("PACKED_STATEFUL_TRACE|0|1,2,0,1", "ERR|RANGE"),
            ("PACKED_STATEFUL_TRACE|8|1,4,0,1", "ERR|RANGE"),
            ("PACKED_STATEFUL_TRACE|8|1,2,8,1", "ERR|RANGE"),
            ("DECODE_SPLIT_DESC_LE|0,1,2", "ERR|PARSE"),
            ("DECODE_SPLIT_DESC_LE|256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0", "ERR|RANGE"),
            ("PACKED_CHAIN_WALK|8|2|0|1|0,65536|-|NONE", "ERR|RANGE\tERR|RANGE"),
            ("CONSUMER_ACCESS_AUDIT|65536,16|-|0|0|X:65536,4", "ERR|PARSE"),
            ("SPLIT_CONSUMER_STEP|0|0|0|0|32|0|0,262144|-", "ERR|RANGE\tERR|RANGE"),
        ]
        out = _run_oracle_lines([c for c, _ in cmds_and_expected])
        self.assertEqual(out, [e for _, e in cmds_and_expected])


if __name__ == "__main__":
    unittest.main()
