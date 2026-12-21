"""Atomic publication of cloud receipts and the shared launch ledger.

HARNESS-04: receipts and ledger updates replace a complete JSON file through
a unique fsynced temporary; a failed replacement leaves the previous file
intact and removes the temporary. The fixed-path `.tmp` writers this replaced
could be overwritten by another writer or leave a half-written destination.
"""
import json
import os
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from cloud import receipt, ledger
from harness import storage
import tempdirs
import testkit


class AtomicCloudJson(testkit.GuardedTestCase):
    def setUp(self):
        self.tmp = tempdirs.TemporaryDirectory(prefix="tlx-cloud-storage-")
        self.addCleanup(self.tmp.cleanup)
        self.root = self.tmp.name

    def test_write_receipt_publishes_one_complete_json_and_ignores_fixed_tmp(self):
        directory = os.path.join(self.root, "result")
        os.makedirs(directory)
        decoy = os.path.join(directory, "cloud.json.tmp")
        with open(decoy, "w", encoding="utf-8") as f:
            f.write("another writer owns this")
        value = {"rev": "a" * 40, "verify_exit": 0, "phases_s": {"boot": 1}}
        path = receipt.write_receipt(directory, value)
        self.assertEqual(path, os.path.join(directory, "cloud.json"))
        self.assertEqual(json.loads(Path(path).read_text(encoding="utf-8")), value)
        self.assertEqual(Path(decoy).read_text(encoding="utf-8"), "another writer owns this")
        self.assertEqual(set(os.listdir(directory)), {"cloud.json", "cloud.json.tmp"})

    def test_failed_receipt_replace_preserves_old_json_and_removes_temporary(self):
        directory = os.path.join(self.root, "result")
        os.makedirs(directory)
        old = {"rev": "old", "verify_exit": 0}
        receipt.write_receipt(directory, old)
        before = Path(directory, "cloud.json").read_bytes()
        with mock.patch.object(storage.os, "replace", side_effect=OSError("interrupted")):
            with self.assertRaisesRegex(OSError, "interrupted"):
                receipt.write_receipt(directory, {"rev": "new", "verify_exit": 1})
        self.assertEqual(Path(directory, "cloud.json").read_bytes(), before)
        self.assertEqual(set(os.listdir(directory)), {"cloud.json"})

    def test_ledger_write_is_atomic_and_retains_previous_rows_on_failure(self):
        path = os.path.join(self.root, "ledger.json")
        book = ledger.LaunchLedger(path)
        first = [{"owner": "worker", "time": 1.0, "instance": "ins-1", "status": "launched"}]
        book.write(first)
        before = Path(path).read_bytes()
        decoy = path + ".tmp"
        with open(decoy, "w", encoding="utf-8") as f:
            f.write("another writer owns this")
        with mock.patch.object(storage.os, "replace", side_effect=OSError("interrupted")):
            with self.assertRaisesRegex(OSError, "interrupted"):
                book.write(first + [{"owner": "worker", "time": 2.0, "status": "launched"}])
        self.assertEqual(Path(path).read_bytes(), before)
        self.assertEqual({n for n in os.listdir(self.root) if not n.startswith(".")}, {"ledger.json", "ledger.json.tmp"})
        self.assertEqual(Path(decoy).read_text(encoding="utf-8"), "another writer owns this")
        # The passing control publishes the replacement without the decoy's bytes.
        book.write(first + [{"owner": "worker", "time": 2.0, "status": "launched"}])
        with ledger.LaunchLedger(path).locked() as rows:
            self.assertEqual(len(rows), 2)
        self.assertEqual(Path(decoy).read_text(encoding="utf-8"), "another writer owns this")

    def test_unreadable_ledger_is_refused_without_rewriting_it(self):
        path = os.path.join(self.root, "ledger.json")
        with open(path, "w", encoding="utf-8") as f:
            f.write("{broken")
        with self.assertRaises(ledger.CloudStop) as raised:
            with ledger.LaunchLedger(path).locked():
                pass
        self.assertEqual(raised.exception.code, 25)
        self.assertEqual(Path(path).read_text(encoding="utf-8"), "{broken")


if __name__ == "__main__":
    unittest.main()
