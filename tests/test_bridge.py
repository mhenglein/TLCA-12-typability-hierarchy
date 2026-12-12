"""Small negative controls for the checker. No Lean installation needed."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from bridge import check


class ReplayTest(unittest.TestCase):
    def test_axioms(self):
        report = ("'A' depends on axioms: [propext,\n Quot.sound]\n"
                  "'B' does not depend on any axioms")
        self.assertEqual(check.audit_dependencies(["A", "B"], report, ["propext", "Quot.sound"]),
                         {"A": ["propext", "Quot.sound"], "B": []})
        with self.assertRaisesRegex(SystemExit, "Missing axiom report"):
            check.audit_dependencies(["C"], report, [])
        with self.assertRaisesRegex(SystemExit, "Unexpected axioms"):
            check.audit_dependencies(["A"], "'A' depends on axioms: [sorryAx]", ["propext"])

    def test_dependency_pin(self):
        with tempfile.TemporaryDirectory() as path, patch.object(check, "ROOT", Path(path)):
            manifest = {"packages": [{"rev": check.PIN, "inputRev": check.PIN, "url": check.UPSTREAM}]}
            (Path(path) / "lake-manifest.json").write_text(json.dumps(manifest))
            for replies in (["wrong"], [check.PIN, " M proof.lean"]):
                with patch.object(check, "output", side_effect=replies):
                    with self.assertRaisesRegex(SystemExit, "Missing pin or local changes"):
                        check.check_package()
            manifest["packages"][0]["inputRev"] = "main"
            (Path(path) / "lake-manifest.json").write_text(json.dumps(manifest))
            with self.assertRaisesRegex(SystemExit, "Wrong package or revision"):
                check.check_package()

    def test_receipts_do_not_overwrite(self):
        with tempfile.TemporaryDirectory() as path:
            dest = Path(path) / "old.json"
            dest.write_text("old")
            with (patch.object(sys, "argv", ["check.py", "--receipt", str(dest)]),
                  patch("sys.stderr"), self.assertRaises(SystemExit)):
                check.main()
            self.assertEqual(dest.read_text(), "old")
