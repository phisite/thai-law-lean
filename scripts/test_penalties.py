#!/usr/bin/env python3
"""Penalty extractor tests: Thai word-numeral parsing + snapshot pins."""
import importlib.util
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("gen_penalties", ROOT / "scripts" / "gen_penalties.py")
gp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gp)

class TestWordNumerals(unittest.TestCase):
    def test_values(self):
        for s, want in [("สาม", 3), ("สิบ", 10), ("สิบห้า", 15), ("ยี่สิบ", 20),
                        ("ยี่สิบห้า", 25), ("หกหมื่น", 60000), ("หนึ่งแสนห้าหมื่น", 150000),
                        ("สองพันห้าร้อย", 2500), ("หนึ่ง", 1), ("๑๐", 10)]:
            self.assertEqual(gp.parse_num(s), want, s)

class TestSnapshot(unittest.TestCase):
    def test_records(self):
        records, _ = gp.extract()
        self.assertEqual(len(records), 299)
        r334 = [r for r in records if r["sec"] == (334, 0)][0]
        self.assertEqual((r334["pmax"], r334["fmax"]), (3, 60000))
        for r in records:
            if r["pmin"] is not None and r["pmax"] is not None:
                self.assertLessEqual(r["pmin"], r["pmax"])
            if r["fmin"] is not None and r["fmax"] is not None:
                self.assertLessEqual(r["fmin"], r["fmax"])

    def test_penal_book1_data_generated(self):
        lean = (ROOT / "ThaiLaw" / "PenalBook1Data.lean").read_text(encoding="utf-8")
        self.assertEqual(lean.count("def exp_"), 8)
        for n in (59, 65, 66, 67, 73, 74, 75, 80):
            self.assertIn(f"def exp_{n} ", lean)

    def test_lean_file_pinned(self):
        lean = (ROOT / "ThaiLaw" / "Penalties.lean").read_text(encoding="utf-8")
        self.assertIn("penalBounds.length = 299", lean)

if __name__ == "__main__":
    unittest.main(verbosity=2)