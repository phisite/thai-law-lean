#!/usr/bin/env python3
"""Independent tests for the FY2568 budget reconciliation inputs and outputs."""
import csv
import hashlib
import json
import pathlib
import unittest
from collections import defaultdict
from decimal import Decimal

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCES = ROOT / "sources"
RESULTS = ROOT / "results"
SCALE = Decimal(10_000)
EXPECTED_HASHES = {
    "bb-group-byaspect-2568.csv": "9a44584b67c38a7cf4a36282f4e58ba319ad40868de746c6b6ce37bfe6e5bf90",
    "bb-stg-2568.csv": "74c51cda09e375bb3c3b3db805caf9e6d5658a97f7c5b3a95f93d87525fa1814",
    "bb-transaction-type-2568.csv": "fd22eb333762abadf0164d15833f95ca557a05544dfd7878c3f3e739befbe73f",
}


def read_csv(name):
    with (SOURCES / name).open(encoding="utf-8-sig", newline="") as fh:
        return list(csv.DictReader(fh))


def exact_units(text):
    value = Decimal((text or "").strip() or "0") * SCALE
    if value != value.to_integral_value():
        raise AssertionError(f"not an exact multiple of 100 baht: {text!r}")
    return int(value)


class BudgetReconciliationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.groups = read_csv("bb-group-byaspect-2568.csv")
        cls.strategy = read_csv("bb-stg-2568.csv")
        cls.tx = read_csv("bb-transaction-type-2568.csv")
        cls.summary = json.loads((RESULTS / "budget-summary.json").read_text(encoding="utf-8"))
        cls.lean = (ROOT / "ThaiLaw" / "BudgetData.lean").read_text(encoding="utf-8")

    def test_source_hashes(self):
        for name, expected in EXPECTED_HASHES.items():
            actual = hashlib.sha256((SOURCES / name).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, name)

    def test_raw_tables_and_identities(self):
        self.assertEqual(len(self.groups), 8)
        self.assertEqual(len(self.strategy), 3334)
        self.assertEqual(len(self.tx), 2963)
        group_total = sum(exact_units(r["งบประมาณ (ล้านบาท)"]) for r in self.groups)
        stg_total = sum(exact_units(r["วงเงินงบประมาณ (ล้านบาท)"]) for r in self.strategy)
        tx_recurrent = tx_capital = tx_total = 0
        for r in self.tx:
            rec = exact_units(r["งบประมาณรายจ่ายประจำ (ล้านบาท)"])
            cap = exact_units(r["งบประมาณรายจ่ายลงทุน (ล้านบาท)"])
            tot = exact_units(r["วงเงินงบประมาณรวม (ล้านบาท)"])
            self.assertEqual(rec + cap, tot, "transaction row must balance")
            tx_recurrent += rec
            tx_capital += cap
            tx_total += tot
        self.assertEqual(group_total, 37_527_000_000)
        self.assertEqual(stg_total, group_total)
        self.assertEqual((tx_recurrent, tx_capital, tx_total), (26_668_130_754, 9_629_995_710, 36_298_126_464))
        self.assertEqual(group_total - tx_total, 1_228_873_536)

    def test_department_reconciliation(self):
        stg, tx = defaultdict(int), defaultdict(int)
        names, ministries = {}, {}
        for r in self.strategy:
            code = r["รหัสหน่วยงานระดับกรม"].strip()
            stg[code] += exact_units(r["วงเงินงบประมาณ (ล้านบาท)"])
            names[code] = r["ชื่อหน่วยงานระดับกรม"].strip()
            ministries[code] = r["ชื่อหน่วยงานระดับกระทรวง"].strip()
            self.assertEqual(r["ปีงบประมาณ"].strip(), "2568")
        for r in self.tx:
            self.assertEqual(r["ปีงบประมาณ"].strip(), "2568")
            tx[r["รหัสหน่วยงานระดับกรม"].strip()] += exact_units(r["วงเงินงบประมาณรวม (ล้านบาท)"])
        self.assertEqual(len(stg), 2985)
        self.assertEqual(len(tx), 2963)
        self.assertEqual(set(tx) - set(stg), set())
        shared = set(stg) & set(tx)
        self.assertEqual(len(shared), 2963)
        for code in shared:
            self.assertEqual(stg[code], tx[code], code)
        missing = sorted(set(stg) - set(tx), key=lambda c: (-stg[c], c))
        self.assertEqual(len(missing), 22)
        self.assertEqual(sum(stg[c] for c in missing), 1_228_873_536)
        self.assertEqual(missing[0], "17006")
        self.assertEqual(names["17006"], "สำนักงานประกันสังคม")
        self.assertEqual(stg["17006"], 623_147_202)
        self.assertEqual(ministries["17006"], "กระทรวงแรงงาน")

    def test_summary_matches_independent_recomputation(self):
        summary = self.summary
        self.assertEqual(summary["fiscal_year_be"], 2568)
        self.assertEqual(summary["gap_million_baht"], "122887.3536")
        self.assertEqual(summary["sha256"], EXPECTED_HASHES)
        totals = summary["totals_units"]
        self.assertEqual(totals["group_total"], 37_527_000_000)
        self.assertEqual(totals["strategy_total"], 37_527_000_000)
        self.assertEqual(totals["tx_total"], 36_298_126_464)
        self.assertEqual(totals["gap"], 1_228_873_536)
        self.assertEqual(totals["missing_dept_total"], 1_228_873_536)
        self.assertEqual(totals["missing_list_total"], 1_228_873_536)
        self.assertEqual(summary["counts"], {
            "strategy_rows": 3334,
            "transaction_rows": 2963,
            "strategy_departments": 2985,
            "transaction_departments": 2963,
            "missing_departments": 22,
        })
        self.assertEqual(len(summary["missing_departments"]), 22)
        self.assertEqual(sum(r["amount_units"] for r in summary["missing_departments"]), 1_228_873_536)
        self.assertEqual(summary["missing_departments"][0]["department"], "สำนักงานประกันสังคม")

    def test_missing_departments_csv(self):
        with (RESULTS / "budget-missing-departments.csv").open(encoding="utf-8", newline="") as fh:
            rows = list(csv.DictReader(fh))
        self.assertEqual(len(rows), 22)
        self.assertEqual(sum(int(r["amount_units_100_baht"]) for r in rows), 1_228_873_536)
        self.assertEqual([r["department_code"] for r in rows], [r["code"] for r in self.summary["missing_departments"]])
        self.assertEqual(rows[0]["department"], "สำนักงานประกันสังคม")
        self.assertEqual(rows[0]["amount_million_baht"], "62314.7202")

    def test_generated_lean_shape(self):
        self.assertIn("namespace ThaiLaw.Budget.Data", self.lean)
        self.assertIn("end ThaiLaw.Budget.Data", self.lean)
        self.assertEqual(self.lean.count("\ntheorem "), 20)
        self.assertEqual(self.lean.count("by decide +kernel"), 20)
        self.assertIn("theorem dept_shared_totals_agree : deptRowsConsistent = true", self.lean)
        self.assertIn("theorem missing_department_count : missingDepartments.length = 22", self.lean)
        for forbidden in ("sorry", "admit", "axiom", "native_decide"):
            self.assertNotIn(forbidden, self.lean)


if __name__ == "__main__":
    unittest.main(verbosity=2)
