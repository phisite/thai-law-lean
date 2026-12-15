#!/usr/bin/env python3
"""Reconcile the FY2568 (B.E.) Budget Bureau open-data tables and emit Lean.

Inputs are the three frozen Bureau of the Budget CSVs in `sources/`.  Their
SHA-256 digests are checked before any output is written.  All amounts are
converted exactly to integer units of 100 baht (1 million baht = 10,000 units),
so a value with up to four decimal places in millions becomes an integer with
no floating-point arithmetic or rounding.

Outputs (deterministic):
  results/budget-summary.json
  results/budget-missing-departments.csv
  ThaiLaw/BudgetData.lean

The Lean file contains every row of the three CSVs and a theorem per aggregate,
row identity, or reconciliation step, all closed by kernel reduction.
"""
from __future__ import annotations

import csv
import hashlib
import json
from collections import defaultdict
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCES = ROOT / "sources"
RESULTS = ROOT / "results"
LEAN = ROOT / "ThaiLaw"
SCALE = 10_000  # units of 100 baht per million baht

SOURCE_SHA256 = {
    "bb-group-byaspect-2568.csv": "9a44584b67c38a7cf4a36282f4e58ba319ad40868de746c6b6ce37bfe6e5bf90",
    "bb-stg-2568.csv": "74c51cda09e375bb3c3b3db805caf9e6d5658a97f7c5b3a95f93d87525fa1814",
    "bb-transaction-type-2568.csv": "fd22eb333762abadf0164d15833f95ca557a05544dfd7878c3f3e739befbe73f",
}


def verified_source(name: str) -> Path:
    path = SOURCES / name
    expected = SOURCE_SHA256[name]
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise ValueError(f"SHA-256 mismatch for {name}: expected {expected}, got {actual}")
    return path


def load(name: str) -> list[dict[str, str]]:
    with verified_source(name + ".csv").open(encoding="utf-8-sig", newline="") as fh:
        return list(csv.DictReader(fh))


def units(text: str | None) -> int:
    text = (text or "").strip()
    if not text:
        return 0
    scaled = Decimal(text) * SCALE
    if scaled != scaled.to_integral_value():
        raise ValueError(f"amount {text!r} is not an exact multiple of 100 baht")
    return int(scaled)


def lean_str(s: str) -> str:
    # JSON string escaping is valid Lean string escaping for quotes and
    # backslashes; ensure_ascii=False keeps Thai department names readable.
    return json.dumps(s, ensure_ascii=False)


def emit_chunks(
    out: list[str],
    elements: list[str],
    name: str,
    elem_type: str = "Nat",
    chunk_size: int = 100,
) -> None:
    parts = []
    for i in range(0, len(elements), chunk_size):
        part = f"{name}Part{i // chunk_size}"
        parts.append(part)
        out.append(f"def {part} : List {elem_type} := [")
        out.extend(elements[i:i + chunk_size])
        out.append("]")
        out.append("")
    if not parts:
        raise ValueError(f"cannot emit empty list {name}")
    out.append(f"def {name} : List {elem_type} := " + " ++ ".join(parts))
    out.append("")


def build() -> dict:
    RESULTS.mkdir(parents=True, exist_ok=True)
    LEAN.mkdir(parents=True, exist_ok=True)

    group_rows = load("bb-group-byaspect-2568")
    stg_rows = load("bb-stg-2568")
    tx_rows = load("bb-transaction-type-2568")

    # --- group-by-aspect table -------------------------------------------------
    groups = []
    for r in group_rows:
        groups.append((r["ชื่อกลุ่มงบประมาณ"].strip(), units(r["งบประมาณ (ล้านบาท)"])))
    group_total = sum(a for _, a in groups)

    # --- strategy table, raw rows and department aggregates ---------------------
    stg_amounts = [units(r["วงเงินงบประมาณ (ล้านบาท)"]) for r in stg_rows]
    stg_total = sum(stg_amounts)
    stg_by_dept: dict[str, int] = defaultdict(int)
    dept_meta: dict[str, tuple[str, str, str]] = {}
    for r in stg_rows:
        code = r["รหัสหน่วยงานระดับกรม"].strip()
        stg_by_dept[code] += units(r["วงเงินงบประมาณ (ล้านบาท)"])
        meta = (
            r["รหัสหน่วยงานระดับกระทรวง"].strip(),
            r["ชื่อหน่วยงานระดับกระทรวง"].strip(),
            r["ชื่อหน่วยงานระดับกรม"].strip(),
        )
        if code in dept_meta and dept_meta[code] != meta:
            raise ValueError(
                f"inconsistent ministry/name for department {code}: {dept_meta[code]} vs {meta}"
            )
        dept_meta[code] = meta

    # --- transaction-type table, raw rows and department aggregates -------------
    tx = []
    for r in tx_rows:
        recurrent = units(r["งบประมาณรายจ่ายประจำ (ล้านบาท)"])
        capital = units(r["งบประมาณรายจ่ายลงทุน (ล้านบาท)"])
        total = units(r["วงเงินงบประมาณรวม (ล้านบาท)"])
        tx.append((r["รหัสหน่วยงานระดับกรม"].strip(), recurrent, capital, total))

    tx_by_dept: dict[str, int] = defaultdict(int)
    for code, recurrent, capital, total in tx:
        if recurrent + capital != total:
            raise ValueError(f"transaction row for {code} does not add up")
        tx_by_dept[code] += total

    extra_depts = sorted(set(tx_by_dept) - set(stg_by_dept))
    missing_codes = sorted(set(stg_by_dept) - set(tx_by_dept), key=lambda c: -stg_by_dept[c])
    if extra_depts:
        raise ValueError(
            f"transaction table has departments absent from strategy table: {extra_depts}"
        )
    mismatched = {
        c: (stg_by_dept[c], tx_by_dept[c])
        for c in stg_by_dept
        if c in tx_by_dept and stg_by_dept[c] != tx_by_dept[c]
    }
    if mismatched:
        raise ValueError(f"shared-department totals differ: {mismatched}")

    dept_rows = []
    for code, meta in dept_meta.items():
        dept_rows.append((code, *meta, stg_by_dept[code], tx_by_dept.get(code)))
    # Deterministic order: ministry code, then department code.
    dept_rows.sort(key=lambda t: (t[1], t[0]))

    missing = []
    for code in missing_codes:
        mcode, mname, dname = dept_meta[code]
        missing.append((code, mcode, mname, dname, stg_by_dept[code]))

    # --- totals and invariants --------------------------------------------------
    tx_recurrent = sum(r for _, r, _, _ in tx)
    tx_capital = sum(c for _, _, c, _ in tx)
    tx_total = sum(t for _, _, _, t in tx)
    dept_strat_total = sum(r[4] for r in dept_rows)
    dept_tx_total = sum(r[5] or 0 for r in dept_rows)
    missing_dept_total = sum(stg_by_dept[c] for c in missing_codes)
    missing_list_total = sum(r[4] for r in missing)
    gap = stg_total - tx_total

    checks = {
        "group_total": group_total,
        "strategy_total": stg_total,
        "tx_total": tx_total,
        "gap": gap,
        "tx_recurrent": tx_recurrent,
        "tx_capital": tx_capital,
        "dept_rows": len(dept_rows),
        "tx_depts": len(tx_by_dept),
        "missing_depts": len(missing_codes),
        "missing_dept_total": missing_dept_total,
        "missing_list_total": missing_list_total,
        "stg_raw_rows": len(stg_amounts),
        "tx_raw_rows": len(tx),
        "dept_strat_total": dept_strat_total,
        "dept_tx_total": dept_tx_total,
    }
    assert group_total == stg_total == dept_strat_total == 37_527_000_000, checks
    assert tx_total == dept_tx_total == 36_298_126_464, checks
    assert tx_recurrent == 26_668_130_754 and tx_capital == 9_629_995_710, checks
    assert len(tx) == 2963 and len(stg_amounts) == 3334 and len(dept_rows) == 2985, checks
    assert len(missing_codes) == 22, checks
    assert missing_dept_total == missing_list_total == gap == 1_228_873_536, checks
    assert tx_total + gap == stg_total, checks

    summary = {
        "units": "100 baht; 1 million baht = 10,000 units",
        "fiscal_year_be": 2568,
        "totals_units": {
            k: v
            for k, v in checks.items()
            if isinstance(v, int)
            and k not in ("dept_rows", "tx_depts", "missing_depts", "stg_raw_rows", "tx_raw_rows")
        },
        "counts": {
            "strategy_rows": len(stg_rows),
            "transaction_rows": len(tx_rows),
            "strategy_departments": len(dept_rows),
            "transaction_departments": len(tx_by_dept),
            "missing_departments": len(missing_codes),
        },
        "gap_million_baht": str(Decimal(gap) / SCALE),
        "missing_departments": [
            {
                "code": c,
                "ministry_code": mc,
                "ministry": mn,
                "department": dn,
                "amount_million_baht": str(Decimal(a) / SCALE),
                "amount_units": a,
            }
            for c, mc, mn, dn, a in missing
        ],
        "sha256": {name: SOURCE_SHA256[name] for name in SOURCE_SHA256},
    }
    with (RESULTS / "budget-summary.json").open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(summary, fh, ensure_ascii=False, indent=2)
        fh.write("\n")
    with (RESULTS / "budget-missing-departments.csv").open(
        "w", newline="", encoding="utf-8"
    ) as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(
            [
                "department_code",
                "ministry_code",
                "ministry",
                "department",
                "amount_million_baht",
                "amount_units_100_baht",
            ]
        )
        for c, mc, mn, dn, a in missing:
            w.writerow([c, mc, mn, dn, str(Decimal(a) / SCALE), a])

    # --- Lean generation --------------------------------------------------------
    out: list[str] = [
        "import ThaiLaw.Basic",
        "",
        "/-!",
        "# FY2568 budget open-data tables (generated; do not edit by hand)",
        "",
        "Generated by `scripts/reconcile_budget.py` from the frozen Bureau of the",
        "Budget open-data CSVs in `sources/` (SHA-256 checked before generation).",
        "Every amount is an integer number of 100-baht units (1 unit = 100 baht;",
        "1 million baht = 10,000 units).  The CSV amounts have at most four decimal",
        "places in millions, so conversion by 10,000 is exact.",
        "",
        "The tables contain *all* rows of the three downloaded CSVs.  Proofs below",
        "recompute row counts, sums, per-row transaction identities and the",
        "per-department reconciliation by kernel reduction (`decide +kernel`).",
        "See `sources/BUDGET.md` for provenance, interpretation, and non-claims.",
        "-/",
        "",
        "namespace ThaiLaw.Budget.Data",
        "",
        "structure GroupRow where",
        "  name : String",
        "  amount : Nat",
        "  deriving DecidableEq",
        "",
        "structure TxRow where",
        "  recurrent : Nat",
        "  capital : Nat",
        "  total : Nat",
        "  deriving DecidableEq",
        "",
        "structure DeptRow where",
        "  code : String",
        "  ministryCode : String",
        "  ministry : String",
        "  department : String",
        "  strategy : Nat",
        "  tx : Option Nat",
        "  deriving DecidableEq",
        "",
        "structure MissingDept where",
        "  code : String",
        "  ministryCode : String",
        "  ministry : String",
        "  department : String",
        "  amount : Nat",
        "  deriving DecidableEq",
        "",
        "def sumNats (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + x) 0",
        "",
    ]

    # Group rows
    out.append("def groupRows : List GroupRow := [")
    for name, amount in groups:
        out.append(f"  {{ name := {lean_str(name)}, amount := {amount} }},")
    out += [
        "]",
        "",
        "def groupTotal : Nat := groupRows.foldl (fun acc r => acc + r.amount) 0",
        "theorem group_row_count : groupRows.length = 8 := by decide +kernel",
        "theorem group_total_eq_enacted : groupTotal = 37527000000 := by decide +kernel",
        "",
    ]

    # Strategy raw amounts
    emit_chunks(out, [f"  {a}," for a in stg_amounts], "strategyAmounts", chunk_size=120)
    out += [
        "def strategyTotal : Nat := sumNats strategyAmounts",
        "theorem strategy_row_count : strategyAmounts.length = 3334 := by decide +kernel",
        "theorem strategy_total_eq_group_total : strategyTotal = 37527000000 := by decide +kernel",
        "",
    ]

    # Transaction raw rows
    emit_chunks(
        out,
        [
            f"  {{ recurrent := {r}, capital := {c}, total := {t} }},"
            for _, r, c, t in tx
        ],
        "txRows",
        "TxRow",
        chunk_size=80,
    )
    out += [
        "def txRecurrentTotal : Nat := txRows.foldl (fun acc r => acc + r.recurrent) 0",
        "def txCapitalTotal : Nat := txRows.foldl (fun acc r => acc + r.capital) 0",
        "def transactionTotal : Nat := txRows.foldl (fun acc r => acc + r.total) 0",
        "def txRowsBalanced : Bool := txRows.all (fun r => r.total == r.recurrent + r.capital)",
        "",
        "theorem tx_row_count : txRows.length = 2963 := by decide +kernel",
        "/-- Every one of the 2,963 published transaction rows adds up internally. -/",
        "theorem tx_every_row_balances : txRowsBalanced = true := by decide +kernel",
        "theorem tx_recurrent_total_eq : txRecurrentTotal = 26668130754 := by decide +kernel",
        "theorem tx_capital_total_eq : txCapitalTotal = 9629995710 := by decide +kernel",
        "theorem tx_total_eq : transactionTotal = 36298126464 := by decide +kernel",
        "theorem tx_total_is_recurrent_plus_capital : txRecurrentTotal + txCapitalTotal = transactionTotal := by decide +kernel",
        "",
    ]

    # Department rows
    dept_elements = []
    for code, mcode, mname, dname, strat, txv in dept_rows:
        txfield = "none" if txv is None else f"some {txv}"
        dept_elements.append(
            f"  {{ code := {lean_str(code)}, ministryCode := {lean_str(mcode)}, ministry := {lean_str(mname)}, department := {lean_str(dname)}, strategy := {strat}, tx := {txfield} }},"
        )
    emit_chunks(out, dept_elements, "deptRows", "DeptRow", chunk_size=60)
    out += [
        "def deptStrategyTotal : Nat := deptRows.foldl (fun acc r => acc + r.strategy) 0",
        "def deptTxTotal : Nat := deptRows.foldl (fun acc r => acc + r.tx.getD 0) 0",
        "def deptRowsConsistent : Bool :=",
        "  deptRows.all (fun r => match r.tx with | none => true | some t => t == r.strategy)",
        "def missingDeptTotal : Nat :=",
        "  deptRows.foldl (fun acc r => match r.tx with | none => acc + r.strategy | some _ => acc) 0",
        "def missingDeptCount : Nat :=",
        "  deptRows.foldl (fun acc r => match r.tx with | none => acc + 1 | some _ => acc) 0",
        "def presentTxDeptCount : Nat :=",
        "  deptRows.foldl (fun acc r => match r.tx with | some _ => acc + 1 | none => acc) 0",
        "",
        "theorem dept_row_count : deptRows.length = 2985 := by decide +kernel",
        "/-- All 2,963 departments present in both tables have identical totals. -/",
        "theorem dept_shared_totals_agree : deptRowsConsistent = true := by decide +kernel",
        "theorem dept_strategy_total_eq : deptStrategyTotal = 37527000000 := by decide +kernel",
        "theorem dept_tx_total_eq : deptTxTotal = 36298126464 := by decide +kernel",
        "theorem dept_missing_count_eq : missingDeptCount = 22 := by decide +kernel",
        "theorem dept_present_count_eq : presentTxDeptCount = 2963 := by decide +kernel",
        "theorem dept_missing_total_eq_gap : missingDeptTotal = 1228873536 := by decide +kernel",
        "",
    ]

    # Missing department list with names
    out.append("def missingDepartments : List MissingDept := [")
    for code, mcode, mname, dname, amount in missing:
        out.append(
            f"  {{ code := {lean_str(code)}, ministryCode := {lean_str(mcode)}, ministry := {lean_str(mname)}, department := {lean_str(dname)}, amount := {amount} }},"
        )
    out += [
        "]",
        "",
        "def missingDepartmentTotal : Nat := missingDepartments.foldl (fun acc r => acc + r.amount) 0",
        "theorem missing_department_count : missingDepartments.length = 22 := by decide +kernel",
        "theorem missing_department_sum : missingDepartmentTotal = 1228873536 := by decide +kernel",
        "theorem missing_department_sum_matches_missing_rows : missingDepartmentTotal = missingDeptTotal := by decide +kernel",
        "",
        "end ThaiLaw.Budget.Data",
    ]
    with (LEAN / "BudgetData.lean").open("w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(out) + "\n")

    return checks


def main() -> int:
    checks = build()
    gap = Decimal(checks["gap"]) / SCALE
    print(json.dumps({"checks": checks, "gap_million_baht": str(gap)}, indent=2))
    print("wrote results/budget-summary.json")
    print("wrote results/budget-missing-departments.csv")
    print("wrote ThaiLaw/BudgetData.lean")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
