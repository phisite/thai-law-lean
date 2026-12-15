# FY2568 budget reconciliation and Budgetary Procedures Act slice

This note documents the budget contribution: a deterministic, kernel-checked
reconciliation of three Bureau of the Budget FY2568 open-data tables, plus a
small interpretive finite-state model of selected Budgetary Procedures Act
B.E. 2561 provisions. It is **not legal, accounting, or audit advice**.

## 1. Sources and hashes

The three CSVs are frozen in `sources/` and were fetched from the Bureau of the
Budget open-data portal on 2026-12-15. A live re-fetch that day matched all
three SHA-256 digests; `scripts/reconcile_budget.py` re-checks them before it
writes any artifact.

| Local file | Portal dataset / CSV | Data rows × columns (header excluded) | SHA-256 |
|---|---|---:|---|
| `bb-group-byaspect-2568.csv` | [bb-group-byaspect-2568](https://data.bb.go.th/dataset/bb-group-byaspect-2568) · [CSV](https://data.bb.go.th/dataset/bb-group-byaspect-2568/data.csv) | 8 × 5 | `9a44584b67c38a7cf4a36282f4e58ba319ad40868de746c6b6ce37bfe6e5bf90` |
| `bb-stg-2568.csv` | [bb-stg-2568](https://data.bb.go.th/dataset/bb-stg-2568) · [CSV](https://data.bb.go.th/dataset/bb-stg-2568/data.csv) | 3,334 × 9 | `74c51cda09e375bb3c3b3db805caf9e6d5658a97f7c5b3a95f93d87525fa1814` |
| `bb-transaction-type-2568.csv` | [bb-transaction-type-2568](https://data.bb.go.th/dataset/bb-transaction-type-2568) · [CSV](https://data.bb.go.th/dataset/bb-transaction-type-2568/data.csv) | 2,963 × 9 | `fd22eb333762abadf0164d15833f95ca557a05544dfd7878c3f3e739befbe73f` |

The portal metadata identifies the publisher as สำนักงบประมาณ (Bureau of the
Budget), source system “New e-Budgeting”, frequency annual, licence **Open Data
Common**, last updated 24 April 2025. The saved portal HTML pages were
Cloudflare challenge pages rather than usable metadata snapshots; the CSV
downloads themselves returned the files whose hashes are above.

Raw amounts are in **million baht**. The pipeline converts them with
`decimal.Decimal` to integer **units of 100 baht** (1 million baht = 10,000
units). The published values have at most four decimal places in millions, so
no rounding is needed.

## 2. What the three tables show

These are different classifications of the same budget, not three independent
amounts to add.

| View | FY2568 total (million baht) | Units of 100 baht |
|---|---:|---:|
| Group by aspect | 3,752,700.0000 | 37,527,000,000 |
| Strategy / agency | 3,752,700.0000 | 37,527,000,000 |
| Transaction type | 3,629,812.6464 | 36,298,126,464 |
| Difference | 122,887.3536 | 1,228,873,536 |

Transaction-type total = recurrent 2,666,813.0754 M + capital 962,999.5710 M.
The group table's eight rows sum to the enacted-total figure; the FY2568 draft
budget PDF (memorandum p. 2 and total on p. 7) and an indexed official summary
corroborate the 3,752,700,000,000 baht ceiling. The peer prototype also
checked the official Gazette PDF's metadata/hash, but its embedded Thai text
and local OCR were not clean enough for an independent textual read of that
total; authoritative legal use should rely on the original Gazette/OCS text.

### The gap

- All **2,963** transaction rows satisfy total = recurrent + capital.
- The strategy table covers **2,985** distinct departments; the transaction
  table covers **2,963**. All shared departments have identical totals.
- **22 departments** occur in the strategy table but have no transaction-table
  department row. Their strategy amounts sum to **1,228,873,536 units =
  122,887.3536 M baht**, exactly the aggregate gap.
- Largest absent entries (as named in the source): Social Security Office
  (62,314.7202 M); Bank for Agriculture and Agricultural Cooperatives
  (28,476.1895 M); Royal Household agency (8,475.0000 M); Small Industry Credit
  Guarantee Corporation (8,275.6866 M); Student Loan Fund (4,572.9829 M).
- The full sorted list is in `results/budget-missing-departments.csv` and
  `results/budget-summary.json`.

**Interpretation limit.** This is an open-data coverage/classification gap
between two published views. It is not proof that money is missing, that
spending was unlawful, or that a published row has an arithmetic error. The
pattern (many state enterprises and revolving funds, but also other entities)
suggests a scope/classification difference, but the files checked do not
establish why those 22 departments are absent from the transaction view.

## 3. What is machine-checked

`ThaiLaw/BudgetData.lean` is generated from all rows of the three CSVs and
contains 20 theorems, all closed by `decide +kernel`: group/strategy/transaction
counts and totals; every transaction row's internal identity; department
totals; shared-department agreement; the 22 missing departments and their sum.

`ThaiLaw/BudgetReconciliation.lean` (10 theorems) packages the headline
equalities in baht and units, the gap identity, and the internal-consistency
result. The kernel proves properties of the encoded tables, not the
completeness or official authority of the downloaded files.

`ThaiLaw/BudgetProcedure.lean` (28 theorems) is a separate **interpretive**
finite-state model of selected Budgetary Procedures Act B.E. 2561 provisions:
ss. 4, 39 (ceiling: payments + commitments, plus purpose/period/provenance/
plan/item/head-control conditions), s. 14 (eight-item menu and Director
determination), ss. 35–36 (transfer/reallocation restrictions, central-budget
actions), and s. 43 (12/18/24-month withdrawal maxima and their conditions).
Facts such as `necessary`, `headControlsSpending`, or `directorApproved` are
conclusory Boolean inputs; the theorems are conditional on them. This module
is not yet quote-anchored to the upstream official DOM captures and should be
read as a pilot model, not a statement of current law. Later Budgetary
Procedures Act amendments were not assessed.

## 4. Inputs, outputs, and limits

- Inputs: three `sources/bb-*.csv` files (hash-checked).
- Generator: `scripts/reconcile_budget.py`.
- Outputs: `ThaiLaw/BudgetData.lean`, `results/budget-summary.json`,
  `results/budget-missing-departments.csv` (all deterministic).
- Verification: `scripts/test_budget.py` independently recomputes the source
  totals, row identities, shared-department agreement, and missing-department
  sum from the CSVs; `scripts/check_determinism.py` confirms regeneration is
  byte-identical; `lake build` kernel-checks the Lean theorems.
- Non-claims: no causal claim about the 22 absent departments; no finding of
  illegality or misstatement; no legal/tax advice.
