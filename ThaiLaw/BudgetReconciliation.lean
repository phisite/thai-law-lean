import ThaiLaw.BudgetData

/-!
# FY2568 budget reconciliation: kernel-checked headline results

All amounts below are in units of 100 baht (see `ThaiLaw.Budget.Data`).
One million baht is 10,000 units, so the numbers can be read as million baht
with four decimal places.  The proofs depend only on the generated tables,
which contain every row of the three Bureau of the Budget CSVs.

Interpretation is deliberately narrower than the arithmetic: what is proved
is that the downloaded strategy table exceeds the downloaded transaction-type
table by exactly the sum of the 22 departments that occur in the former and
not the latter.  The published transaction rows themselves all add up and all
shared departments agree.  This is a coverage gap between two open-data
tables, not proof of an arithmetic error in the published rows or of unlawful
spending.  See `sources/BUDGET.md` for the source dossier and non-claims.
-/

namespace ThaiLaw.Budget

open ThaiLaw.Budget.Data

/-- One Lean unit represents 100 baht. -/
def bahtPerUnit : Nat := 100

/-- Difference between the strategy table and the transaction-type table,
in units of 100 baht. -/
def gapUnits : Nat := strategyTotal - transactionTotal

theorem gap_units_eq : gapUnits = 1228873536 := by decide +kernel

/-- The group table sums to the enacted FY2568 total of 3,752,700 million baht. -/
theorem group_total_baht_eq_enacted :
    groupTotal * bahtPerUnit = 3752700000000 := by decide +kernel

/-- The strategy table independently sums to the same total. -/
theorem group_equals_strategy_total : groupTotal = strategyTotal := by decide +kernel

/-- The transaction-type table totals 3,629,812.6464 million baht. -/
theorem transaction_total_baht :
    transactionTotal * bahtPerUnit = 3629812646400 := by decide +kernel

/-- The reconciliation gap is 122,887.3536 million baht (122,887,353,600 baht). -/
theorem gap_baht : gapUnits * bahtPerUnit = 122887353600 := by decide +kernel

/-- The gap closes the two tables exactly. -/
theorem transaction_plus_gap_eq_strategy :
    transactionTotal + gapUnits = strategyTotal := by decide +kernel

/-- The gap equals the sum of strategy-table departments absent from the
transaction-type table (grouped from the raw strategy rows). -/
theorem gap_is_missing_departments : gapUnits = missingDeptTotal := by decide +kernel

/-- The same gap is obtained by summing the named list of 22 missing departments. -/
theorem gap_is_named_missing_departments :
    gapUnits = missingDepartmentTotal := by decide +kernel

/-- Every shared department agrees and all transaction rows balance. -/
theorem tables_internally_consistent :
    txRowsBalanced = true ∧ deptRowsConsistent = true := by
  exact ⟨tx_every_row_balances, dept_shared_totals_agree⟩

/-- Packaged FY2568 reconciliation facts for citation in the report. -/
theorem fy2568_reconciliation :
    groupTotal = 37527000000 ∧
    strategyTotal = 37527000000 ∧
    transactionTotal = 36298126464 ∧
    gapUnits = 1228873536 ∧
    transactionTotal + gapUnits = strategyTotal ∧
    gapUnits = missingDepartmentTotal ∧
    missingDepartments.length = 22 ∧
    txRows.length = 2963 ∧
    strategyAmounts.length = 3334 ∧
    deptRows.length = 2985 := by
  decide +kernel

end ThaiLaw.Budget
