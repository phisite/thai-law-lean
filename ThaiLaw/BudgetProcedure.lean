import ThaiLaw.Basic

/-!
# Budgetary Procedures Act B.E. 2561 (2018): selected rules

A finite-state, *interpretive* encoding of selected provisions of the
Budgetary Procedures Act B.E. 2561 (พระราชบัญญัติวิธีการงบประมาณ พ.ศ. ๒๕๖๑):
the expenditure definition and ceiling check (ss.4, 39), the statutory menu of
expenditure classifications (s.14), transfer and reallocation restrictions
(ss.35–36), and treasury-withdrawal deadlines (s.43).

The model is deliberately partial and interpretive: it records selected
statutory conditions; it is not a court opinion or official legal
interpretation.  Boolean legal conclusions (for example
`headControlsSpending`, `purposeAuthorised`, or `necessary`) are treated as
established facts; the project does not prove that they hold in any real
agency.  See `sources/BUDGET.md` for scope, provenance, and caveats.
-/

namespace ThaiLaw.Budget

/-- Facts about one expenditure line.

The fields mirror the definition in s.4 and the control duty in s.39:
`authorised` is the ceiling fixed by budget law or as adjusted by a transfer or
allocation under the Act; `spent` and `committed` are payments and obligations
incurred (`ก่อหนี้ผูกพัน`); `purposeAuthorised` records the required purpose;
`withinPeriod` the required period; `sourceBudgetLawOrAdjustment` that the
ceiling comes from the budget law or an adjustment under the Act;
`planItemConforms` that the head's spending follows the plan or item; and
`headControlsSpending` that the head of the budget-receiving agency performed
the s.39 control duty.  All amounts are natural numbers in a common unit.
-/
structure ExpenditureLine where
  authorised : Nat := 0
  spent : Nat := 0
  committed : Nat := 0
  purposeAuthorised : Bool := true
  withinPeriod : Bool := true
  sourceBudgetLawOrAdjustment : Bool := true
  planItemConforms : Bool := true
  headControlsSpending : Bool := true
  deriving DecidableEq, Repr

/-- Arithmetic amount check only: payments plus commitments do not exceed the
authorised amount.  This is *not* the whole of s.4 or s.39; use
`compliantWithModelledCeiling` for the qualified finite-state test. -/
def withinAmountCeilingOnly (e : ExpenditureLine) : Bool :=
  decide (e.spent + e.committed ≤ e.authorised)

/-- Whether the line satisfies every modelled condition from ss.4 and 39:
amount ceiling (payments plus commitments), authorised purpose, period,
budget-law/transfer provenance, plan/item conformity, and the head's control
duty.  This remains a computer-checkable abstraction, not a legal conclusion. -/
def compliantWithModelledCeiling (e : ExpenditureLine) : Bool :=
  withinAmountCeilingOnly e && e.purposeAuthorised && e.withinPeriod &&
    e.sourceBudgetLawOrAdjustment && e.planItemConforms &&
    e.headControlsSpending

/-- The amount-only test fails when payments alone exceed the authorised
amount.  This is arithmetic, not a finding of legal liability. -/
theorem spending_over_authorised_fails_amount_check (e : ExpenditureLine)
    (h : e.authorised < e.spent) : withinAmountCeilingOnly e = false := by
  unfold withinAmountCeilingOnly
  have h' : ¬ e.spent + e.committed ≤ e.authorised := by omega
  simp [h']

/-- A payment that fits inside the ceiling can still fail once commitments are
counted: spending 70 and committing 40 against a ceiling of 100 exceeds it. -/
theorem payment_and_commitment_together_can_exceed_ceiling :
    withinAmountCeilingOnly
      { authorised := 100, spent := 70, committed := 40 } = false := by
  decide

theorem spending_at_ceiling_within (a : Nat) :
    withinAmountCeilingOnly
      { authorised := a, spent := a, committed := 0 } = true := by
  simp [withinAmountCeilingOnly]

/-- A wrong purpose fails the full modelled test even if the amount is within
the ceiling. -/
theorem wrong_purpose_fails_modelled_ceiling :
    compliantWithModelledCeiling
      { authorised := 100, spent := 20, committed := 10,
        purposeAuthorised := false } = false := by
  decide

/-- Spending outside the period fails the full modelled test. -/
theorem outside_period_fails_modelled_ceiling :
    compliantWithModelledCeiling
      { authorised := 100, spent := 20, committed := 10,
        withinPeriod := false } = false := by
  decide

/-- A line outside the s.39 plan or item fails the full modelled test. -/
theorem plan_item_nonconformity_fails_modelled_ceiling :
    compliantWithModelledCeiling
      { authorised := 100, spent := 20, committed := 10,
        planItemConforms := false } = false := by
  decide

/-- A clean line passes the modelled test. -/
theorem clean_line_passes_modelled_ceiling :
    compliantWithModelledCeiling
      { authorised := 100, spent := 70, committed := 30 } = true := by
  decide

/-- s.14: the eight expenditure classifications listed in the Act.  The Thai
text says expenditure "may be classified" (`อาจจำแนกได้`) into these classes,
and the Director determines classification of any expenditure.  This inductive
type is therefore a statutory *menu* for the model, not a proof that every
expenditure falls exclusively into exactly one class, and `allCategories` does
not itself encode the Director's determination. -/
inductive ExpenditureCategory where
  /-- (๑) งบประมาณรายจ่ายงบกลาง — central budget. -/
  | central
  /-- (๒) งบประมาณรายจ่ายของหน่วยรับงบประมาณ — budget of a budget-receiving agency. -/
  | agency
  /-- (๓) งบประมาณรายจ่ายบูรณาการ — integrated budget. -/
  | integrated
  /-- (๔) งบประมาณรายจ่ายบุคลากร — personnel budget. -/
  | personnel
  /-- (๕) งบประมาณรายจ่ายสำหรับทุนหมุนเวียน — revolving-fund budget. -/
  | revolvingFunds
  /-- (๖) งบประมาณรายจ่ายเพื่อการชำระหนี้ภาครัฐ — public-debt service. -/
  | publicDebtService
  /-- (๗) งบประมาณรายจ่ายเพื่อชดใช้เงินคงคลัง — reimbursement of the treasury. -/
  | treasuryReimbursement
  /-- (๘) งบประมาณรายจ่ายเพื่อชดใช้เงินทุนสำรองจ่าย — reimbursement of the reserve fund. -/
  | reserveFundReimbursement
  deriving DecidableEq, Repr

/-- The eight listed categories, in statutory order. -/
def allCategories : List ExpenditureCategory :=
  [ .central, .agency, .integrated, .personnel, .revolvingFunds,
    .publicDebtService, .treasuryReimbursement, .reserveFundReimbursement ]

/-- The statutory menu in s.14 contains eight listed entries.  This is a list
length proof, not a claim that the list is an exhaustive legal taxonomy. -/
theorem statutory_menu_has_eight_entries : allCategories.length = 8 := by decide

/-- A Director's classification decision under s.14 paragraph 2, attached to a
listed category. -/
structure Classification where
  category : ExpenditureCategory
  directorDetermined : Bool := false
  deriving DecidableEq, Repr

/-- Whether the Director has made the s.14 classification determination. -/
def validClassification (c : Classification) : Bool := c.directorDetermined

theorem classification_needs_director_determination (c : Classification)
    (h : c.directorDetermined = false) : validClassification c = false := by
  simp [validClassification, h]

/-- s.35: an agency's budget fixed by budget law may not be transferred to
another budget-receiving agency except (1) by an Act, (2) by a royal decree
that merges or transfers government departments and governs the destination
(encoded as `qualifyingMergerDecree`), or (3)/(4) for integrated-plan or
government-personnel-plan transfers that are necessary, cause no harm to the
plan, and comply with regulations of the Director approved by the Cabinet.
The source-direction/other-agency facts are treated as established by the
scope of a `Transfer` record; paragraph 1's general prohibition is represented
by the default-all-false case. -/
structure Transfer where
  byAct : Bool := false
  qualifyingMergerDecree : Bool := false
  sameIntegratedPlan : Bool := false
  underPersonnelPlan : Bool := false
  necessary : Bool := false
  noHarmToPlan : Bool := false
  directorRegulationsCabinetApproved : Bool := false
  deriving DecidableEq, Repr

/-- Permission under the modelled s.35 exceptions. -/
def transferAllowed35 (t : Transfer) : Bool :=
  t.byAct || t.qualifyingMergerDecree ||
    ((t.sameIntegratedPlan || t.underPersonnelPlan) && t.necessary &&
      t.noHarmToPlan && t.directorRegulationsCabinetApproved)

theorem transfer_without_exception_forbidden :
    transferAllowed35 {} = false := by decide

theorem act_or_decree_authorises_transfer (t : Transfer)
    (h : t.byAct = true ∨ t.qualifyingMergerDecree = true) :
    transferAllowed35 t = true := by
  rcases h with h | h <;> simp [transferAllowed35, h]

/-- A plan-based transfer under s.35(3)/(4) requires both plans of necessity
and no harm and the Director's Cabinet-approved regulations. -/
theorem plan_transfer_requires_necessity_no_harm_and_regulations (t : Transfer)
    (h : transferAllowed35 t = true) (ha : t.byAct = false)
    (hd : t.qualifyingMergerDecree = false) :
    t.necessary = true ∧ t.noHarmToPlan = true ∧
      t.directorRegulationsCabinetApproved = true ∧
      (t.sameIntegratedPlan = true ∨ t.underPersonnelPlan = true) := by
  cases hs : t.sameIntegratedPlan <;> cases hu : t.underPersonnelPlan <;>
    cases hn : t.necessary <;> cases hh : t.noHarmToPlan <;>
    cases hr : t.directorRegulationsCabinetApproved <;>
    simp_all [transferAllowed35]

/-- Plan transfer without the Director/Cabinet regulations fails even when
necessity and no-harm are present. -/
theorem plan_transfer_without_regulations_forbidden :
    transferAllowed35
      { sameIntegratedPlan := true, necessary := true,
        noHarmToPlan := true,
        directorRegulationsCabinetApproved := false } = false := by
  decide

/-- s.36 paragraph 1: moving an appropriation to a different plan or item
within the statutory budget-plan/item source requires the Director's approval;
the Director may not approve an increase in secret expenditure or a new plan
or project without Cabinet approval.  The Act/Cabinet approvals are modelled as
cumulative where the text requires Cabinet approval for the Director to act. -/
structure Reallocation where
  changesPlanOrItem : Bool := false
  sourceIsStatutoryPlanOrItem : Bool := true
  directorApproved : Bool := false
  increasesSecret : Bool := false
  newPlanOrProject : Bool := false
  cabinetApproved : Bool := false
  deriving DecidableEq, Repr

/-- Permission under s.36 paragraph 1 only. -/
def reallocationAllowed36Para1 (r : Reallocation) : Bool :=
  !r.changesPlanOrItem ||
    (r.sourceIsStatutoryPlanOrItem && r.directorApproved &&
      (!(r.increasesSecret || r.newPlanOrProject) || r.cabinetApproved))

theorem same_plan_item_needs_no_approval (r : Reallocation)
    (h : r.changesPlanOrItem = false) :
    reallocationAllowed36Para1 r = true := by
  simp [reallocationAllowed36Para1, h]

theorem cross_item_transfer_needs_director (r : Reallocation)
    (hc : r.changesPlanOrItem = true) (hd : r.directorApproved = false) :
    reallocationAllowed36Para1 r = false := by
  simp [reallocationAllowed36Para1, hc, hd]

theorem secret_increase_needs_cabinet (r : Reallocation)
    (hc : r.changesPlanOrItem = true) (hd : r.directorApproved = true)
    (hs : r.increasesSecret = true) (hcb : r.cabinetApproved = false) :
    reallocationAllowed36Para1 r = false := by
  simp [reallocationAllowed36Para1, hc, hd, hs, hcb]

theorem new_project_needs_cabinet (r : Reallocation)
    (hc : r.changesPlanOrItem = true) (hd : r.directorApproved = true)
    (hn : r.newPlanOrProject = true) (hcb : r.cabinetApproved = false) :
    reallocationAllowed36Para1 r = false := by
  simp [reallocationAllowed36Para1, hc, hd, hn, hcb]

theorem transfer_outside_statutory_plan_item_forbidden (r : Reallocation)
    (hc : r.changesPlanOrItem = true)
    (hs : r.sourceIsStatutoryPlanOrItem = false) :
    reallocationAllowed36Para1 r = false := by
  simp [reallocationAllowed36Para1, hc, hs]

/-- s.36 paragraphs 2–3: the Director may allocate central-budget items to
agencies for direct withdrawal or use in their own items as necessary; and,
where necessary, the Director with the Prime Minister's approval may transfer
one central-budget item to increase another central-budget item. -/
structure CentralBudgetAction where
  byDirector : Bool := false
  necessary : Bool := false
  betweenCentralItems : Bool := false
  primeMinisterApproved : Bool := false
  deriving DecidableEq, Repr

/-- Permission under s.36 paragraphs 2–3. -/
def centralBudgetActionAllowed36 (c : CentralBudgetAction) : Bool :=
  c.byDirector && c.necessary &&
    (!c.betweenCentralItems || c.primeMinisterApproved)

theorem central_budget_action_needs_director_and_necessity
    (c : CentralBudgetAction) (h : c.byDirector = false ∨ c.necessary = false) :
    centralBudgetActionAllowed36 c = false := by
  rcases h with h | h <;> simp [centralBudgetActionAllowed36, h]

theorem central_budget_transfer_between_items_needs_prime_minister
    (c : CentralBudgetAction) (hc : c.betweenCentralItems = true)
    (hp : c.primeMinisterApproved = false) :
    centralBudgetActionAllowed36 c = false := by
  simp [centralBudgetActionAllowed36, hc, hp]

theorem central_budget_allocation_to_agency_allowed :
    centralBudgetActionAllowed36
      { byDirector := true, necessary := true, betweenCentralItems := false } = true := by
  decide

/-- s.43: facts about a request to withdraw money from the treasury.

`reservedPerTreasuryRules` is the fact that money was reserved in accordance
with treasury withdrawal regulations; `unableToWithdrawInYear` is the
statutory opening condition for any extension; `furtherExtensionNecessary`
is the special necessity for the further extension with Ministry agreement. -/
structure WithdrawalTiming where
  obligationBeforeYearEnd : Bool := false
  reservedPerTreasuryRules : Bool := false
  unableToWithdrawInYear : Bool := false
  furtherExtensionNecessary : Bool := false
  mofAgreement : Bool := false
  deriving DecidableEq, Repr

/-- Maximum number of months from the start of the fiscal year allowed under
the modelled s.43 conditions: 12 normally; up to 18 (max six months into the
next fiscal year) where withdrawal within the year was impossible and the
obligation was incurred before year end and validly reserved; up to 24 where
the further extension is also necessary and agreed with the Ministry of
Finance.  These are maxima, not automatic entitlements to the full period. -/
def withdrawalDeadlineMonths (w : WithdrawalTiming) : Nat :=
  if w.unableToWithdrawInYear && w.obligationBeforeYearEnd &&
      w.reservedPerTreasuryRules then
    if w.furtherExtensionNecessary && w.mofAgreement then 24 else 18
  else 12

theorem withdrawal_within_fiscal_year :
    withdrawalDeadlineMonths {} = 12 := by decide

theorem extension_requires_inability_obligation_and_reservation :
    withdrawalDeadlineMonths
      { obligationBeforeYearEnd := true, reservedPerTreasuryRules := true,
        unableToWithdrawInYear := false, furtherExtensionNecessary := true,
        mofAgreement := true } = 12 := by decide

theorem extension_without_valid_reservation_limited_to_year :
    withdrawalDeadlineMonths
      { obligationBeforeYearEnd := true, reservedPerTreasuryRules := false,
        unableToWithdrawInYear := true, furtherExtensionNecessary := true,
        mofAgreement := true } = 12 := by decide

theorem basic_extension_is_at_most_six_months :
    withdrawalDeadlineMonths
      { obligationBeforeYearEnd := true, reservedPerTreasuryRules := true,
        unableToWithdrawInYear := true, furtherExtensionNecessary := false,
        mofAgreement := false } = 18 := by decide

theorem further_extension_requires_necessity_and_mof_agreement :
    withdrawalDeadlineMonths
      { obligationBeforeYearEnd := true, reservedPerTreasuryRules := true,
        unableToWithdrawInYear := true, furtherExtensionNecessary := true,
        mofAgreement := false } = 18 ∧
    withdrawalDeadlineMonths
      { obligationBeforeYearEnd := true, reservedPerTreasuryRules := true,
        unableToWithdrawInYear := true, furtherExtensionNecessary := false,
        mofAgreement := true } = 18 := by decide

theorem further_extension_is_at_most_six_months :
    withdrawalDeadlineMonths
      { obligationBeforeYearEnd := true, reservedPerTreasuryRules := true,
        unableToWithdrawInYear := true, furtherExtensionNecessary := true,
        mofAgreement := true } = 24 := by decide

theorem deadline_never_exceeds_twenty_four_months (w : WithdrawalTiming) :
    withdrawalDeadlineMonths w ≤ 24 := by
  rcases w with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end ThaiLaw.Budget
