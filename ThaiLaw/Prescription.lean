import ThaiLaw.Basic
import ThaiLaw.Fault
import ThaiLaw.CorpusIds
import ThaiLaw.CccBook1Data
import ThaiLaw.Rules

/-!
# ThaiLaw.Prescription — Phase 2: CCC prescription (อายุความ) core, §§193/9–193/35

Computable core over the v2 corpus (`Book1Data.exp_193_N`):

* Computation: period end per §193/5 para. 2 (day before the corresponding
  anniversary date; last day of month when no corresponding day exists),
  with §193/8 holiday rollover as an input predicate.
* Periods by kind: §193/30 default and §193/32 judgment claims 10 years;
  §193/33 five years; §193/34 two years. Claim-kind classification is an
  input fact (which list a claim falls under is a reading).
* Interruption (§193/14–15): acknowledgment (§193/14(1)) before the deadline
  restarts the full period; grounds (2)–(5) restart from their end date.
  Elapsed time before interruption is not counted (§193/15).
* §193/11: a party-agreed period is legally irrelevant (a theorem here:
    `deadline` ignores `agreedPeriodYears`).
* §193/29: the court may not apply prescription unless pleaded
  (`courtMayDismiss` requires `pleaded = true`).

Documented exclusions (future work, not silent gaps):
§193/13 accrual variants (accrual date is an input), §193/17 retroactive
nullification of filing interruption, §193/19–23 suspension windows
(force majeure, minority, spouses, death), §193/35 post-completion
acknowledgment period, §193/6 month/part periods, §193/7 extension start.
-/

set_option maxRecDepth 16384

namespace Prescription

/-- Leap year (proleptic Gregorian, matching the calendar computation). -/
def isLeap (y : Nat) : Bool :=
  decide ((y % 4 = 0 ∧ ¬ y % 100 = 0) ∨ y % 400 = 0)

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Next calendar day (valid for month ≤ 12 inputs). -/
def nextDay (t : Date) : Date :=
  if t.d < daysInMonth t.y t.m then
    ⟨t.y, t.m, t.d + 1⟩
  else if t.m < 12 then
    ⟨t.y, t.m + 1, 1⟩
  else
    ⟨t.y + 1, 1, 1⟩

/-- Previous calendar day (valid for month ≤ 12 inputs). -/
def prevDay (t : Date) : Date :=
  if 1 < t.d then
    ⟨t.y, t.m, t.d - 1⟩
  else if 1 < t.m then
    ⟨t.y, t.m - 1, daysInMonth t.y (t.m - 1)⟩
  else
    ⟨t.y - 1, 12, 31⟩

/-- Corresponding date `years` later, clamped to the month's last day. -/
def corresponding (t : Date) (years : Nat) : Date :=
  ⟨t.y + years, t.m, min t.d (daysInMonth (t.y + years) t.m)⟩

/-- Period end (§193/5 para. 2): day before the corresponding anniversary,
or the month's last day when the corresponding day does not exist. -/
def periodEnd (t : Date) (years : Nat) : Date :=
  if t.d > daysInMonth (t.y + years) t.m then
    corresponding t years
  else
    prevDay (corresponding t years)

theorem periodEnd_ten_years : periodEnd ⟨2000, 1, 1⟩ 10 = ⟨2009, 12, 31⟩ := by decide
theorem periodEnd_midyear : periodEnd ⟨2000, 6, 15⟩ 1 = ⟨2001, 6, 14⟩ := by decide
theorem periodEnd_feb29_clamp : periodEnd ⟨2000, 2, 29⟩ 1 = ⟨2001, 2, 28⟩ := by decide
theorem periodEnd_two_years : periodEnd ⟨2020, 3, 1⟩ 2 = ⟨2022, 2, 28⟩ := by decide

/-- Roll a deadline forward past holidays (§193/8), fuel-bounded. -/
def adjustFuel : Nat -> (Date -> Bool) -> Date -> Date
  | 0, _, d => d
  | fuel + 1, h, d => if h d then adjustFuel fuel h (nextDay d) else d

def adjustHoliday (h : Date -> Bool) (d : Date) : Date :=
  adjustFuel 400 h d

theorem adjustHoliday_identity {h : Date -> Bool} {d : Date} (hd : h d = false) :
    adjustHoliday h d = d := by
  simp [adjustHoliday, adjustFuel, hd]

theorem adjustHoliday_example :
    adjustHoliday (fun d => decide (d = ⟨2009, 12, 31⟩)) ⟨2009, 12, 31⟩ = ⟨2010, 1, 1⟩ := by
  decide

/-- Claim-kind classes with statutory periods (§§193/30, 193/32–193/34). -/
inductive ClaimKind where
  | general
  | judgment
  | fiveYear
  | twoYear
deriving DecidableEq, Repr

def periodYears : ClaimKind -> Nat
  | ClaimKind.general => 10
  | ClaimKind.judgment => 10
  | ClaimKind.fiveYear => 5
  | ClaimKind.twoYear => 2

theorem general_period : periodYears ClaimKind.general = 10 := by decide
theorem judgment_period : periodYears ClaimKind.judgment = 10 := by decide
theorem five_period : periodYears ClaimKind.fiveYear = 5 := by decide
theorem two_period : periodYears ClaimKind.twoYear = 2 := by decide

/-- Input facts about one claim. `agreedPeriodYears` is §193/11-irrelevant. -/
structure ClaimFacts where
  accrual : Date
  kind : ClaimKind
  ackDate : Option Date
  interruptEnd : Option Date
  agreedPeriodYears : Option Nat
deriving DecidableEq, Repr

/-- Deadline from accrual alone (no interruption). -/
def baseDeadline (f : ClaimFacts) : Date :=
  periodEnd f.accrual (periodYears f.kind)

/-- Restart date after interruption (§193/15: prior elapsed time not counted).
Filing-type grounds (2)–(5) take precedence via `interruptEnd`; an
acknowledgment restart applies only if made before the base deadline. -/
def effectiveStart (f : ClaimFacts) : Date :=
  match f.interruptEnd with
  | some r => r
  | none =>
    match f.ackDate with
    | some a => if decide (a.key ≤ (baseDeadline f).key) then a else f.accrual
    | none => f.accrual

def deadlineOf (f : ClaimFacts) : Date :=
  periodEnd (effectiveStart f) (periodYears f.kind)

/-- Full deadline with §193/8 holiday rollover. -/
def deadline (f : ClaimFacts) (h : Date -> Bool) : Date :=
  adjustHoliday h (deadlineOf f)

/-- §193/11: the agreed period does not enter the computation. -/
theorem deadline_ignores_agreed {a b : ClaimFacts} {h : Date -> Bool}
    (h1 : a.accrual = b.accrual) (h2 : a.kind = b.kind)
    (h3 : a.ackDate = b.ackDate) (h4 : a.interruptEnd = b.interruptEnd) :
    deadline a h = deadline b h := by
  unfold deadline deadlineOf effectiveStart baseDeadline
  rw [h1, h2, h3, h4]

/-- Time-barred on a date: strictly after the (adjusted) deadline. -/
def timeBarred (f : ClaimFacts) (h : Date -> Bool) (on : Date) : Bool :=
  decide ((deadline f h).key < on.key)

/-- §193/29: court may dismiss on prescription only if pleaded. -/
def courtMayDismiss (f : ClaimFacts) (h : Date -> Bool) (on : Date) (pleaded : Bool) : Bool :=
  pleaded && timeBarred f h on

theorem court_no_raise_ex_officio (f : ClaimFacts) (h : Date -> Bool) (on : Date) :
    courtMayDismiss f h on false = false := by
  simp [courtMayDismiss]

theorem dismiss_requires_barred (f : ClaimFacts) (h : Date -> Bool) (on : Date) (p : Bool)
    (hd : courtMayDismiss f h on p = true) : timeBarred f h on = true := by
  simp [courtMayDismiss] at hd
  exact hd.2

def noHoliday : Date -> Bool := fun _ => false

theorem barred_after_ten_years :
    timeBarred ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none⟩ noHoliday ⟨2010, 1, 1⟩ = true := by
  decide
theorem not_barred_on_deadline :
    timeBarred ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none⟩ noHoliday ⟨2009, 12, 31⟩ = false := by
  decide
theorem ack_restarts_period :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, some ⟨2005, 1, 1⟩, none, none⟩ = ⟨2014, 12, 31⟩ := by
  decide
theorem interrupt_restarts_period :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, some ⟨2012, 6, 1⟩, none⟩ = ⟨2022, 5, 31⟩ := by
  decide
theorem late_ack_no_restart :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, some ⟨2015, 1, 1⟩, none, none⟩ = ⟨2009, 12, 31⟩ := by
  decide

/-- Text of paragraph `i` (0-based) of a corpus section, or empty. -/
def paraTextAt (s : Section) (i : Nat) : Text :=
  (Rules.nthOr ⟨0, []⟩ s.paras i).text

def prescriptionRules : List Rules.Rule := [
  ⟨th!"s193_5", Loc.sec ⟨193, 5⟩, th!"ระยะเวลาย่อมสิ้นสุดลงในวันก่อนหน้าจะถึงวันแห่งสัปดาห์ เดือนหรือปีสุดท้ายอันเป็นวันตรงกับวันเริ่มระยะเวลานั้น"⟩,
  ⟨th!"s193_8", Loc.sec ⟨193, 8⟩, th!"ถ้าวันสุดท้ายของระยะเวลาเป็นวันหยุดทำการตามประกาศเป็นทางการ หรือตามประเพณี ให้นับวันที่เริ่มทำการใหม่ต่อจากวันที่หยุดทำการนั้นเป็นวันสุดท้ายของระยะเวลา"⟩,
  ⟨th!"s193_9", Loc.sec ⟨193, 9⟩, th!"สิทธิเรียกร้องใด ๆ ถ้ามิได้ใช้บังคับภายในระยะเวลาที่กฎหมายกำหนด สิทธิเรียกร้องนั้นเป็นอันขาดอายุความ"⟩,
  ⟨th!"s193_11", Loc.sec ⟨193, 11⟩, th!"อายุความที่กฎหมายกำหนดไว้นั้น คู่กรณีจะตกลงกันให้งดใช้หรือขยายออกหรือย่นเข้าไม่ได้"⟩,
  ⟨th!"s193_12", Loc.sec ⟨193, 12⟩, th!"อายุความให้เริ่มนับแต่ขณะที่อาจบังคับสิทธิเรียกร้องได้เป็นต้นไป"⟩,
  ⟨th!"s193_14", Loc.sec ⟨193, 14⟩, th!"อายุความย่อมสะดุดหยุดลงในกรณีดังต่อไปนี้"⟩,
  ⟨th!"s193_15", Loc.sec ⟨193, 15⟩, th!"เมื่ออายุความสะดุดหยุดลงแล้ว ระยะเวลาที่ล่วงไปก่อนนั้นไม่นับเข้าในอายุความ"⟩,
  ⟨th!"s193_29", Loc.sec ⟨193, 29⟩, th!"เมื่อไม่ได้ยกอายุความขึ้นเป็นข้อต่อสู้ ศาลจะอ้างเอาอายุความมาเป็นเหตุยกฟ้องไม่ได้"⟩,
  ⟨th!"s193_30", Loc.sec ⟨193, 30⟩, th!"อายุความนั้น ถ้าประมวลกฎหมายนี้หรือกฎหมายอื่นมิได้บัญญัติไว้โดยเฉพาะให้มีกำหนดสิบปี"⟩,
]

theorem prescription_loc_in_ccc :
    prescriptionRules.all (fun r => Fault.memId r.loc.sectionId cccIds) = true := by
  decide

theorem quote_s193_5 :
    Rules.containsText (paraTextAt Book1Data.exp_193_5 1) (Rules.nthOr Rules.dummyRule prescriptionRules 0).quote = true := by
  decide
theorem quote_s193_8 :
    Rules.containsText (paraTextAt Book1Data.exp_193_8 0) (Rules.nthOr Rules.dummyRule prescriptionRules 1).quote = true := by
  decide
theorem quote_s193_9 :
    Rules.containsText (paraTextAt Book1Data.exp_193_9 0) (Rules.nthOr Rules.dummyRule prescriptionRules 2).quote = true := by
  decide
theorem quote_s193_11 :
    Rules.containsText (paraTextAt Book1Data.exp_193_11 0) (Rules.nthOr Rules.dummyRule prescriptionRules 3).quote = true := by
  decide
theorem quote_s193_12 :
    Rules.containsText (paraTextAt Book1Data.exp_193_12 0) (Rules.nthOr Rules.dummyRule prescriptionRules 4).quote = true := by
  decide
theorem quote_s193_14 :
    Rules.containsText (paraTextAt Book1Data.exp_193_14 0) (Rules.nthOr Rules.dummyRule prescriptionRules 5).quote = true := by
  decide
theorem quote_s193_15 :
    Rules.containsText (paraTextAt Book1Data.exp_193_15 0) (Rules.nthOr Rules.dummyRule prescriptionRules 6).quote = true := by
  decide
theorem quote_s193_29 :
    Rules.containsText (paraTextAt Book1Data.exp_193_29 0) (Rules.nthOr Rules.dummyRule prescriptionRules 7).quote = true := by
  decide
theorem quote_s193_30 :
    Rules.containsText (paraTextAt Book1Data.exp_193_30 0) (Rules.nthOr Rules.dummyRule prescriptionRules 8).quote = true := by
  decide

end Prescription