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

Suspensions/extensions modeled as input-triggered deadline extensions
(§193/17 retroactive nullification via `filingVoided`; §193/19 force
majeure +30d; §§193/20–21 capacity/guardian +1y; §193/22 marriage-end +1y;
§193/23 death +1y; §193/17 para. 2 sixty-day grace). §193/35 is a separate
acknowledgment-claim deadline (`ackClaimDeadline`), subject to §193/27.
Remaining exclusions: §193/13 accrual variants (accrual date is an input),
§193/16 installment-acknowledgment evidence right, §193/6 month/part periods.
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
  filingVoided : Bool
  forceMajeureEnd : Option Date
  capacityDate : Option Date
  marriageEndDate : Option Date
  deathDate : Option Date
  para2FinalDate : Option Date
deriving DecidableEq, Repr

/-- Deadline from accrual alone (no interruption). -/
def baseDeadline (f : ClaimFacts) : Date :=
  periodEnd f.accrual (periodYears f.kind)

/-- Restart date after interruption (§193/15: prior elapsed time not counted).
Filing-type grounds (2)–(5) take precedence via `interruptEnd`, unless the
filing interruption is retroactively nullified under §193/17 para. 1
(`filingVoided`), in which case it is treated as never having happened.
An acknowledgment restart applies only if made before the base deadline. -/
def effectiveStart (f : ClaimFacts) : Date :=
  let afterAck :=
    match f.ackDate with
    | some a => if decide (a.key ≤ (baseDeadline f).key) then a else f.accrual
    | none => f.accrual
  match f.interruptEnd with
  | some r => if f.filingVoided then afterAck else r
  | none => afterAck

/-- Add `n` days by repeated `nextDay` (fuel-bounded; used for 30/60-day rules). -/
def addDaysFuel : Nat -> Date -> Nat -> Date
  | _, d, 0 => d
  | 0, d, _ => d
  | fuel + 1, d, n + 1 => addDaysFuel fuel (nextDay d) n

def addDays (d : Date) (n : Nat) : Date :=
  addDaysFuel (n + 500) d n

/-- Extend a deadline to one calendar year after a trigger date (§§193/20–23),
but never shorten it. -/
def extendToYear (d : Date) : Option Date -> Date
  | none => d
  | some t =>
    let ext := periodEnd t 1
    if decide (d.key ≤ ext.key) then ext else d

/-- Extend a deadline to `n` days after a trigger date (§193/19: 30d;
§193/17 para. 2: 60d), but never shorten it. -/
def extendByDays (d : Date) (trigger : Option Date) (n : Nat) : Date :=
  match trigger with
  | none => d
  | some t =>
    let ext := addDays t n
    if decide (d.key ≤ ext.key) then ext else d

theorem extendToYear_ge (d : Date) (t : Option Date) :
    d.key ≤ (extendToYear d t).key := by
  cases t with
  | none => simp [extendToYear]
  | some t =>
    simp only [extendToYear]
    split
    · next h => exact of_decide_eq_true h
    · simp

theorem extendByDays_ge (d : Date) (t : Option Date) (n : Nat) :
    d.key ≤ (extendByDays d t n).key := by
  cases t with
  | none => simp [extendByDays]
  | some t =>
    simp only [extendByDays]
    split
    · next h => exact of_decide_eq_true h
    · simp

/-- Deadline after interruption restart and all suspension extensions.
Extensions only ever move the deadline later (each is a max), so their
composition order does not affect the result. -/
def deadlineOf (f : ClaimFacts) : Date :=
  let base := periodEnd (effectiveStart f) (periodYears f.kind)
  let d1 := extendByDays base f.forceMajeureEnd 30
  let d2 := extendToYear d1 f.capacityDate
  let d3 := extendToYear d2 f.marriageEndDate
  let d4 := extendToYear d3 f.deathDate
  extendByDays d4 f.para2FinalDate 60

theorem deadlineOf_ge_base (f : ClaimFacts) :
    (periodEnd (effectiveStart f) (periodYears f.kind)).key ≤ (deadlineOf f).key := by
  simp only [deadlineOf]
  have g1 := extendByDays_ge (periodEnd (effectiveStart f) (periodYears f.kind)) f.forceMajeureEnd 30
  have g2 := extendToYear_ge (extendByDays (periodEnd (effectiveStart f) (periodYears f.kind)) f.forceMajeureEnd 30) f.capacityDate
  have g3 := extendToYear_ge (extendToYear (extendByDays (periodEnd (effectiveStart f) (periodYears f.kind)) f.forceMajeureEnd 30) f.capacityDate) f.marriageEndDate
  have g4 := extendToYear_ge (extendToYear (extendToYear (extendByDays (periodEnd (effectiveStart f) (periodYears f.kind)) f.forceMajeureEnd 30) f.capacityDate) f.marriageEndDate) f.deathDate
  have g5 := extendByDays_ge (extendToYear (extendToYear (extendToYear (extendByDays (periodEnd (effectiveStart f) (periodYears f.kind)) f.forceMajeureEnd 30) f.capacityDate) f.marriageEndDate) f.deathDate) f.para2FinalDate 60
  omega

/-- §193/35 separate claim arising from a written/security acknowledgment
after completion (§193/28 para. 2): two years from the acknowledgment.
`ackDate` here must be such an acknowledgment (input discipline),
and the result remains subject to §193/27. -/
def ackClaimDeadline (f : ClaimFacts) : Option Date :=
  f.ackDate.map (fun a => periodEnd a 2)

/-- Full deadline with §193/8 holiday rollover. -/
def deadline (f : ClaimFacts) (h : Date -> Bool) : Date :=
  adjustHoliday h (deadlineOf f)

/-- §193/11: the agreed period does not enter the computation. -/
theorem deadline_ignores_agreed {a b : ClaimFacts} {h : Date -> Bool}
    (h1 : a.accrual = b.accrual) (h2 : a.kind = b.kind)
    (h3 : a.ackDate = b.ackDate) (h4 : a.interruptEnd = b.interruptEnd)
    (h5 : a.filingVoided = b.filingVoided) (h6 : a.forceMajeureEnd = b.forceMajeureEnd)
    (h7 : a.capacityDate = b.capacityDate) (h8 : a.marriageEndDate = b.marriageEndDate)
    (h9 : a.deathDate = b.deathDate) (h10 : a.para2FinalDate = b.para2FinalDate) :
    deadline a h = deadline b h := by
  unfold deadline deadlineOf effectiveStart baseDeadline extendToYear extendByDays
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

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
    timeBarred ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none, false, none, none, none, none, none⟩ noHoliday ⟨2010, 1, 1⟩ = true := by
  decide
theorem not_barred_on_deadline :
    timeBarred ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none, false, none, none, none, none, none⟩ noHoliday ⟨2009, 12, 31⟩ = false := by
  decide
theorem ack_restarts_period :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, some ⟨2005, 1, 1⟩, none, none, false, none, none, none, none, none⟩ = ⟨2014, 12, 31⟩ := by
  decide
theorem interrupt_restarts_period :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, some ⟨2012, 6, 1⟩, none, false, none, none, none, none, none⟩ = ⟨2022, 5, 31⟩ := by
  decide
theorem late_ack_no_restart :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, some ⟨2015, 1, 1⟩, none, none, false, none, none, none, none, none⟩ = ⟨2009, 12, 31⟩ := by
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
  ⟨th!"s193_17", Loc.sec ⟨193, 17⟩, th!"หากคดีนั้นได้มีคำพิพากษาถึงที่สุดให้ยกคำฟ้อง หรือคดีเสร็จไปโดยการจำหน่ายคดีเพราะเหตุถอนฟ้อง หรือทิ้งฟ้อง ให้ถือว่าอายุความไม่เคยสะดุดหยุดลง"⟩,
  ⟨th!"s193_17p2", Loc.sec ⟨193, 17⟩, th!"ให้เจ้าหนี้มีสิทธิฟ้องคดีเพื่อตั้งหลักฐานสิทธิเรียกร้องหรือเพื่อให้ชำระหนี้ภายในหกสิบวันนับแต่วันที่คำพิพากษาหรือคำสั่งนั้นถึงที่สุด"⟩,
  ⟨th!"s193_19", Loc.sec ⟨193, 19⟩, th!"ให้อายุความนั้นยังไม่ครบกำหนดจนกว่าจะพ้นสามสิบวันนับแต่วันที่เหตุสุดวิสัยนั้นได้สิ้นสุดลง"⟩,
  ⟨th!"s193_20", Loc.sec ⟨193, 20⟩, th!"อายุความนั้นยังไม่ครบกำหนดจนกว่าจะครบหนึ่งปีนับแต่วันที่บุคคลนั้นได้ลุถึงความสามารถเต็มภูมิหรือได้มีผู้แทนโดยชอบธรรมหรือผู้อนุบาล แล้วแต่กรณี"⟩,
  ⟨th!"s193_22", Loc.sec ⟨193, 22⟩, th!"อายุความสิทธิเรียกร้องระหว่างคู่สมรส ถ้าจะครบกำหนดก่อนหรือภายในหนึ่งปีนับแต่วันที่การสมรสสิ้นสุดลง อายุความนั้นยังไม่ครบกำหนดจนกว่าจะครบหนึ่งปีนับแต่วันที่การสมรสสิ้นสุดลง"⟩,
  ⟨th!"s193_23", Loc.sec ⟨193, 23⟩, th!"อายุความสิทธิเรียกร้องอันเป็นคุณหรือเป็นโทษแก่ผู้ตาย ถ้าจะครบกำหนดภายในหนึ่งปีนับแต่วันตาย อายุความนั้นยังไม่ครบกำหนดจนกว่าจะครบหนึ่งปีนับแต่วันตาย"⟩,
  ⟨th!"s193_35", Loc.sec ⟨193, 35⟩, th!"ให้มีกำหนดอายุความสองปีนับแต่วันที่ได้รับสภาพความรับผิดหรือให้ประกัน"⟩,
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

theorem filing_voided_restores_accrual :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, some ⟨2012, 6, 1⟩, none, true, none, none, none, none, none⟩ = ⟨2009, 12, 31⟩ := by
  decide
theorem filing_voided_ack_still_applies :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, some ⟨2005, 1, 1⟩, some ⟨2012, 6, 1⟩, none, true, none, none, none, none, none⟩ = ⟨2014, 12, 31⟩ := by
  decide
theorem capacity_extension_example :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none, false, none, some ⟨2009, 6, 1⟩, none, none, none⟩ = ⟨2010, 5, 31⟩ := by
  decide
theorem capacity_no_extension_when_early :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none, false, none, some ⟨2000, 1, 1⟩, none, none, none⟩ = ⟨2009, 12, 31⟩ := by
  decide
theorem marriage_extension_example :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none, false, none, none, some ⟨2009, 6, 15⟩, none, none⟩ = ⟨2010, 6, 14⟩ := by
  decide
theorem death_extension_example :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none, false, none, none, none, some ⟨2009, 9, 10⟩, none⟩ = ⟨2010, 9, 9⟩ := by
  decide
theorem force_majeure_extension_example :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none, false, some ⟨2009, 12, 15⟩, none, none, none, none⟩ = ⟨2010, 1, 14⟩ := by
  decide
theorem para2_grace_example :
    deadlineOf ⟨⟨2000, 1, 1⟩, ClaimKind.general, none, none, none, false, none, none, none, none, some ⟨2009, 12, 20⟩⟩ = ⟨2010, 2, 18⟩ := by
  decide
theorem ack_claim_deadline_example :
    ackClaimDeadline ⟨⟨2000, 1, 1⟩, ClaimKind.general, some ⟨2015, 1, 1⟩, none, none, false, none, none, none, none, none⟩ = some ⟨2016, 12, 31⟩ := by
  decide

theorem quote_s193_17 :
    Rules.containsText (paraTextAt Book1Data.exp_193_17 0) (Rules.nthOr Rules.dummyRule prescriptionRules 9).quote = true := by
  decide
theorem quote_s193_17p2 :
    Rules.containsText (paraTextAt Book1Data.exp_193_17 1) (Rules.nthOr Rules.dummyRule prescriptionRules 10).quote = true := by
  decide
theorem quote_s193_19 :
    Rules.containsText (paraTextAt Book1Data.exp_193_19 0) (Rules.nthOr Rules.dummyRule prescriptionRules 11).quote = true := by
  decide
theorem quote_s193_20 :
    Rules.containsText (paraTextAt Book1Data.exp_193_20 0) (Rules.nthOr Rules.dummyRule prescriptionRules 12).quote = true := by
  decide
theorem quote_s193_22 :
    Rules.containsText (paraTextAt Book1Data.exp_193_22 0) (Rules.nthOr Rules.dummyRule prescriptionRules 13).quote = true := by
  decide
theorem quote_s193_23 :
    Rules.containsText (paraTextAt Book1Data.exp_193_23 0) (Rules.nthOr Rules.dummyRule prescriptionRules 14).quote = true := by
  decide
theorem quote_s193_35 :
    Rules.containsText (paraTextAt Book1Data.exp_193_35 0) (Rules.nthOr Rules.dummyRule prescriptionRules 15).quote = true := by
  decide


end Prescription