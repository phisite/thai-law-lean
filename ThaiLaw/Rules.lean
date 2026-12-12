import ThaiLaw.Basic
import ThaiLaw.Parse
import ThaiLaw.Fault
import ThaiLaw.CorpusIds
import ThaiLaw.CccBook1Data

/-!
# ThaiLaw.Rules — Phase 2 pilot: CCC Book I semantic rules

Hand-written rules for a first slice of CCC Book I, following lexifina's
`Norm` pattern in miniature: every rule carries its `Loc` and the exact
quoted words it rests on, and a kernel theorem checks the quote really
occurs in the corresponding corpus section (`Book1Data.exp_N`).

Coverage of this slice:
* Persons/capacity: §15 (personality), §19 (majority on completed 20 years),
  §20 (majority by valid marriage), §21 (minor's act without consent → voidable).
* Juristic acts: §149 (definition), §150 (void: expressly prohibited /
  impossible / contrary to public order or good morals), §151 (non-compliance
  with a law not relating to public order does not void).

Deliberate modeling choices (documented limits):
* `contraryPublicOrder` (§150) is an **input fact**, not a decidable predicate:
  public order/good morals is open-textured and court-shaped. The same stance
  applies to validity-of-marriage (`marriedValidEver`, §20 + §1448): an input.
* `personalityAt` is post-birth only. §15 para. 2 (unborn child capable of
  rights if later born alive) is conditional/future-looking and not modeled.
* Dates are day-granular; on the death date itself `personalityAt` still holds
  (death time-of-day is not modeled).
* Paragraph granularity: corpus v2 (`Book1Data` from `ccc-book1-frozen-v2.txt`)
  has real วรรค breaks; the rules in this file cite section-level `Loc.sec`.
-/

set_option maxRecDepth 16384

namespace Rules

/-- Naive substring test on code-point text (structural, kernel-decidable). -/
def containsText : Text -> Text -> Bool
  | [], needle => needle == []
  | x :: xs, needle => Parse.startsWith needle (x :: xs) || containsText xs needle

/-- Full text of the first paragraph of a corpus section (our sections have one). -/
def firstParaText (s : Section) : Text :=
  match s.paras with
  | p :: _ => p.text
  | [] => []

/-- Index accessor with default (own recursion). -/
def nthOr {α : Type} (dflt : α) : List α -> Nat -> α
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthOr dflt xs n

/-- A rule record: name, statutory location, exact quoted words. -/
structure Rule where
  name : Text
  loc : Loc
  quote : Text
deriving Repr

def dummyRule : Rule := ⟨[], Loc.sec ⟨0, 0⟩, []⟩

/-- The rules of this pilot slice, each anchored to its section's words. -/
def pilotRules : List Rule := [
  ⟨th!"s15", Loc.sec ⟨15, 0⟩, th!"สภาพบุคคลย่อมเริ่มแต่เมื่อคลอดแล้วอยู่รอดเป็นทารกและสิ้นสุดลงเมื่อตาย"⟩,
  ⟨th!"s19", Loc.sec ⟨19, 0⟩, th!"บุคคลย่อมพ้นจากภาวะผู้เยาว์และบรรลุนิติภาวะเมื่อมีอายุยี่สิบปีบริบูรณ์"⟩,
  ⟨th!"s20", Loc.sec ⟨20, 0⟩, th!"ผู้เยาว์ย่อมบรรลุนิติภาวะเมื่อทำการสมรส"⟩,
  ⟨th!"s21", Loc.sec ⟨21, 0⟩, th!"ผู้เยาว์จะทำนิติกรรมใด ๆ ต้องได้รับความยินยอมของผู้แทนโดยชอบธรรมก่อน"⟩,
  ⟨th!"s149", Loc.sec ⟨149, 0⟩, th!"นิติกรรม หมายความว่า การใด ๆ อันทำลงโดยชอบด้วยกฎหมายและด้วยใจสมัคร"⟩,
  ⟨th!"s150", Loc.sec ⟨150, 0⟩, th!"การใดมีวัตถุประสงค์เป็นการต้องห้ามชัดแจ้งโดยกฎหมายเป็นการพ้นวิสัยหรือเป็นการขัดต่อความสงบเรียบร้อยหรือศีลธรรมอันดีของประชาชน การนั้นเป็นโมฆะ"⟩,
  ⟨th!"s151", Loc.sec ⟨151, 0⟩, th!"การใดเป็นการแตกต่างกับบทบัญญัติของกฎหมาย ถ้ามิใช่กฎหมายอันเกี่ยวกับความสงบเรียบร้อยหรือศีลธรรมอันดีของประชาชน การนั้นไม่เป็นโมฆะ"⟩,
]

theorem rules_loc_in_ccc :
    pilotRules.all (fun r => Fault.memId r.loc.sectionId cccIds) = true := by
  decide

theorem quote_s15 :
    containsText (firstParaText Book1Data.exp_15) (nthOr dummyRule pilotRules 0).quote = true := by
  decide
theorem quote_s19 :
    containsText (firstParaText Book1Data.exp_19) (nthOr dummyRule pilotRules 1).quote = true := by
  decide
theorem quote_s20 :
    containsText (firstParaText Book1Data.exp_20) (nthOr dummyRule pilotRules 2).quote = true := by
  decide
theorem quote_s21 :
    containsText (firstParaText Book1Data.exp_21) (nthOr dummyRule pilotRules 3).quote = true := by
  decide
theorem quote_s149 :
    containsText (firstParaText Book1Data.exp_149) (nthOr dummyRule pilotRules 4).quote = true := by
  decide
theorem quote_s150 :
    containsText (firstParaText Book1Data.exp_150) (nthOr dummyRule pilotRules 5).quote = true := by
  decide
theorem quote_s151 :
    containsText (firstParaText Book1Data.exp_151) (nthOr dummyRule pilotRules 6).quote = true := by
  decide

/-- Facts about a natural person relevant to §§15/19/20. -/
structure Person where
  born : Date
  bornAlive : Bool
  died : Option Date
  marriedValidEver : Bool
deriving DecidableEq, Repr

/-- Has this year's birthday occurred on/before `on`? -/
def birthdayPassed (birth on : Date) : Bool :=
  decide (birth.m < on.m) || (decide (birth.m = on.m) && decide (birth.d ≤ on.d))

/-- Completed years of age on a date (legal age, §19 `อายุยี่สิบปีบริบูรณ์`). -/
def completedYears (birth on : Date) : Nat :=
  on.y - birth.y - cond (birthdayPassed birth on) 0 1

def ageAt (p : Person) (on : Date) : Nat := completedYears p.born on

def attainedMajority (p : Person) (on : Date) : Bool :=
  decide (20 ≤ ageAt p on)

/-- Capacity to act for oneself (§§19–20): of age, or validly married while minor. -/
def suiJuris (p : Person) (on : Date) : Bool :=
  attainedMajority p on || p.marriedValidEver

/-- Post-birth personality on a date (§15 para. 1 model; see module doc). -/
def personalityAt (p : Person) (on : Date) : Bool :=
  decide (p.born.key ≤ on.key) && p.bornAlive &&
    (match p.died with
     | none => true
     | some d => decide (on.key ≤ d.key))

theorem age_at_20th_birthday : completedYears ⟨2000, 1, 1⟩ ⟨2020, 1, 1⟩ = 20 := by decide
theorem age_day_before_20th : completedYears ⟨2000, 6, 15⟩ ⟨2020, 6, 14⟩ = 19 := by decide
theorem age_on_birthday : completedYears ⟨2000, 6, 15⟩ ⟨2020, 6, 15⟩ = 20 := by decide

theorem completedYears_20th (birth : Date) :
    completedYears birth ⟨birth.y + 20, birth.m, birth.d⟩ = 20 := by
  cases birth
  simp [completedYears, birthdayPassed]

theorem suiJuris_at_20 (p : Person) (on : Date) (h : 20 ≤ ageAt p on) :
    suiJuris p on = true := by
  simp [suiJuris, attainedMajority, h]

theorem minor_married_suiJuris (p : Person) (on : Date)
    (h : p.marriedValidEver = true) : suiJuris p on = true := by
  simp [suiJuris, h]

theorem minor_unmarried_not_suiJuris (p : Person) (on : Date)
    (hAge : ageAt p on < 20) (hMar : p.marriedValidEver = false) :
    suiJuris p on = false := by
  have h20 : ¬ (20 ≤ ageAt p on) := by omega
  simp [suiJuris, attainedMajority, h20, hMar]

theorem suiJuris_example_20 :
    suiJuris ⟨⟨2000, 1, 1⟩, true, none, false⟩ ⟨2020, 1, 1⟩ = true := by decide
theorem suiJuris_example_minor_married :
    suiJuris ⟨⟨2000, 1, 1⟩, true, none, true⟩ ⟨2017, 1, 1⟩ = true := by decide
theorem suiJuris_example_minor :
    suiJuris ⟨⟨2000, 1, 1⟩, true, none, false⟩ ⟨2017, 1, 1⟩ = false := by decide

theorem not_born_alive_no_personality (p : Person) (on : Date)
    (h : p.bornAlive = false) : personalityAt p on = false := by
  simp [personalityAt, h]

theorem personality_example :
    personalityAt ⟨⟨2000, 1, 1⟩, true, some ⟨2010, 5, 5⟩, false⟩ ⟨2005, 1, 1⟩ = true := by
  decide
theorem personality_after_death_example :
    personalityAt ⟨⟨2000, 1, 1⟩, true, some ⟨2010, 5, 5⟩, false⟩ ⟨2010, 5, 6⟩ = false := by
  decide

/-- Input facts about a juristic act for §§150/151/21 classification.
`contraryPublicOrder` and consent/marriage-validity style fields are inputs
sourced from facts/decisions, never decided by the text model. -/
structure ActFacts where
  expresslyProhibited : Bool
  impossible : Bool
  contraryPublicOrder : Bool
  consentDefect : Bool
  compliesOtherLaw : Bool
deriving DecidableEq, Repr

inductive Validity where
  | valid
  | void
  | voidable
deriving DecidableEq, Repr

/-- §150 grounds voidness; §21 consent defect makes a minor's act voidable;
§151: differing from a (non-public-order) law provision does not void —
`compliesOtherLaw` therefore does not affect the outcome. -/
def validity (f : ActFacts) : Validity :=
  if f.expresslyProhibited || f.impossible || f.contraryPublicOrder then
    Validity.void
  else if f.consentDefect then
    Validity.voidable
  else
    Validity.valid

theorem void_of_prohibited (f : ActFacts) (h : f.expresslyProhibited = true) :
    validity f = Validity.void := by
  simp [validity, h]

theorem void_of_impossible (f : ActFacts) (h : f.impossible = true) :
    validity f = Validity.void := by
  simp [validity, h]

theorem void_of_public_order (f : ActFacts) (h : f.contraryPublicOrder = true) :
    validity f = Validity.void := by
  simp [validity, h]

theorem voidable_of_consent_defect (f : ActFacts)
    (h1 : f.expresslyProhibited = false) (h2 : f.impossible = false)
    (h3 : f.contraryPublicOrder = false) (h4 : f.consentDefect = true) :
    validity f = Validity.voidable := by
  simp [validity, h1, h2, h3, h4]

theorem valid_when_clean (f : ActFacts)
    (h1 : f.expresslyProhibited = false) (h2 : f.impossible = false)
    (h3 : f.contraryPublicOrder = false) (h4 : f.consentDefect = false) :
    validity f = Validity.valid := by
  simp [validity, h1, h2, h3, h4]

/-- §151 as a theorem: validity does not depend on compliance with
non-public-order law (`compliesOtherLaw` is irrelevant by construction). -/
theorem validity_ignores_other_compliance {a b : ActFacts}
    (h1 : a.expresslyProhibited = b.expresslyProhibited)
    (h2 : a.impossible = b.impossible)
    (h3 : a.contraryPublicOrder = b.contraryPublicOrder)
    (h4 : a.consentDefect = b.consentDefect) :
    validity a = validity b := by
  simp [validity, h1, h2, h3, h4]

theorem validity_example_voidable :
    validity ⟨false, false, false, true, true⟩ = Validity.voidable := by decide
theorem validity_example_void_public_order :
    validity ⟨false, false, true, false, true⟩ = Validity.void := by decide

end Rules