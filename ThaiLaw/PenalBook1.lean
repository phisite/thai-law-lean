import ThaiLaw.Basic
import ThaiLaw.Rules
import ThaiLaw.Fault
import ThaiLaw.CorpusIds
import ThaiLaw.Penalties
import ThaiLaw.PenalBook1Data

/-!
# ThaiLaw.PenalBook1 — Phase 2: Penal Code Book I liability pilot (deterministic route)

Built only from the official v3 corpus structure: decidable functions over
typed input facts, with every element the text leaves open (what the accused
intended, whether a statute prescribes negligence liability, mistake of fact)
as an explicit input — never a reading decided by the model. No LLM-derived
classifications anywhere in this file's path: quotes are anchored to corpus
paragraphs (`PenalBook1Data.exp_N`) and checked by kernel `decide`.

Contents:
* Age bands (§§73–75): completed-years thresholds — ≤12 exempt (§73),
  13–15 measures only (§74), 16–17 discretionary with possible halving (§75),
  ≥18 adult. Boundary convention (completed years, the §19-style reading of
  ไม่เกิน/เกิน N ปี) is documented here, not hidden: exact-birthday edges
  follow the completed-years count, and §75's discretion is an outcome
  class, not a decision.
* Mens rea (§59): intent required unless the statute prescribes negligence
  liability or strict liability (both inputs); mistake of element fact
  negates intent (para. 3).
* Exemptions (§§65–67): mental disorder / intoxication-without-knowledge-or-
  forced (§§65–66, partial capability defeats exemption and only opens
  discretionary reduction), necessity (§67, proportionality input).
  `finallyPunishable` combines mens rea, exemptions and the age outcome;
  §59/§§65–67 court discretion (§66 tail, §75) stays an input flag.
* §75 halving: `scaleHalf` over penalty bounds (floor division).
* Attempt (§80): begun execution without completion/result; penalty scaled
  to two-thirds of the completed-offence bounds (numeric bounds only —
  life/death flags are carried unchanged, a documented pilot limit).

Deterministic pipeline: regenerating every artifact twice yields identical
bytes (`scripts/check_determinism.py`, run in the build).
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace PenalBook1

/-- Text of paragraph `i` (0-based) of a corpus section, or empty. -/
def paraTextAt (s : Section) (i : Nat) : Text :=
  (Rules.nthOr ⟨0, []⟩ s.paras i).text

def penalBook1Rules : List Rules.Rule := [
  ⟨th!"s59p1", Loc.sec ⟨59, 0⟩, th!"บุคคลจะต้องรับผิดในทางอาญาก็ต่อเมื่อได้กระทำโดยเจตนา เว้นแต่จะได้กระทำโดยประมาท"⟩,
  ⟨th!"s59p3", Loc.sec ⟨59, 0⟩, th!"ถ้าผู้กระทำมิได้รู้ข้อเท็จจริงอันเป็นองค์ประกอบของความผิด จะถือว่าผู้กระทำประสงค์ต่อผล หรือย่อมเล็งเห็นผลของการกระทำนั้นมิได้"⟩,
  ⟨th!"s73", Loc.sec ⟨73, 0⟩, th!"เด็กอายุยังไม่เกินสิบสองปี กระทำการอันกฎหมายบัญญัติเป็นความผิด เด็กนั้นไม่ต้องรับโทษ"⟩,
  ⟨th!"s74", Loc.sec ⟨74, 0⟩, th!"เด็กอายุกว่าสิบสองปีแต่ยังไม่เกินสิบห้าปี กระทำการอันกฎหมายบัญญัติเป็นความผิด เด็กนั้นไม่ต้องรับโทษ"⟩,
  ⟨th!"s75", Loc.sec ⟨75, 0⟩, th!"ผู้ใดอายุกว่าสิบห้าปีแต่ต่ำกว่าสิบแปดปี กระทำการอันกฎหมายบัญญัติเป็นความผิด ให้ศาลพิจารณาถึงความรู้ผิดชอบและสิ่งอื่นทั้งปวงเกี่ยวกับผู้นั้น"⟩,
  ⟨th!"s80p1", Loc.sec ⟨80, 0⟩, th!"ผู้ใดลงมือกระทำความผิดแต่กระทำไปไม่ตลอด หรือกระทำไปตลอดแล้วแต่การกระทำนั้นไม่บรรลุผลผู้นั้นพยายามกระทำความผิด"⟩,
  ⟨th!"s80p2", Loc.sec ⟨80, 0⟩, th!"ผู้ใดพยายามกระทำความผิด ผู้นั้นต้องระวางโทษสองในสามส่วนของโทษที่กฎหมายกำหนดไว้สำหรับความผิดนั้น"⟩,
  ⟨th!"s65", Loc.sec ⟨65, 0⟩, th!"ผู้ใดกระทำความผิดในขณะไม่สามารถรู้ผิดชอบหรือไม่สามารถบังคับตนเองได้เพราะมีจิตบกพร่อง โรคจิตหรือจิตฟั่นเฟือน ผู้นั้นไม่ต้องรับโทษสำหรับความผิดนั้น"⟩,
  ⟨th!"s66", Loc.sec ⟨66, 0⟩, th!"ความมึนเมาเพราะเสพสุราหรือสิ่งเมาอย่างอื่นจะยกขึ้นเป็นข้อแก้ตัวตามมาตรา ๖๕ ไม่ได้ เว้นแต่ความมึนเมานั้นจะได้เกิดโดยผู้เสพไม่รู้ว่าสิ่งนั้นจะทำให้มึนเมา หรือได้เสพโดยถูกขืนใจให้เสพ"⟩,
  ⟨th!"s67p3", Loc.sec ⟨67, 0⟩, th!"ถ้าการกระทำนั้นไม่เป็นการเกินสมควรแก่เหตุแล้ว ผู้นั้นไม่ต้องรับโทษ"⟩,
]

theorem penal_book1_loc_in_penal :
    penalBook1Rules.all (fun r => Fault.memId r.loc.sectionId penalIds) = true := by
  decide

theorem quote_s59p1 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_59 0) (Rules.nthOr Rules.dummyRule penalBook1Rules 0).quote = true := by
  decide
theorem quote_s59p3 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_59 2) (Rules.nthOr Rules.dummyRule penalBook1Rules 1).quote = true := by
  decide
theorem quote_s73 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_73 0) (Rules.nthOr Rules.dummyRule penalBook1Rules 2).quote = true := by
  decide
theorem quote_s74 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_74 0) (Rules.nthOr Rules.dummyRule penalBook1Rules 3).quote = true := by
  decide
theorem quote_s75 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_75 0) (Rules.nthOr Rules.dummyRule penalBook1Rules 4).quote = true := by
  decide
theorem quote_s80p1 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_80 0) (Rules.nthOr Rules.dummyRule penalBook1Rules 5).quote = true := by
  decide
theorem quote_s80p2 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_80 1) (Rules.nthOr Rules.dummyRule penalBook1Rules 6).quote = true := by
  decide

/-- Age-band outcome under §§73–75 (completed-years reading, see module doc). -/
inductive AgeOutcome where
  | exempt
  | measuresOnly
  | discretionary
  | adult
deriving DecidableEq, Repr

def ageOutcome (birth act : Date) : AgeOutcome :=
  let a := Rules.completedYears birth act
  if decide (a ≤ 12) then AgeOutcome.exempt
  else if decide (a ≤ 15) then AgeOutcome.measuresOnly
  else if decide (a < 18) then AgeOutcome.discretionary
  else AgeOutcome.adult

theorem age_exempt_general {birth act : Date} (h : Rules.completedYears birth act ≤ 12) :
    ageOutcome birth act = AgeOutcome.exempt := by
  simp [ageOutcome, h]

theorem age_adult_general {birth act : Date} (h : 18 ≤ Rules.completedYears birth act) :
    ageOutcome birth act = AgeOutcome.adult := by
  have h1 : ¬ Rules.completedYears birth act ≤ 12 := by omega
  have h2 : ¬ Rules.completedYears birth act ≤ 15 := by omega
  have h3 : ¬ Rules.completedYears birth act < 18 := by omega
  simp [ageOutcome, h1, h2, h3]

theorem age_at_12_exempt : ageOutcome ⟨2010, 3, 15⟩ ⟨2022, 3, 15⟩ = AgeOutcome.exempt := by decide
theorem age_at_13_measures : ageOutcome ⟨2010, 3, 15⟩ ⟨2023, 3, 15⟩ = AgeOutcome.measuresOnly := by decide
theorem age_at_15_measures : ageOutcome ⟨2010, 3, 15⟩ ⟨2025, 3, 15⟩ = AgeOutcome.measuresOnly := by decide
theorem age_at_16_discretionary : ageOutcome ⟨2010, 3, 15⟩ ⟨2026, 3, 15⟩ = AgeOutcome.discretionary := by decide
theorem age_at_17_discretionary : ageOutcome ⟨2010, 3, 15⟩ ⟨2027, 9, 1⟩ = AgeOutcome.discretionary := by decide
theorem age_at_18_adult : ageOutcome ⟨2010, 3, 15⟩ ⟨2028, 3, 15⟩ = AgeOutcome.adult := by decide
theorem age_day_before_18 : ageOutcome ⟨2010, 3, 15⟩ ⟨2028, 3, 14⟩ = AgeOutcome.discretionary := by decide

/-- Mens rea classification (§59) — an input fact, never text-decided. -/
inductive MensRea where
  | intent
  | negligence
  | none
deriving DecidableEq, Repr

/-- Input facts for §§59/80 liability. Statute-prescription flags and the
actor's mental state are inputs sourced from the case/reading, by design. -/
structure OffenceFacts where
  mensRea : MensRea
  mistakeOfElementFact : Bool
  negligencePrescribed : Bool
  strictPrescribed : Bool
  begunExecution : Bool
  completedAct : Bool
  achievedResult : Bool
  intoxicated : Bool
  intoxicationInvoluntary : Bool
  cannotKnowOrControl : Bool
  partiallyCapable : Bool
  necessityGround : Bool
  disproportionate : Bool
  courtPunishes75 : Bool
deriving DecidableEq, Repr

/-- §59 para. 3: unawareness of an element fact negates intent attribution. -/
def effectiveMensRea (f : OffenceFacts) : MensRea :=
  if f.mistakeOfElementFact && decide (f.mensRea = MensRea.intent) then
    MensRea.none
  else
    f.mensRea

/-- §59 para. 1: liability requires intent, unless the statute prescribes
negligence liability, or strict liability expressly. -/
def criminallyLiable (f : OffenceFacts) : Bool :=
  match effectiveMensRea f with
  | MensRea.intent => true
  | MensRea.negligence => f.negligencePrescribed
  | MensRea.none => f.strictPrescribed

/-- §80 para. 1: attempt = begun execution, not completed or result not achieved. -/
def isAttempt (f : OffenceFacts) : Bool :=
  f.begunExecution && (!f.completedAct || !f.achievedResult)

theorem intent_liable {f : OffenceFacts} (h : f.mensRea = MensRea.intent)
    (hm : f.mistakeOfElementFact = false) : criminallyLiable f = true := by
  simp [criminallyLiable, effectiveMensRea, h, hm]

theorem negligence_needs_prescription {f : OffenceFacts} (h : f.mensRea = MensRea.negligence)
    (hm : f.mistakeOfElementFact = false) (hp : f.negligencePrescribed = false) :
    criminallyLiable f = false := by
  simp [criminallyLiable, effectiveMensRea, h, hm, hp]

theorem mistake_negates_intent {f : OffenceFacts} (h : f.mensRea = MensRea.intent)
    (hm : f.mistakeOfElementFact = true) (hs : f.strictPrescribed = false) :
    criminallyLiable f = false := by
  simp [criminallyLiable, effectiveMensRea, h, hm, hs]

theorem attempt_example :
    isAttempt ⟨MensRea.intent, false, false, false, true, true, false, false, false, false, false, false, false, false⟩ = true := by decide
theorem completed_example :
    isAttempt ⟨MensRea.intent, false, false, false, true, true, true, false, false, false, false, false, false, false⟩ = false := by decide
theorem not_begun_example :
    isAttempt ⟨MensRea.intent, false, false, false, false, false, false, false, false, false, false, false, false, false⟩ = false := by decide

/-- §80 para. 2 scaling: two-thirds of the numeric bounds (Nat division).
Life/death flags are carried unchanged (pilot limit, see module doc). -/
def scaleAttemptBound : Option Nat -> Option Nat
  | none => none
  | some m => some (m * 2 / 3)

def scaleAttempt (b : PenaltyBounds) : PenaltyBounds :=
  ⟨b.sec, scaleAttemptBound b.prisonMin, scaleAttemptBound b.prisonMax,
   scaleAttemptBound b.fineMin, scaleAttemptBound b.fineMax, b.life, b.death⟩

/-- Look up bounds by section id in a bounds list. -/
def findBounds : SectionId -> List PenaltyBounds -> Option PenaltyBounds
  | _, [] => none
  | id, b :: bs => if decide (b.sec = id) then some b else findBounds id bs

theorem theft_attempt_example :
    (findBounds ⟨334, 0⟩ penalBounds).map scaleAttempt =
      some ⟨⟨334, 0⟩, none, some 2, none, some 40000, false, false⟩ := by
  decide

/-- §65 para. 1 incapacity (fully unable to know right/wrong or control oneself),
defeated by partial capability (§65 para. 2). -/
def incapable (f : OffenceFacts) : Bool :=
  f.cannotKnowOrControl && !f.partiallyCapable

/-- §§65–66 exemption: incapacity, unless voluntary intoxication bars the
§65 defence (§66); involuntary intoxication (unaware or forced) preserves it. -/
def exempt65 (f : OffenceFacts) : Bool :=
  incapable f && (!f.intoxicated || f.intoxicationInvoluntary)

/-- §67 necessity: ground present and act not disproportionate. -/
def exempt67 (f : OffenceFacts) : Bool :=
  f.necessityGround && !f.disproportionate

def isExempt (f : OffenceFacts) : Bool :=
  exempt65 f || exempt67 f

theorem mental_exempt {f : OffenceFacts} (h1 : f.cannotKnowOrControl = true)
    (h2 : f.partiallyCapable = false) (h3 : f.intoxicated = false) :
    exempt65 f = true := by
  simp [exempt65, incapable, h1, h2, h3]

theorem voluntary_intoxication_blocks {f : OffenceFacts}
    (h1 : f.cannotKnowOrControl = true) (h2 : f.partiallyCapable = false)
    (h3 : f.intoxicated = true) (h4 : f.intoxicationInvoluntary = false) :
    exempt65 f = false := by
  simp [exempt65, incapable, h1, h2, h3, h4]

theorem involuntary_intoxication_exempts {f : OffenceFacts}
    (h1 : f.cannotKnowOrControl = true) (h2 : f.partiallyCapable = false)
    (h3 : f.intoxicated = true) (h4 : f.intoxicationInvoluntary = true) :
    exempt65 f = true := by
  simp [exempt65, incapable, h1, h2, h3, h4]

theorem partial_capability_no_exempt65 {f : OffenceFacts} (h : f.partiallyCapable = true) :
    exempt65 f = false := by
  simp [exempt65, incapable, h]

theorem necessity_exempts {f : OffenceFacts} (h1 : f.necessityGround = true)
    (h2 : f.disproportionate = false) : exempt67 f = true := by
  simp [exempt67, h1, h2]

theorem necessity_disproportionate_no_exempt {f : OffenceFacts}
    (h1 : f.necessityGround = true) (h2 : f.disproportionate = true) :
    exempt67 f = false := by
  simp [exempt67, h1, h2]

/-- Combined outcome: mens rea liability, no exemption, and age band permits
punishment (§75 discretion is the `courtPunishes75` input). -/
def finallyPunishable (birth act : Date) (f : OffenceFacts) : Bool :=
  criminallyLiable f && !isExempt f &&
    (match ageOutcome birth act with
     | AgeOutcome.exempt => false
     | AgeOutcome.measuresOnly => false
     | AgeOutcome.discretionary => f.courtPunishes75
     | AgeOutcome.adult => true)

theorem child_exempt_never_finally {birth act : Date} {f : OffenceFacts}
    (h : ageOutcome birth act = AgeOutcome.exempt) :
    finallyPunishable birth act f = false := by
  simp [finallyPunishable, h]

theorem adult_liable_when_not_exempt {birth act : Date} {f : OffenceFacts}
    (h : ageOutcome birth act = AgeOutcome.adult)
    (hl : criminallyLiable f = true) (he : isExempt f = false) :
    finallyPunishable birth act f = true := by
  simp [finallyPunishable, h, hl, he]

theorem finally_example_adult :
    finallyPunishable ⟨2000, 1, 1⟩ ⟨2020, 1, 1⟩
      ⟨MensRea.intent, false, false, false, true, true, true, false, false, false, false, false, false, false⟩ = true := by
  decide
theorem finally_example_child :
    finallyPunishable ⟨2015, 1, 1⟩ ⟨2020, 1, 1⟩
      ⟨MensRea.intent, false, false, false, true, true, true, false, false, false, false, false, false, false⟩ = false := by
  decide
theorem finally_example_mental_exempt :
    finallyPunishable ⟨2000, 1, 1⟩ ⟨2020, 1, 1⟩
      ⟨MensRea.intent, false, false, false, true, true, true, false, false, true, false, false, false, false⟩ = false := by
  decide
theorem finally_example_75_discretion :
    finallyPunishable ⟨2005, 1, 1⟩ ⟨2022, 1, 1⟩
      ⟨MensRea.intent, false, false, false, true, true, true, false, false, false, false, false, false, true⟩ = true := by
  decide

/-- §75 halving of numeric bounds (floor division; odd amounts round down). -/
def scaleHalfBound : Option Nat -> Option Nat
  | none => none
  | some m => some (m / 2)

def scaleHalf (b : PenaltyBounds) : PenaltyBounds :=
  ⟨b.sec, scaleHalfBound b.prisonMin, scaleHalfBound b.prisonMax,
   scaleHalfBound b.fineMin, scaleHalfBound b.fineMax, b.life, b.death⟩

theorem half_le (m : Nat) : m / 2 ≤ m := Nat.div_le_self m 2

theorem theft75_example :
    (findBounds ⟨334, 0⟩ penalBounds).map scaleHalf =
      some ⟨⟨334, 0⟩, none, some 1, none, some 30000, false, false⟩ := by
  decide

theorem quote_s65 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_65 0) (Rules.nthOr Rules.dummyRule penalBook1Rules 7).quote = true := by
  decide
theorem quote_s66 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_66 0) (Rules.nthOr Rules.dummyRule penalBook1Rules 8).quote = true := by
  decide
theorem quote_s67p3 :
    Rules.containsText (paraTextAt PenalBook1Data.exp_67 3) (Rules.nthOr Rules.dummyRule penalBook1Rules 9).quote = true := by
  decide


end PenalBook1