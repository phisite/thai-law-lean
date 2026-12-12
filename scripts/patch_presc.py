import pathlib
p = pathlib.Path("ThaiLaw/Prescription.lean")
s = p.read_text(encoding="utf-8")
def rep(old, new, cnt=1):
    global s
    assert old in s, old[:70]
    s = s.replace(old, new, cnt)

# docstring exclusions update
rep("""Documented exclusions (future work, not silent gaps):
§193/13 accrual variants (accrual date is an input), §193/17 retroactive
nullification of filing interruption, §193/19–23 suspension windows
(force majeure, minority, spouses, death), §193/35 post-completion
acknowledgment period, §193/6 month/part periods, §193/7 extension start.""",
"""Suspensions/extensions modeled as input-triggered deadline extensions
(§193/17 retroactive nullification via `filingVoided`; §193/19 force
majeure +30d; §§193/20–21 capacity/guardian +1y; §193/22 marriage-end +1y;
§193/23 death +1y; §193/17 para. 2 sixty-day grace). §193/35 is a separate
acknowledgment-claim deadline (`ackClaimDeadline`), subject to §193/27.
Remaining exclusions: §193/13 accrual variants (accrual date is an input),
§193/16 installment-acknowledgment evidence right, §193/6 month/part periods.""")

# ClaimFacts: add fields
rep("""structure ClaimFacts where
  accrual : Date
  kind : ClaimKind
  ackDate : Option Date
  interruptEnd : Option Date
  agreedPeriodYears : Option Nat""",
"""structure ClaimFacts where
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
  para2FinalDate : Option Date""")

# effectiveStart + extensions: replace def effectiveStart ... def deadlineOf block
a = s.index("/-- Restart date after interruption")
b = s.index("/-- Full deadline with §193/8 holiday rollover. -/")
new_block = '''/-- Restart date after interruption (§193/15: prior elapsed time not counted).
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
    unfold extendToYear
    split
    · next h => exact Nat.le_of_decide_eq_true h
    · next h => simp

theorem extendByDays_ge (d : Date) (t : Option Date) (n : Nat) :
    d.key ≤ (extendByDays d t n).key := by
  cases t with
  | none => simp [extendByDays]
  | some t =>
    unfold extendByDays
    split
    · next h => exact Nat.le_of_decide_eq_true h
    · next h => simp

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
  unfold deadlineOf
  exact le_trans (extendByDays_ge _ _ _)
    (le_trans (extendToYear_ge _ _)
      (le_trans (extendToYear_ge _ _)
        (le_trans (extendToYear_ge _ _) (extendByDays_ge _ _ _))))

/-- §193/35 separate claim arising from a written/security acknowledgment
after completion (§193/28 para. 2): two years from the acknowledgment.
`ackDate` here must be such an acknowledgment (input discipline),
and the result remains subject to §193/27. -/
def ackClaimDeadline (f : ClaimFacts) : Option Date :=
  f.ackDate.map (fun a => periodEnd a 2)

'''
s = s[:a] + new_block + s[b:]

# deadline_ignores_agreed: extend hypotheses + proof
rep("""theorem deadline_ignores_agreed {a b : ClaimFacts} {h : Date -> Bool}
    (h1 : a.accrual = b.accrual) (h2 : a.kind = b.kind)
    (h3 : a.ackDate = b.ackDate) (h4 : a.interruptEnd = b.interruptEnd) :""",
"""theorem deadline_ignores_agreed {a b : ClaimFacts} {h : Date -> Bool}
    (h1 : a.accrual = b.accrual) (h2 : a.kind = b.kind)
    (h3 : a.ackDate = b.ackDate) (h4 : a.interruptEnd = b.interruptEnd)
    (h5 : a.filingVoided = b.filingVoided) (h6 : a.forceMajeureEnd = b.forceMajeureEnd)
    (h7 : a.capacityDate = b.capacityDate) (h8 : a.marriageEndDate = b.marriageEndDate)
    (h9 : a.deathDate = b.deathDate) (h10 : a.para2FinalDate = b.para2FinalDate) :""")
rep("  unfold deadline deadlineOf effectiveStart baseDeadline\n  rw [h1, h2, h3, h4]",
    "  unfold deadline deadlineOf effectiveStart baseDeadline extendToYear extendByDays\n  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]")

# literal updates: append new fields to existing ClaimFacts literals
tail = ", false, none, none, none, none, none⟩"
for old in ["ClaimKind.general, none, none, none⟩",
            "ClaimKind.general, some ⟨2005, 1, 1⟩, none, none⟩",
            "ClaimKind.general, none, some ⟨2012, 6, 1⟩, none⟩",
            "ClaimKind.general, some ⟨2015, 1, 1⟩, none, none⟩"]:
    assert old in s, old
    assert old.count("⟩") >= 1
    s = s.replace(old, old[:-1] + tail)
p.write_text(s, encoding="utf-8")
print("patched core")
PYEOF=1