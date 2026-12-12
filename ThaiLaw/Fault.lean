import ThaiLaw.Basic
import ThaiLaw.Refs

/-!
# ThaiLaw.Fault

Mechanical fault kinds and checkers for the Phase 1 linter, mirroring
`scripts/lint_refs.py`. A checker returning `some kind` is a *textual fact*
about the frozen snapshot (proved in `ThaiLaw/Faults.lean` for each concrete
finding); whether the fact is legally significant is a separate reading-tier
question, exactly as in lean-us-law's evidence tiering.
-/

namespace Fault

inductive Kind where
  | headerMismatch
  | headerMissingOrMalformed
  | duplicateId
  | danglingRef
deriving DecidableEq, Repr

/-- Header fault of a row: missing/malformed header, or header id ≠ row id. -/
def headerKind (rowId : SectionId) (text : Text) : Option Kind :=
  match Refs.headerId text with
  | none => some Kind.headerMissingOrMalformed
  | some h => if h = rowId then none else some Kind.headerMismatch

theorem headerKind_none_of_correct {id : SectionId} {t : Text}
    (h : Refs.headerId t = some id) : headerKind id t = none := by
  simp [headerKind, h]

theorem headerKind_mismatch_of_wrong {rowId h : SectionId} {t : Text}
    (hh : Refs.headerId t = some h) (hne : h ≠ rowId) :
    headerKind rowId t = some Kind.headerMismatch := by
  simp [headerKind, hh, hne]

/-- Membership test on section ids (own recursion; avoids BEq assumptions). -/
def memId (id : SectionId) : List SectionId -> Bool
  | [] => false
  | x :: xs => decide (x = id) || memId id xs

/-- Occurrence count of an id in a corpus id list. -/
def countId (id : SectionId) : List SectionId -> Nat
  | [] => 0
  | x :: xs => (if x = id then 1 else 0) + countId id xs

theorem countId_pos_of_mem {id : SectionId} {ids : List SectionId}
    (h : id ∈ ids) : 1 <= countId id ids := by
  induction ids with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = id
    · simp [countId, hx]
    · have hmem : id ∈ xs := by
        rcases List.mem_cons.mp h with hxx | hmem
        · exact absurd hxx.symm hx
        · exact hmem
      have := ih hmem
      simp [countId, hx]
      omega

/-- Duplicate-id fault predicate for one id in a corpus. -/
def duplicateId (id : SectionId) (ids : List SectionId) : Bool :=
  2 <= countId id ids

/-- References in `refs` whose target is absent from `ids`, order kept. -/
def dangling (ids refs : List SectionId) : List SectionId :=
  refs.filter (fun r => !(memId r ids))

theorem dangling_subset {ids refs : List SectionId} {r : SectionId}
    (h : r ∈ dangling ids refs) : r ∈ refs := by
  simp [dangling] at h
  exact h.1

theorem dangling_not_mem {ids refs : List SectionId} {r : SectionId}
    (h : r ∈ dangling ids refs) : memId r ids = false := by
  simp [dangling] at h
  simpa using h.2

end Fault