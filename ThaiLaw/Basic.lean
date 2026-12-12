/-!
# ThaiLaw.Basic

Core types for the Thai law formalization (Phase 0).

Design, following `taiwan-law-lean`:
* Law text is `Text = List Nat` (Unicode code points), because kernel
  `decide` on `String` is slow, especially outside ASCII.
* Section identifiers are `(base, sub)` pairs, so inserted sections such as
  มาตรา 193/1 (base 193, sub 1) are first-class; key order assumes `sub < 10000`.
* `Date` stores the CE year; `Date.fromBE` converts Buddhist Era years
  (BE = CE + 543), which is how Thai instruments are dated.
-/

/-- Law text as a list of Unicode code points. -/
abbrev Text := List Nat

/-- Text literal macro: `th!"มาตรา ๑"` is the code-point list of its contents.
Parenthesize when used as a bare function argument: `f (th!"...")`. -/
macro "th!" s:str : term => `(List.map Char.toNat (String.toList $s))

/-- Value of a Thai digit code point (๐-๙ are U+0E50-U+0E59), if any. -/
def thaiDigit : Nat -> Option Nat
  | 3664 => some 0
  | 3665 => some 1
  | 3666 => some 2
  | 3667 => some 3
  | 3668 => some 4
  | 3669 => some 5
  | 3670 => some 6
  | 3671 => some 7
  | 3672 => some 8
  | 3673 => some 9
  | _ => none

/-- Read a digits-only Thai-numeral text, e.g. `๑๙๓` to `193`.
Non-digit code points are skipped, so apply this to a numeral token only. -/
def thaiNum (t : Text) : Nat :=
  t.foldl (fun acc c => match thaiDigit c with
    | some d => acc * 10 + d
    | none => acc) 0

theorem thaiNum_193 : thaiNum (th!"๑๙๓") = 193 := by decide
theorem thaiNum_single : thaiNum (th!"๕") = 5 := by decide
theorem thaiNum_zero : thaiNum (th!"๐") = 0 := by decide

/-- A calendar date; `y` is the CE year (Christian Era). -/
structure Date where
  y : Nat
  m : Nat
  d : Nat
deriving DecidableEq, Repr

namespace Date

/-- Convert a Buddhist Era year (BE = CE + 543) to a CE `Date`. -/
def fromBE (ybe m d : Nat) : Date := ⟨ybe - 543, m, d⟩

/-- Buddhist Era year of a CE date. -/
def beYear (t : Date) : Nat := t.y + 543

/-- Monotone key for ordering (valid while months/days are two-digit). -/
def key (t : Date) : Nat := t.y * 10000 + t.m * 100 + t.d

/-- Decidable `≤` on dates, via `key`. -/
def le (a b : Date) : Bool := a.key <= b.key

theorem fromBE_2535 : (fromBE 2535 1 1).y = 1992 := by decide
theorem beYear_roundtrip (y m d : Nat) : (fromBE (y + 543) m d).beYear = y + 543 := by
  show y + 543 - 543 + 543 = y + 543
  omega

end Date

/-- Section identifier: `มาตรา 193/1` is `⟨193, 1⟩`; plain `มาตรา 5` is `⟨5, 0⟩`. -/
structure SectionId where
  base : Nat
  sub : Nat
deriving DecidableEq, Repr

namespace SectionId

/-- Order key; assumes `sub < 10000` (insertion depth in practice is ≤ 2 digits). -/
def key (s : SectionId) : Nat := s.base * 10000 + s.sub

end SectionId

/-- One paragraph (วรรค) of a section. -/
structure Para where
  no : Nat
  text : Text
deriving DecidableEq, Repr

/-- One (possibly inserted) item inside a paragraph. -/
structure Item where
  paraNo : Nat
  itemNo : Nat
  text : Text
deriving DecidableEq, Repr

/-- A numbered section of a code or act. -/
structure Section where
  id : SectionId
  paras : List Para
  items : List Item
deriving DecidableEq, Repr

/-- A location inside a statute: a section, a paragraph, or an item.
This is the citation target that rules and fault-checks point at.
The section constructor is named `sec` because `section` is a keyword. -/
inductive Loc where
  | sec (id : SectionId)
  | para (id : SectionId) (paraNo : Nat)
  | item (id : SectionId) (paraNo itemNo : Nat)
deriving DecidableEq, Repr

namespace Loc

def sectionId : Loc -> SectionId
  | sec id => id
  | para id _ => id
  | item id _ _ => id

end Loc