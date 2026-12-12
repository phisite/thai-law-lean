import ThaiLaw.Basic
import ThaiLaw.Parse

set_option maxRecDepth 8192

/-!
# ThaiLaw.Refs

Section-reference extraction from law text, mirroring the Python linter's
regex (`scripts/lint_refs.py`): every `มาตรา <numeral>` mention, where the
numeral may be Thai or Arabic digits, with an optional `/sub` digit suffix
or the word suffixes `ทวิ` (sub 2) / `ตรี` (sub 3) in the dataset convention
(e.g. `มาตรา ๒๗๗ ทวิ` is section `277/2`).

`headerId` reads the section header at the start of a section text.
Both are structural/fuel recursion so the kernel can `decide` them.
-/

namespace Refs

/-- Code points of `มาตรา`: ม า ต ร า. -/
def matraCP : Text := [3617, 3634, 3605, 3619, 3634]

def digitVal (c : Nat) : Option Nat :=
  match thaiDigit c with
  | some d => some d
  | none => if 48 <= c && c <= 57 then some (c - 48) else none

/-- Take a maximal digit prefix (Thai or Arabic). Returns value, rest, any-digit. -/
def takeDigits : Text -> Nat × Text × Bool
  | [] => (0, [], false)
  | c :: cs =>
    match digitVal c with
    | none => (0, c :: cs, false)
    | some d =>
      let (n, rest, _) := takeDigits cs
      (n + d * (10 ^ (cs.takeWhile (fun x => (digitVal x).isSome)).length), rest, true)

def skipSpaces : Text -> Text
  | 32 :: cs => skipSpaces cs
  | t => t

/-- Parse a reference target after `มาตรา`: spaces, numeral, optional
`/sub` digits or ` ทวิ`/` ตรี`. A `/` with no following digit is malformed
and yields `none` (this is the Penal 285/2 anomaly shape). -/
def parseRefAt (t : Text) : Option (SectionId × Text) :=
  let (base, rest, any) := takeDigits (skipSpaces t)
  if !any then
    none
  else
    match rest with
    | 47 :: r =>
      let (sub, rest2, any2) := takeDigits r
      if any2 then some (⟨base, sub⟩, rest2) else none
    | _ =>
      if Parse.startsWith (th!" ทวิ") rest then
        some (⟨base, 2⟩, rest.drop 4)
      else if Parse.startsWith (th!" ตรี") rest then
        some (⟨base, 3⟩, rest.drop 4)
      else
        some (⟨base, 0⟩, rest)

/-- Section-id(s) referenced in a text, in order, duplicates kept.
Fuel-bounded so the kernel terminates; fuel = text length suffices because
every recursive step consumes at least one code point. -/
def refsFromFuel : Nat -> Text -> List SectionId
  | 0, _ => []
  | fuel + 1, t =>
    match t with
    | 3617 :: 3634 :: 3605 :: 3619 :: 3634 :: rest =>
      match parseRefAt rest with
      | some (id, rest') => id :: refsFromFuel fuel rest'
      | none => refsFromFuel fuel rest
    | _ :: rest => refsFromFuel fuel rest
    | [] => []

def refsFrom (t : Text) : List SectionId :=
  refsFromFuel t.length t

/-- The section id declared by a section text's own `มาตรา ...` header, if any. -/
def headerId (t : Text) : Option SectionId :=
  match t with
  | 3617 :: 3634 :: 3605 :: 3619 :: 3634 :: rest =>
    (parseRefAt rest).map Prod.fst
  | _ => none

theorem header_plain : headerId (th!"มาตรา ๑๙๓  ในกรณี") = some ⟨193, 0⟩ := by decide
theorem header_slash : headerId (th!"มาตรา ๑๙๓/๑  การนับ") = some ⟨193, 1⟩ := by decide
theorem header_word_sub : headerId (th!"มาตรา ๒๗๗ ทวิ  ถ้า") = some ⟨277, 2⟩ := by decide
theorem header_word_sub3 : headerId (th!"มาตรา ๓๑๒ ตรี  ผู้ใด") = some ⟨312, 3⟩ := by decide
theorem header_typo_none : headerId (th!"มาตร ๗๙๘  กิจการ") = none := by decide
theorem header_malformed_none : headerId (th!"มาตรา ๒๘๕/  ถ้า") = none := by decide

theorem ref_found : ⟨1448, 0⟩ ∈
    refsFrom (th!"ผู้เยาว์ย่อมบรรลุนิติภาวะเมื่อทำการสมรส หากการสมรสนั้นได้ทำตามบทบัญญัติมาตรา ๑๔๔๘") := by
  decide

theorem ref_word_sub_found : ⟨310, 2⟩ ∈
    refsFrom (th!"ถ้าการกระทำความผิดตามมาตรา ๓๑๐ ทวิ หรือมาตรา ๓๑๒") := by
  decide

theorem no_digits_no_ref : refsFrom (th!"ตามมาตราวรรคหนึ่ง") = [] := by decide

end Refs