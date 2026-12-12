import ThaiLaw.Basic

/-!
# ThaiLaw.Parse

Independent Lean parser for the canonical frozen corpus format produced by
`scripts/extract_book1.py`:

```
@book ccc-book1
@s <base> <sub>
@p <paraNo> <text...>
```

`@s` starts a new section, `@p` appends a paragraph to the current section,
other lines (including the `@book` banner and blanks) are skipped — the
Python extractor guarantees well-formed input, and the agreement theorems in
`ThaiLaw/ParseAgreement.lean` check this parser against the Python parser's
output on the frozen sample.

Everything is structural recursion on `List Nat`, so the kernel can `decide`
parser agreement.
-/

namespace Parse

/-- Split code points into lines at LF (10). Always returns at least one line. -/
def splitLines : Text -> List Text
  | [] => [[]]
  | c :: cs =>
    match splitLines cs with
    | [] => [[c]]
    | l :: ls => if c == 10 then [] :: (l :: ls) else (c :: l) :: ls

/-- Does `t` start with `pre`? -/
def startsWith : Text -> Text -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && startsWith as bs

/-- Parse an ASCII decimal prefix; returns the number and the remaining text. -/
def parseNatPrefix : Text -> Nat × Text
  | [] => (0, [])
  | c :: cs =>
    if 48 <= c && c <= 57 then
      let (n, rest) := parseNatPrefix cs
      (n + (c - 48) * (10 ^ (cs.takeWhile (fun x => 48 <= x && x <= 57)).length), rest)
    else
      (0, c :: cs)

/-- Parse a number, skip one following space, then parse a second number. -/
def parseTwoNats (line : Text) : Nat × Nat :=
  let (a, rest) := parseNatPrefix line
  let (b, _) := parseNatPrefix (rest.drop 1)
  (a, b)

/-- Parse a number, returning it and the payload after the following single space. -/
def parseNatAndRest (line : Text) : Nat × Text :=
  let (n, rest) := parseNatPrefix line
  (n, rest.drop 1)

/-- Append a paragraph to a section under construction. -/
def addPara (s : Section) (no : Nat) (text : Text) : Section :=
  ⟨s.id, s.paras ++ [⟨no, text⟩], s.items⟩

/-- Fold lines into sections. `done` accumulates finished sections in reverse. -/
def parseLines : List Text -> List Section -> Option Section -> List Section
  | [], done, none => done.reverse
  | [], done, some cur => (cur :: done).reverse
  | line :: lines, done, cur =>
    if startsWith (th!"@s ") line then
      let (base, sub) := parseTwoNats (line.drop 3)
      let newSec : Section := ⟨⟨base, sub⟩, [], []⟩
      let done' := match cur with
        | none => done
        | some c => c :: done
      parseLines lines done' (some newSec)
    else if startsWith (th!"@p ") line then
      let (no, text) := parseNatAndRest (line.drop 3)
      match cur with
      | none => parseLines lines done none
      | some c => parseLines lines done (some (addPara c no text))
    else
      parseLines lines done cur

/-- Parse canonical frozen corpus text into sections. -/
def parse (t : Text) : List Section :=
  parseLines (splitLines t) [] none

/-- Section ids of a parsed corpus, in order. -/
def ids (ss : List Section) : List SectionId :=
  ss.map Section.id

end Parse