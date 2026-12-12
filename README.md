# Thai law in Lean — Phase 0

Formalizing Thai statute law in Lean 4 (core only, no Mathlib), modeled on
[lexifina/lean-us-law](https://github.com/lexifina/lean-us-law) and
[madeyexz/taiwan-law-lean](https://github.com/madeyexz/taiwan-law-lean):
statute text as kernel-checked data, rules anchored to exact quotes,
python/Lean parser agreement, and an explicit proved-vs-reading evidence split.

**Status: Phase 0 only** — corpus + parser agreement for CCC Book I.
No legal semantics are formalized yet, and no theorem here claims a legal
interpretation is correct.

## What Phase 0 does

1. `scripts/extract_book1.py` extracts CCC Book I (มาตรา 1–193) from a frozen,
   OCS-sourced CSV snapshot (see `sources/SOURCES.md`), validates that every
   section header's Thai numeral (๑๙๓ …) matches its section id, and writes:
   - `sources/ccc-book1-frozen.txt` — canonical frozen corpus (all 193 sections)
   - `sources/ccc-book1-sample.txt` — 11-section sample (1, 5, 6, 15, 19, 20, 21, 149, 150, 151, + 193/1 as an inserted-section form test)
   - `ThaiLaw/CccBook1SampleData.lean` — generated sample data for Lean
2. `scripts/test_extract.py` re-parses the frozen text with an independent
   Python parser and checks it reproduces the CSV rows exactly.
3. `ThaiLaw/Parse.lean` is an independent Lean parser for the canonical format.
4. `ThaiLaw/ParseAgreement.lean` proves by kernel `decide` that the Lean parser
   and the Python extractor produce identical structure on the sample.
5. `scripts/audit.py` fails the build on `sorry`/`axiom`/`native_decide`/
   `implemented_by`/`@[extern]` anywhere in `ThaiLaw/`.

## Layout

```
ThaiLaw/Basic.lean       Text (code points), Thai numerals, BE/CE Date, SectionId, Section, Loc
ThaiLaw/Parse.lean       canonical-format parser (structural recursion, kernel-decidable)
ThaiLaw/CccBook1SampleData.lean   GENERATED sample raw text + expected structure
ThaiLaw/ParseAgreement.lean       parser-agreement theorems (decide)
scripts/extract_book1.py / test_extract.py / audit.py
sources/                 frozen CSV snapshot + extracted canonical text (see SOURCES.md)
```

## Build

Requires [elan](https://leanprover.github.io/) with the toolchain pinned in
`lean-toolchain` (Lean v4.36.0, matching taiwan-law-lean), and Python 3.

Windows: `pwsh .\build.ps1` · Linux/CI: `./build.sh`

## Known limitations (Phase 0)

- **Paragraph breaks are lost.** The source CSV flattens วรรค structure, so each
  section is stored as a single paragraph. Recovering paragraphs/items needs the
  OCS HTML or Royal Gazette source — Phase 1 work.
- **Snapshot is 2021.** Book I text is stable, but the frozen corpus has not yet
  been re-verified against the current consolidated OCS/Gazette text.
- **Lean agreement is proven on the 11-section sample**, not all 193 sections
  (the same code path; extending the sample is a generator change, not a parser change).
- Thai is the only authoritative text. English glosses, if added later, are
  non-authoritative working aids.

## Roadmap

- Phase 1: cross-reference fault linter over CCC + Criminal Code (dangling
  มาตรา references, repealed-law mentions, numbering gaps) — needs paragraph
  recovery first.
- Phase 2: CCC Book I semantic rules (capacity §§15–27, juristic acts
  §§149–157) with open-textured predicates (§5 good faith, §150 public order)
  modeled as sourced data, never as decidable definitions.

## License

CC0-1.0 (see `LICENSE`), matching lean-us-law. The dataset is public domain
per its source (see `sources/SOURCES.md`).