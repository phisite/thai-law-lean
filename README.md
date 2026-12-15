# Thai law in Lean — Phase 0 + 1

Formalizing Thai statute law in Lean 4 (core only, no Mathlib), modeled on
[lexifina/lean-us-law](https://github.com/lexifina/lean-us-law) and
[madeyexz/taiwan-law-lean](https://github.com/madeyexz/taiwan-law-lean):
statute text as kernel-checked data, rules anchored to exact quotes,
python/Lean parser agreement, and an explicit proved-vs-reading evidence split.

**Status: Phase 0, Phase 1, Phase 1b (full Book I agreement), a Phase 2
pilot slice, and an FY2568 budget reconciliation pilot done.** Theorems prove
statements about our encoding of the frozen snapshots; none claims a legal
interpretation is correct.

## Phase 0 — corpus + parser agreement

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
   and the Python extractor produce identical structure on the sample, and
   `ThaiLaw/CccBook1Data.lean` (generated) proves it per-section for **all 193
   Book I sections** (`Parse.parse raw_N = [exp_N]`, 193 theorems).

## Phase 1 — cross-reference fault linter (CCC + Penal Code)

`scripts/lint_refs.py` scans both frozen code snapshots (CCC: 1,864 sections;
Penal Code: 443 sections) and writes `results/faults.csv`. `scripts/gen_faults.py`
then generates `ThaiLaw/CorpusIds.lean` (both id lists) and `ThaiLaw/Faults.lean`
— one kernel-`decide` theorem per mechanical finding, re-derived from raw text:

| Finding (mechanical, all Lean-proved) | Count |
|---|---|
| CCC row id 283 whose header reads มาตรา ๓๘๓ (+ duplicate id 283) | 1 + 1 |
| CCC header typo `มาตร` for `มาตรา` (§§798, 1748) | 2 |
| Penal §285/2 header malformed (`มาตรา ๒๘๕/` no sub-numeral) | 1 |
| Penal row id 371 whose header reads มาตรา ๓๗๓ (+ duplicate id 371) | 1 + 1 |
| Dangling / cancelled intra-code section references (§§457 CCC + 411 Penal body refs checked) | 0 |

Plus 47 reading-tier item-sequence candidates (inline (๑)(๒)… anomalies), most
of which are paragraph-restart artifacts of the flattened source text (below).
`ThaiLaw/Refs.lean` mirrors the Python reference regex in Lean (Thai/Arabic
digits, `/sub` form, ทวิ/ตรี word forms: มาตรา ๒๗๗ ทวิ = id 277/2);
`ThaiLaw/Fault.lean` holds the checker kinds and soundness lemmas.
A positive control theorem proves CCC §20's reference to §1448 resolves.

## Phase 2 pilot — CCC Book I semantic rules (`ThaiLaw/Rules.lean`)

Hand-written rule slice with lexifina-style quote anchoring (each rule carries
its `Loc` + exact quoted words; kernel theorems check every quote occurs in
its corpus section, and every cited section exists in `cccIds`):

- **Capacity §§15–21**: `Person` facts (birth date, born-alive, death, valid
  marriage ever) with `completedYears` legal-age arithmetic (majority at the
  completed 20th year, §19), `suiJuris` (of age OR validly married, §§19–20),
  post-birth `personalityAt` (§15 para. 1 model). Quantified theorems:
  majority exactly on the 20th birthday; unmarried minor is not sui juris;
  married minor is; no personality if not born alive.
- **Juristic acts §§149–151**: `ActFacts` → `Validity` (void/voidable/valid).
  §150's public-order predicate is an **input fact**, never decided by the
  model; §151 is a theorem — validity is independent of compliance with
  non-public-order law by construction. §21 consent defect → voidable.

## Phase 2 continued — prescription core (`ThaiLaw/Prescription.lean`)

CCC §§193/9–193/30 computable core over corpus v2: calendar period end
(§193/5 para. 2, incl. Feb-29 clamp), holiday rollover (§193/8, input
predicate), periods by claim kind (§§193/30/32: 10y, 193/33: 5y, 193/34: 2y),
interruption restart (§§193/14–15: acknowledgment and filing-type grounds;
prior elapsed time discarded), §193/11 party-agreement irrelevance (theorem),
§193/29 pleading requirement (theorem). Quote-anchored to `exp_193_N` corpus
Modeled: §193/17 retroactive nullification (`filingVoided`), §193/17 para. 2
sixty-day grace, §§193/19–23 suspension extensions (force majeure +30d,
capacity/guardian +1y, marriage-end +1y, death +1y — input-triggered,
never shortening), §193/35 acknowledgment-claim deadline. Remaining
exclusions in the file header: §193/13 accrual variants (accrual date is
an input), §193/16, §193/6 part-months.

## Phase 2 continued — Penal Code Book I pilot (`ThaiLaw/PenalBook1.lean`)

Deterministic route: decidable functions over typed input facts from the
official v3 Penal corpus, no LLM-derived classifications. Age bands for
§§73–75 in completed years (≤12 exempt, 13–15 measures only, 16–17
discretionary, ≥18 adult — boundary convention documented in the file),
§59 mens rea (intent required unless negligence/strict liability is
prescribed; mistake of element fact negates intent), §80 attempt
definition with two-thirds penalty scaling over `Penalties.lean` bounds.
Targeted section texts (59, 73, 74, 75, 80) are generated into
`ThaiLaw/PenalBook1Data.lean`; quotes are kernel-checked against them.

## FY2568 budget reconciliation pilot (`ThaiLaw/BudgetReconciliation.lean`)

Deterministic, separately verified slice over the Bureau of the Budget's
FY2568 open-data tables. All amounts are exact integer units of 100 baht
(1 million baht = 10,000 units). The three frozen CSVs are SHA-256 checked
before generation by `scripts/reconcile_budget.py` (see `sources/BUDGET.md`).

| View | FY2568 total (million baht) | Units of 100 baht |
|---|---:|---:|
| Budget group by aspect | 3,752,700.0000 | 37,527,000,000 |
| Strategy / agency | 3,752,700.0000 | 37,527,000,000 |
| Transaction type | 3,629,812.6464 | 36,298,126,464 |
| Difference | 122,887.3536 | 1,228,873,536 |

All 2,963 transaction rows satisfy total = recurrent + capital, and every one
of the 2,963 departments shared with the strategy table has identical totals.
The strategy table has 2,985 departments; the **22 departments absent** from
the transaction table sum to exactly 1,228,873,536 units = the aggregate gap.
This is an **open-data coverage/classification gap between two published
views**, not proof of unlawful spending, missing money, or a row arithmetic
error; the data do not establish why those departments are absent.

`ThaiLaw/BudgetData.lean` (generated, 20 kernel-checked theorems over all
rows) and `ThaiLaw/BudgetReconciliation.lean` (10 headline theorems) prove
these properties of the encoded tables. `ThaiLaw/BudgetProcedure.lean`
(28 theorems) is a separate interpretive finite-state pilot over selected
Budgetary Procedures Act B.E. 2561 provisions (ss. 4, 14, 35–36, 39, 43);
its legal predicates are conclusory Boolean inputs and it is not yet
quote-anchored to the official corpus captures.

## Layout

```
ThaiLaw/Basic.lean       Text (code points), Thai numerals, BE/CE Date, SectionId, Section, Loc
ThaiLaw/Parse.lean       canonical-format parser (structural recursion, kernel-decidable)
ThaiLaw/CccBook1SampleData.lean   GENERATED sample raw text + expected structure
ThaiLaw/CccBook1Data.lean         GENERATED per-section raw/expected + 193 agreement theorems
ThaiLaw/ParseAgreement.lean       parser-agreement theorems (decide)
ThaiLaw/Refs.lean        มาตรา reference/header extraction from text
ThaiLaw/Fault.lean       fault kinds, header/duplicate/dangling checkers + soundness lemmas
ThaiLaw/CorpusIds.lean   GENERATED CCC + Penal id lists
ThaiLaw/Faults.lean      GENERATED per-finding theorems (decide) + positive control
ThaiLaw/BudgetData.lean  GENERATED FY2568 tables + 20 kernel-checked theorems
ThaiLaw/BudgetReconciliation.lean  FY2568 headline reconciliation results (10 theorems)
ThaiLaw/BudgetProcedure.lean  selected Budgetary Procedures Act rules (28 theorems, interpretive)
scripts/extract_book1.py / lint_refs.py / gen_faults.py / reconcile_budget.py / test_*.py / audit.py
sources/                 frozen CSV snapshots + extracted canonical text (see SOURCES.md, BUDGET.md)
results/faults.csv       linter findings (mechanical + reading tiers)
results/budget-*.json/csv  FY2568 reconciliation summary and 22 absent departments
```

## Build

Requires [elan](https://leanprover.github.io/) with the toolchain pinned in
`lean-toolchain` (Lean v4.36.0, matching taiwan-law-lean), and Python 3.

Windows: `pwsh .\build.ps1` · Linux/CI: `./build.sh`
(extract → lint → generate → python tests → audit → `lake build`)

## Known limitations

- **Paragraphs recovered in corpus v2, not yet in the Lean encoding.** The
  2021 CSVs flatten วรรค breaks; `scripts/extract_book1_v2.py` recovers them
  from a non-official mirror (`sources/matralaw-ccc.html`, 79 multi-paragraph
  Book I sections, **0 text diffs vs v1** after normalization —
  `sources/ccc-book1-v2-diff.md`; full CCC v2: 1,849 sections, 116 substantive
  diffs vs 2021 — `sources/ccc-full-v2-diff.md`). `scripts/lint_paras.py`
  checks วรรค-level refs on v3 (both codes): 171 paragraph refs + 3,267
  section refs, **0 mechanical findings**; 23 reading-tier item anomalies remain.
  Lean `CccBook1Data` is generated from official corpus v3 (228 sections
  incl. §§193/1–35, real paragraphs).
- **Both codes now have official v3 corpora** (Krisdika SPA DOM captures,
  2026-12-12): CCC 1,849 sections, Penal 448. The 2021 CSV snapshots remain
  only as diff baselines. Full-corpus Gazette-PDF verification remains
  future work (`sources/ocs-spotcheck-2026-12-12.md`).
- **Parser agreement is proven per-section for all of Book I** (228 theorems);
  there is no single whole-corpus `decide` (kernel recursion/heartbeat limits
  require the per-section statements).
- Thai is the only authoritative text. English glosses, if added later, are
  non-authoritative working aids.
- **FY2568 budget:** the kernel checks properties of the encoded CSV tables.
  The gap's cause is not established; the open-data extracts do not prove
  illegality or a misstatement. `BudgetProcedure.lean` is a partial
  interpretive encoding with Boolean legal predicates as inputs, not legal
  advice and not current-law verification.

## Data policy (scaling)

Book I (Phase 0/1b) embeds full section texts in Lean for parser agreement —
a one-off that does not scale (≈620 KB generated file). Beyond Book I, Lean
generated data carries **ids and derived values only** (e.g.
`ThaiLaw/Penalties.lean`: 299 section ids with parsed penalty bounds, no
statute texts). Full texts stay in the Python-side corpus.

**Deterministic pipeline (no LLM readings).** Given the vendored inputs
(CSV snapshots, mirror HTML, Krisdika DOM captures), every extractor,
linter and generator is a deterministic program: `scripts/check_determinism.py`
re-runs the whole Python pipeline and verifies all generated artifacts are
byte-identical. Reading-tier findings are deterministic regex candidates
whose *legal significance* is unconfirmed — not machine-generated readings.

Phase 2 continuation: `scripts/gen_penalties.py` parses concrete penalty
clauses (Thai word numerals: จำคุกตั้งแต่/ไม่เกิน, ปรับ…) from the Penal Code
snapshot into bounds records keyed by header id, with the Lean theorem
`penal_bounds_sane` (every lower ≤ upper) kernel-checked. First concrete
clause per kind per section; referential clauses yield no record.

## Roadmap

- Phase 1b: paragraphs recovered for the full CCC from a mirror (see
  `sources/SOURCES.md`); official Krisdika spot-check corroborates sampled
  diffs. Parser agreement covers all of Book I (228 theorems, official v3 shape).
- Phase 2 (continued): Criminal Code Book I elements (attempt/liability),
  remaining Book I capacity and juristic-act rules — open-textured
  predicates (§5 good faith, §150 public order, mens rea) stay sourced
  inputs, never decidable definitions.
  §150 public order, mens rea) stay sourced inputs, never decidable definitions.

## License

CC0-1.0 (see `LICENSE`), matching lean-us-law. The datasets are public domain
per their source (see `sources/SOURCES.md`).