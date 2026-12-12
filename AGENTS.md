# AGENTS.md — thai-law-lean project playbook

## Lean `decide` rules (learned the hard way, 2026-12-12)

- Represent text as literal `Nat` codepoint lists, never via
  `List.map Char.toNat (String.toList ...)` at kernel-reduce time
  (heartbeat timeouts). The `th!` macro is fine for short literals;
  parenthesize it as a function argument: `f (th!"...")`.
- Generated data files start with `set_option maxRecDepth 16384` and
  `set_option maxHeartbeats 800000`. Default depth (512) is too small
  for almost every `decide` here.
- One theorem per section/command — a single giant literal list blows
  elab depth. Small commands, bounded depth.
- Never name a constructor `section` (keyword). Use `sec`.
- Prefer `simp only [defs]` / `unfold` + `rw` over `simp [defs]`
  (full simp loops or normalizes the two sides differently).

## Scratch scripts

Probe/patch/inspect one-off Python goes to `%TEMP%\opencode` (or
`scripts/` only if it becomes a keeper), never committed. Patterns
`scripts/probe_*.py`, `scripts/inspect_*.py`, `scripts/patch_*.py`,
`scripts/read_*.py` are gitignored as a safety net. Real pipeline
scripts (`extract_*`, `gen_*`, `lint_*`, `test_*`, `audit.py`) are the
only permanent residents of `scripts/`.

## Thai user-facing copy

Legal register pass before showing the user: statutory vocabulary
(บัญญัติ, สะดุดหยุดลง, อายุความ), no English calques (เชิงกลไก, แช่แข็ง),
standard abbreviations ป.พ.พ. / ป.อ. (never แพ.ก.), full code names at
first mention. Statute quotations stay verbatim.

## Git defaults

- Commit each successful step locally; push only on explicit ask.
- Presentation-site work lives on the `presentation` branch, not `main`.
- `main` carries code/corpus/Lean only (plus README).

## Corpus capture

Official-text capture method (Krisdika SPA via real browser, DOM
paragraphs, center-styled headings excluded) is documented in
`sources/SOURCES.md` — start there before re-deriving it.