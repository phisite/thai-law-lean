#!/usr/bin/env python3
"""Determinism check: re-run the Python pipeline and verify every generated
artifact is byte-identical. This is the deterministic (LLM-free) route proof:
given the vendored inputs (CSVs, mirror HTML, Krisdika DOM captures), the
extractor/linter/generator pipeline has exactly one output.

Files absent before the run are skipped (fresh-clone behaviour).
Exit 0 iff all compared hashes match.
"""
import hashlib
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ARTIFACTS = [
    "ThaiLaw/CccBook1Data.lean", "ThaiLaw/CorpusIds.lean", "ThaiLaw/Faults.lean",
    "ThaiLaw/Penalties.lean", "ThaiLaw/PenalBook1Data.lean",
    "ThaiLaw/BudgetData.lean",
    "sources/ccc-book1-frozen.txt", "sources/ccc-book1-frozen-v2.txt",
    "sources/ccc-full-frozen-v2.txt", "sources/ccc-book1-frozen-v3.txt",
    "sources/ccc-full-frozen-v3.txt", "sources/penal-frozen-v3.txt",
    "sources/ccc-v3-diff.md", "sources/penal-v3-diff.md",
    "sources/ccc-book1-v2-diff.md", "sources/ccc-full-v2-diff.md",
    "results/faults.csv", "results/faults-v2.csv",
    "results/budget-summary.json", "results/budget-missing-departments.csv",
]
PIPELINE = [
    "extract_book1.py", "extract_book1_v2.py", "extract_ccc_v3.py",
    "extract_penalties_v3.py", "lint_refs.py", "lint_paras.py",
    "gen_faults.py", "gen_penalties.py", "gen_penal_book1.py",
    "reconcile_budget.py",
]

def hashes():
    out = {}
    for rel in ARTIFACTS:
        p = ROOT / rel
        if p.exists():
            out[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
    return out

def main() -> int:
    env = dict(os.environ, PYTHONIOENCODING="utf-8")
    before = hashes()
    for step in PIPELINE:
        sp = ROOT / "scripts" / step
        if not sp.exists():
            continue
        r = subprocess.run([sys.executable, str(sp)], cwd=ROOT, env=env,
                           capture_output=True, text=True, encoding="utf-8")
        if r.returncode != 0:
            print(f"PIPELINE STEP FAILED {step} exit={r.returncode}\n{r.stdout[-800:]}\n{r.stderr[-800:]}")
            return 1
    after = hashes()
    bad = []
    for rel, h in before.items():
        if after.get(rel) != h:
            bad.append(rel)
    for rel in sorted(bad):
        print(f"NONDETERMINISTIC {rel}: {before[rel][:12]} -> {(after.get(rel) or 'missing')[:12]}")
    print(f"compared={len(before)} mismatches={len(bad)}")
    if bad:
        return 1
    print("DETERMINISM PASS: all generated artifacts byte-identical after re-run")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())