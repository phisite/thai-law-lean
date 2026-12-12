#!/usr/bin/env python3
"""Fail if any Lean file uses sorry/axiom/native_decide/implemented_by/@[extern].
Covers the whole ThaiLaw/ tree (lexifina's audit covers only part of its tree)."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PATTERN = re.compile(r"\b(sorry|native_decide|implemented_by)\b|^\s*axiom\b|@\[extern")

def main() -> int:
    bad = []
    for f in sorted((ROOT / "ThaiLaw").rglob("*.lean")):
        for i, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            if PATTERN.search(line):
                bad.append(f"{f.relative_to(ROOT)}:{i}: {line.strip()}")
    # also catch the root module
    root = ROOT / "ThaiLaw.lean"
    for i, line in enumerate(root.read_text(encoding="utf-8").splitlines(), 1):
        if PATTERN.search(line):
            bad.append(f"ThaiLaw.lean:{i}: {line.strip()}")
    if bad:
        print("AUDIT FAIL:")
        print("\n".join(bad))
        return 1
    print("audit OK: no sorry/axiom/native_decide/implemented_by/@[extern] in ThaiLaw/")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())