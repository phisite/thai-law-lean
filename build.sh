#!/bin/sh
# Phase 0+1 build (Linux/CI): extract -> lint -> generate -> tests -> audit -> lake build
set -eu
cd "$(dirname "$0")"
PYTHONIOENCODING=utf-8 python3 scripts/extract_book1.py
python3 scripts/extract_book1_v2.py
python3 scripts/extract_ccc_v3.py
python3 scripts/extract_penalties_v3.py
python3 scripts/lint_refs.py
python3 scripts/lint_paras.py
python3 scripts/gen_faults.py
python3 scripts/gen_penalties.py
python3 scripts/gen_penal_book1.py
python3 scripts/reconcile_budget.py
python3 scripts/check_determinism.py
python3 -m unittest scripts.test_extract scripts.test_lint scripts.test_corpus_v2 scripts.test_penalties scripts.test_lint_paras scripts.test_corpus_v3 scripts.test_budget
python3 scripts/audit.py
lake build
