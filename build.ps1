# Phase 0+1 build (Windows): extract -> lint -> generate faults -> tests -> audit -> lake build
$ErrorActionPreference = 'Stop'
$env:PYTHONIOENCODING = 'utf-8'
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
python scripts\extract_book1.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\extract_book1_v2.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\extract_ccc_v3.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\extract_penalties_v3.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\lint_refs.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\lint_paras.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\gen_faults.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\gen_penalties.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\gen_penal_book1.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\reconcile_budget.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\check_determinism.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python -m unittest scripts.test_extract scripts.test_lint scripts.test_corpus_v2 scripts.test_penalties scripts.test_lint_paras scripts.test_corpus_v3 scripts.test_budget
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\audit.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
lake build
