# Phase 0 build (Windows): extract corpus -> python tests -> audit -> lake build
$ErrorActionPreference = 'Stop'
$env:PYTHONIOENCODING = 'utf-8'
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
python scripts\extract_book1.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python -m unittest scripts.test_extract
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
python scripts\audit.py
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
lake build
