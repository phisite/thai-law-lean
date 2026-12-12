#!/bin/sh
# Phase 0 build (Linux/CI): extract corpus -> python tests -> audit -> lake build
set -eu
cd "$(dirname "$0")"
PYTHONIOENCODING=utf-8 python3 scripts/extract_book1.py
python3 -m unittest scripts.test_extract
python3 scripts/audit.py
lake build
