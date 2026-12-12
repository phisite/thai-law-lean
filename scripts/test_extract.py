#!/usr/bin/env python3
"""Round-trip test: parse the frozen canonical text with an independent Python
parser and check it reproduces the CSV Book I rows exactly. Stdlib only."""
import csv
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent

def parse_canonical(text):
    sections = []
    cur = None
    for line in text.split("\n"):
        if not line or line.startswith("@book"):
            continue
        if line.startswith("@s "):
            _, b, s = line.split()
            cur = {"base": int(b), "sub": int(s), "paras": []}
            sections.append(cur)
        elif line.startswith("@p "):
            m = re.match(r"@p (\d+) (.*)$", line, re.S)
            cur["paras"].append((int(m.group(1)), m.group(2)))
        else:
            raise ValueError(f"unknown line: {line[:40]!r}")
    return sections

class TestFrozenCorpus(unittest.TestCase):
    def test_book1_roundtrip(self):
        with (ROOT / "sources" / "civil-and-commercial-datasets.csv").open(encoding="utf-8-sig", newline="") as f:
            rows = {r["article"].strip(): r for r in csv.DictReader(f)}
        frozen = (ROOT / "sources" / "ccc-book1-frozen.txt").read_text(encoding="utf-8")
        parsed = parse_canonical(frozen)
        self.assertEqual(len(parsed), 193)
        for sec in parsed:
            self.assertEqual(sec["sub"], 0)
            csv_text = rows[str(sec["base"])]["text"].strip()
            self.assertEqual(sec["paras"], [(1, csv_text)], f"section {sec['base']}")

    def test_sample_roundtrip_and_193_1_form(self):
        sample = (ROOT / "sources" / "ccc-book1-sample.txt").read_text(encoding="utf-8")
        parsed = parse_canonical(sample)
        self.assertEqual([(s["base"], s["sub"]) for s in parsed],
                         [(1,0),(5,0),(6,0),(15,0),(19,0),(20,0),(21,0),(149,0),(150,0),(151,0),(193,1)])

if __name__ == "__main__":
    unittest.main(verbosity=2)