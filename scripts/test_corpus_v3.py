#!/usr/bin/env python3
"""Corpus v3 tests: official Krisdika canonical text structure."""
import importlib.util
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("extract_ccc_v3", ROOT / "scripts" / "extract_ccc_v3.py")
v3 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v3)

def parse_canonical(text):
    sections, cur = [], None
    for line in text.split("\n"):
        if not line or line.startswith("@book"):
            continue
        if line.startswith("@s "):
            _, b, s = line.split()
            cur = {"id": (int(b), int(s)), "paras": []}
            sections.append(cur)
        elif line.startswith("@p "):
            m = re.match(r"@p (\d+) (.*)$", line, re.S)
            cur["paras"].append(m.group(2))
    return sections

class TestCorpusV3(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.full = parse_canonical((ROOT / "sources" / "ccc-full-frozen-v3.txt").read_text(encoding="utf-8"))
        cls.book1 = parse_canonical((ROOT / "sources" / "ccc-book1-frozen-v3.txt").read_text(encoding="utf-8"))
        cls.by_id = {s["id"]: s for s in cls.full}

    def test_counts_and_uniqueness(self):
        self.assertEqual(len(self.full), 1849)
        self.assertEqual(len(self.by_id), 1849)
        self.assertEqual(len(self.book1), 228)
        for n in range(1, 194):
            self.assertIn((n, 0), self.by_id)

    def test_official_details(self):
        self.assertEqual(len(self.by_id[(15, 0)]["paras"]), 2)
        self.assertTrue(self.by_id[(15, 0)]["paras"][0].startswith("มาตรา ๑๕"))
        # official header is correct here (CSV/mirror both carry the มาตร typo)
        self.assertTrue(self.by_id[(798, 0)]["paras"][0].startswith("มาตรา ๗๙๘"))
        self.assertIn((1096, 2), self.by_id)  # มาตรา ๑๐๙๖ ทวิ word-form header
        self.assertIn((1755, 0), self.by_id)
        self.assertIn((193, 35), self.by_id)

    def test_book1data_generated_from_v3(self):
        lean = (ROOT / "ThaiLaw" / "CccBook1Data.lean").read_text(encoding="utf-8")
        self.assertEqual(lean.count("theorem agree_"), 228)
        seg = lean[lean.index("def exp_15"):lean.index("theorem agree_15")]
        self.assertIn("⟨2,", seg)

    def test_dom_reparse_matches_canonical(self):
        sections = v3.parse_body(v3.load_body_paras())
        self.assertEqual(len(sections), 1849)
        self.assertEqual(sections[14][0], 15)

if __name__ == "__main__":
    unittest.main(verbosity=2)