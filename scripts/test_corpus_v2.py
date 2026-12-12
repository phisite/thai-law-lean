#!/usr/bin/env python3
"""Corpus v2 tests: canonical frozen text parses back to the extractor's
structure (independent parser), §15 paragraph split recovered, no ZWSP."""
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent

def parse_canonical(text):
    sections, cur = [], None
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
            raise ValueError(line[:40])
    return sections

class TestCorpusV2(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = (ROOT / "sources" / "ccc-book1-frozen-v2.txt").read_text(encoding="utf-8")
        cls.parsed = parse_canonical(cls.text)

    def test_counts(self):
        self.assertEqual(len(self.parsed), 228)
        plain = [s["base"] for s in self.parsed if s["sub"] == 0]
        self.assertEqual(plain, list(range(1, 194)))
        multi = [s for s in self.parsed if len(s["paras"]) > 1]
        self.assertEqual(len(multi), 79)

    def test_section15_two_paragraphs(self):
        s15 = [s for s in self.parsed if s["base"] == 15][0]
        self.assertEqual(len(s15["paras"]), 2)
        self.assertTrue(s15["paras"][0][1].endswith("สิ้นสุดลงเมื่อตาย"))
        self.assertTrue(s15["paras"][1][1].startswith("ทารกในครรภ์มารดาก็สามารถมีสิทธิ"))

    def test_no_zero_width(self):
        self.assertNotIn("\u200b", self.text)
        self.assertNotIn("\r", self.text)

    def test_book1data_generated_from_v2(self):
        lean = (ROOT / "ThaiLaw" / "CccBook1Data.lean").read_text(encoding="utf-8")
        seg = lean[lean.index("def exp_15"):lean.index("theorem agree_15")]
        self.assertIn("⟨2,", seg)  # §15 has two paragraphs in v2
        self.assertIn("def exp_193_35", lean)
        self.assertIn("theorem agree_193_35", lean)

    def test_para_numbering_sequential(self):
        for s in self.parsed:
            self.assertEqual([n for n, _ in s["paras"]], list(range(1, len(s["paras"]) + 1)))

if __name__ == "__main__":
    unittest.main(verbosity=2)