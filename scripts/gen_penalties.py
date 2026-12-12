#!/usr/bin/env python3
"""Extract concrete penalty bounds from the Penal Code snapshot and generate
ThaiLaw/Penalties.lean (ids + bounds only -- no statute texts embedded).

Parses the first concrete clause of each kind per section:
  จำคุกตั้งแต่ X ถึง Y ปี / ตั้งแต่ X ปี / ไม่เกิน X ปี, ปรับ likewise (บาท),
  จำคุกตลอดชีวิต, ประหารชีวิต.
Numerals are Thai word numerals (สามปี, หกหมื่นบาท, ยี่สิบปี...) or digit runs.
Referential clauses (ระวางโทษตามมาตรา…, สองในสามส่วน…) yield no record.
Records are keyed by HEADER id (มาตรา in the text), first row wins.
Graded multi-tier penalties within one section: only the first concrete
clause per kind is recorded -- a documented pilot limitation.
"""
import csv
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
DIGIT_WORDS = {"หนึ่ง": 1, "สอง": 2, "สาม": 3, "สี่": 4, "ห้า": 5, "หก": 6, "เจ็ด": 7, "แปด": 8, "เก้า": 9}
UNITS = {"สิบ": 10, "ร้อย": 100, "พัน": 1000, "หมื่น": 10000, "แสน": 100000, "ล้าน": 1000000}
THAI_DIGITS = {chr(0x0E50 + i): i for i in range(10)}
NUMWORD = r"(?:[๐-๙0-9]+|ยี่สิบ|หนึ่ง|สอง|สาม|สี่|ห้า|หก|เจ็ด|แปด|เก้า|สิบ|ร้อย|พัน|หมื่น|แสน|ล้าน)+"

def tokenize_num(s):
    toks, i = [], 0
    while i < len(s):
        if s.startswith("ยี่สิบ", i):
            toks.append(("unit", 20)); i += len("ยี่สิบ"); continue
        ch = s[i]
        if ch in THAI_DIGITS or ch.isdigit():
            j = i
            while j < len(s) and (s[j] in THAI_DIGITS or s[j].isdigit()):
                j += 1
            run = s[i:j]
            val = 0
            for c in run:
                val = val * 10 + (THAI_DIGITS[c] if c in THAI_DIGITS else int(c))
            toks.append(("digits", val)); i = j; continue
        matched = False
        for w, v in list(DIGIT_WORDS.items()) + list(UNITS.items()):
            if s.startswith(w, i):
                toks.append(("digit" if w in DIGIT_WORDS else "unit", v)); i += len(w); matched = True; break
        if not matched:
            return None
    return toks

def parse_num(s):
    toks = tokenize_num(s)
    if toks is None:
        return None
    result, pending = 0, None
    for kind, v in toks:
        if kind in ("digit", "digits"):
            pending = v
        else:  # unit
            result += (pending if pending is not None else 1) * v
            pending = None
    return result + (pending or 0)

def find_range(text, keyword, unitword):
    m = re.search(rf"{keyword}ตั้งแต่\s*({NUMWORD})\s*{unitword}\s*ถึง\s*({NUMWORD})\s*{unitword}", text)
    if m:
        return parse_num(m.group(1)), parse_num(m.group(2))
    m = re.search(rf"{keyword}ตั้งแต่\s*({NUMWORD})\s*{unitword}", text)
    if m:
        return parse_num(m.group(1)), None
    m = re.search(rf"{keyword}ไม่เกิน\s*({NUMWORD})\s*{unitword}", text)
    if m:
        return None, parse_num(m.group(1))
    return None, None

HEADER_RE = re.compile(r"^มาตรา\s*([๐-๙0-9]+)(?:\s*/\s*([๐-๙0-9]+)|\s*(ทวิ|ตรี))?")
WORD_SUB = {"ทวิ": 2, "ตรี": 3}

def header_id(text):
    m = HEADER_RE.match(text)
    if not m:
        return None
    def n2i(tok):
        v = 0
        for ch in tok:
            v = v * 10 + (THAI_DIGITS[ch] if ch in THAI_DIGITS else int(ch))
        return v
    sub = n2i(m.group(2)) if m.group(2) else WORD_SUB.get(m.group(3), 0)
    return (n2i(m.group(1)), sub)

def parse_canonical(path):
    secs, cur = [], None
    for line in path.read_text(encoding="utf-8").split("\n"):
        if line.startswith("@s "):
            _, b, s = line.split()
            cur = ((int(b), int(s)), [])
            secs.append(cur)
        elif line.startswith("@p ") and cur is not None:
            cur[1].append(line[4:].strip())
    return secs

def extract():
    records, stats = [], {"sections": 0, "header_mismatch": 0, "no_concrete": 0}
    for sid, paras in parse_canonical(ROOT / "sources" / "penal-frozen-v3.txt"):
        stats["sections"] += 1
        text = " ".join(paras)
        if not paras or header_id(paras[0]) != sid:
            stats["header_mismatch"] += 1
            continue
        pmin, pmax = find_range(text, "จำคุก", "ปี")
        fmin, fmax = find_range(text, "ปรับ", "บาท")
        life = "จำคุกตลอดชีวิต" in text
        death = "ประหารชีวิต" in text
        if pmin is None and pmax is None and fmin is None and fmax is None and not life and not death:
            stats["no_concrete"] += 1
            continue
        records.append({"sec": sid, "pmin": pmin, "pmax": pmax, "fmin": fmin, "fmax": fmax, "life": life, "death": death})
    return records, stats

def opt(v):
    return "none" if v is None else f"some {v}"

def main() -> int:
    records, stats = extract()
    bad = [r for r in records if (r["pmin"] is not None and r["pmax"] is not None and r["pmin"] > r["pmax"]) or (r["fmin"] is not None and r["fmax"] is not None and r["fmin"] > r["fmax"])]
    r334 = [r for r in records if r["sec"] == (334, 0)]
    print(f"stats={stats} records={len(records)} insane_bounds={len(bad)} sec334={r334}")
    for r in bad[:5]:
        print("INSANE", r)
    assert not bad, "lower bound exceeds upper bound in parsed records"
    assert len(r334) == 1 and r334[0]["pmax"] == 3 and r334[0]["fmax"] == 60000, f"§334 unexpected: {r334}"

    lines = ["-- GENERATED by scripts/gen_penalties.py -- do not edit by hand.",
             "-- Penal Code penalty bounds parsed from official corpus v3 (sources/penal-frozen-v3.txt)",
             "-- (first concrete clause per kind; see gen_penalties.py docstring).",
             "import ThaiLaw.Basic", "",
             "/-- Concrete penalty bounds for one Penal Code section. `none` = not in clause. -/",
             "structure PenaltyBounds where",
             "  sec : SectionId",
             "  prisonMin : Option Nat",
             "  prisonMax : Option Nat",
             "  fineMin : Option Nat",
             "  fineMax : Option Nat",
             "  life : Bool",
             "  death : Bool",
             "deriving DecidableEq, Repr", "",
             "def leOpt : Option Nat -> Option Nat -> Bool",
             "  | some a, some b => decide (a ≤ b)",
             "  | _, _ => true", "",
             "def sane (b : PenaltyBounds) : Bool :=",
             "  leOpt b.prisonMin b.prisonMax && leOpt b.fineMin b.fineMax", "",
             "set_option maxRecDepth 8192", "",
             "def penalBounds : List PenaltyBounds := ["]
    for r in records:
        b, s = r["sec"]
        lines.append(f"  ⟨⟨{b}, {s}⟩, {opt(r['pmin'])}, {opt(r['pmax'])}, {opt(r['fmin'])}, {opt(r['fmax'])}, {str(r['life']).lower()}, {str(r['death']).lower()}⟩,")
    lines += ["]", "",
              f"theorem penal_bounds_count : penalBounds.length = {len(records)} := by decide",
              "theorem penal_bounds_sane : penalBounds.all sane = true := by decide", ""]
    (ROOT / "ThaiLaw" / "Penalties.lean").write_bytes("\n".join(lines).encode("utf-8"))
    n_life = sum(1 for r in records if r["life"]); n_death = sum(1 for r in records if r["death"])
    print(f"generated ThaiLaw/Penalties.lean records={len(records)} life={n_life} death={n_death}")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())