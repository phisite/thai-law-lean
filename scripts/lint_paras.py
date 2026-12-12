#!/usr/bin/env python3
"""Paragraph-level linter over corpus v3 canonical texts (CCC + Penal Code).

New mechanical checks enabled by recovered วรรค structure:
  para_ref_dangling      มาตรา X วรรค N cited, but X has < N paragraphs
  para_ref_unknown_section  paragraph-ref target section absent from the code
  section_ref_dangling   มาตรา X cited, X absent from the code's id set
                         (range placeholders มาตรา A - B (ยกเลิก) cover A..B)
Reading-tier:
  item_gap_para / item_dup_para
                         inline (๑)(๒)… sequence anomalies *within* one paragraph
Limitations: วรรค references without an explicit มาตรา in the same phrase
(e.g. “วรรคหนึ่งและวรรคสอง”) are attributed by list-continuation/forward
heuristics; compound word-number paragraph refs above ten (สิบห้า etc.) and
วรรคสุดท้าย forms are not covered (digit forms are).
Output: results/faults-v2.csv (both codes). Exit 0 (findings are the output).
"""
import csv
import collections
import importlib.util
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("gen_penalties", ROOT / "scripts" / "gen_penalties.py")
gp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(gp)
WORD_SUB = gp.WORD_SUB
PARA_NUM = r"(?:แรก|หนึ่ง|สอง|สาม|สี่|ห้า|หก|เจ็ด|แปด|เก้า|สิบ|[๐-๙0-9]+)"
REF_RE = re.compile(r"มาตรา\s*([๐-๙0-9]+)(?:\s*/\s*([๐-๙0-9]+)|\s*(ทวิ|ตรี))?")
PARA_REF_RE = re.compile(
    r"มาตรา\s*([๐-๙0-9]+)(?:\s*/\s*([๐-๙0-9]+)|\s*(ทวิ|ตรี))?\s*วรรค(?:ที่)?\s*(แรก|" + PARA_NUM + ")")
ITEM_RE = re.compile(r"\(([๐-๙0-9]+)\)")
RANGE_RE = re.compile(r"^มาตรา\s*(\d+)\s*(?:-|ถึง\s*มาตรา)\s*(\d+)")
COMMON_EXTERNAL = ["ประมวลกฎหมายวิธีพิจารณาความแพ่ง",
                   "ประมวลกฎหมายวิธีพิจารณาความอาญา", "รัฐธรรมนูญ"]
CORPORA = [
    ("sources/ccc-full-frozen-v3.txt", "ccc", COMMON_EXTERNAL + ["ประมวลกฎหมายอาญา"]),
    ("sources/penal-frozen-v3.txt", "penal", COMMON_EXTERNAL + ["ประมวลกฎหมายแพ่งและพาณิชย์"]),
]

def n2i(tok):
    return gp.parse_num(tok)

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

def fmt(t):
    return f"{t[0]}/{t[1]}" if t[1] else str(t[0])

def target_of(m):
    sub = n2i(m.group(2)) if m.group(2) else WORD_SUB.get(m.group(3), 0)
    return (n2i(m.group(1)), sub)

def external_nearby(text, start, end, names):
    window = text[max(0, start - 50): end + 40]
    return any(n in window for n in names)

def lint_corpus(path, code, external_names, findings, stats):
    sections = parse_canonical((ROOT / path).read_text(encoding="utf-8"))
    by_id = {}
    for s in sections:
        by_id.setdefault(s["id"], s)
    ranges = []
    for s in sections:
        if s["paras"]:
            rm = RANGE_RE.match(s["paras"][0].strip())
            if rm:
                ranges.append((int(rm.group(1)), int(rm.group(2))))
    def exists(t):
        if t in by_id:
            return True
        return any(t[1] == 0 and a <= t[0] <= b for a, b in ranges)
    stats[(f"sections", code)] = len(sections)
    for s in sections:
        src = fmt(s["id"])
        for pi, para in enumerate(s["paras"], 1):
            items = [n2i(t) for t in ITEM_RE.findall(para)]
            if items:
                for a, b in zip(items, items[1:]):
                    if b == a:
                        findings.append((code, "item_dup_para", "reading", src, "", f"para {pi} item {b} repeated seq={items[:10]}"))
                        break
                    if b != a + 1:
                        findings.append((code, "item_gap_para", "reading", src, "", f"para {pi} item {a}->{b} seq={items[:10]}"))
                        break
            para_ref_matches = list(PARA_REF_RE.finditer(para))
            for m in para_ref_matches:
                stats[("para_refs", code)] += 1
                if external_nearby(para, m.start(), m.end(), external_names):
                    stats[("para_refs_external", code)] += 1
                    continue
                tgt = target_of(m)
                pno = 1 if m.group(4) == "แรก" else n2i(m.group(4))
                if pno is None:
                    stats[("para_refs_unparsed", code)] += 1
                    continue
                if not exists(tgt):
                    findings.append((code, "para_ref_unknown_section", "mechanical", src, fmt(tgt), f"para {pi} cites วรรค{pno}"))
                elif tgt in by_id and pno > len(by_id[tgt]["paras"]):
                    findings.append((code, "para_ref_dangling", "mechanical", src, fmt(tgt),
                                     f"cites para {pno}, target has {len(by_id[tgt]['paras'])} paras (in para {pi})"))
            # self/other paragraph references: วรรค N without มาตรา prefix in phrase.
            # Attribution: list continuation (มาตรา X วรรคa และวรรคb) inherits X
            # (chained); forward form วรรคNของมาตรา X targets X; otherwise own section.
            spans = [m.span() for m in para_ref_matches]
            chain = [(pm.end(), target_of(pm), pm.start()) for pm in para_ref_matches]
            for m in re.finditer(r"วรรค(?:ที่)?\s*(" + PARA_NUM + ")", para):
                if any(a <= m.start() < b for a, b in spans):
                    continue
                stats[("self_para_refs", code)] += 1
                pno = 1 if m.group(1) == "แรก" else n2i(m.group(1))
                if pno is None:
                    stats[("self_para_refs_unparsed", code)] += 1
                    continue
                tgt = s["id"]
                ext = False
                fm = re.search(r"ของมาตรา\s*([๐-๙0-9]+)(?:\s*/\s*([๐-๙0-9]+)|\s*(ทวิ|ตรี))?", para[m.end():m.end() + 30])
                if fm:
                    tgt = target_of(fm)
                    ext = external_nearby(para, m.start(), m.end() + fm.end(), external_names)
                else:
                    for cend, ctgt, cstart in list(chain):
                        if cend <= m.start():
                            gap = para[cend:m.start()]
                            if re.fullmatch(r"[\s,]*((?:และ|กับ)\s*)?", gap):
                                tgt = ctgt
                                ext = external_nearby(para, cstart, m.end(), external_names)
                                chain.append((m.end(), tgt, cstart))
                                break
                if ext:
                    stats[("self_para_refs_external", code)] += 1
                    continue
                if not exists(tgt):
                    findings.append((code, "para_ref_unknown_section", "mechanical", src, fmt(tgt), f"cites วรรค{pno} (in para {pi})"))
                elif tgt in by_id and pno > len(by_id[tgt]["paras"]):
                    findings.append((code, "para_ref_dangling", "mechanical", src, fmt(tgt),
                                     f"cites para {pno}, target has {len(by_id[tgt]['paras'])} paras (in para {pi})"))
            for m in REF_RE.finditer(para):
                stats[("section_refs", code)] += 1
                if external_nearby(para, m.start(), m.end(), external_names):
                    stats[("section_refs_external", code)] += 1
                    continue
                tgt = target_of(m)
                if not exists(tgt):
                    findings.append((code, "section_ref_dangling", "mechanical", src, fmt(tgt), f"in para {pi}"))
    return ranges

def main() -> int:
    findings, stats = [], collections.Counter()
    for path, code, external in CORPORA:
        ranges = lint_corpus(path, code, external, findings, stats)
        print(f"{code}: ranges={ranges}")
    out = ROOT / "results" / "faults-v2.csv"
    out.parent.mkdir(exist_ok=True)
    with out.open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f)
        w.writerow(["code", "kind", "evidence", "source_id", "target_id", "detail"])
        w.writerows(findings)
    for (k, c), v in sorted(stats.items()):
        print(f"stat {c} {k}: {v}")
    counts = collections.Counter((c, k, e) for c, k, e, *_ in findings)
    for (c, k, e), n in sorted(counts.items()):
        print(f"{c} {k} [{e}]: {n}")
    print(f"total findings={len(findings)} -> results/faults-v2.csv")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())