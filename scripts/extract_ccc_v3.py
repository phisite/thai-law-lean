#!/usr/bin/env python3
"""Corpus v3 extractor: official Krisdika SPA text -> canonical frozen corpus.

Input : sources/krisdika-ccc-dom.jsonl -- DOM paragraph capture
        ({s: style, t: text} per <p> in the SPA doc viewer), captured
        2026-12-12 via a real browser. Center-styled paragraphs are the
        SPA's headings (บรรพ/ลักษณะ/หมวด/ส่วน + in-section subheadings)
        and are excluded, matching the mirror extractor's h-tag exclusion.
Output: sources/ccc-full-frozen-v3.txt   all CCC sections, real paragraphs
        sources/ccc-book1-frozen-v3.txt  Book I span (plain 1-193 + 193/1-35)
        sources/ccc-v3-diff.md           diffs vs v1 (2021 CSV) and v2 (mirror)

Segmentation: body paragraphs only; a paragraph starting with a มาตรา
header starts a section, others append to the current section. Footnote
markers [123] (SPA annotation refs) are stripped. Parsing stops at the
first duplicate header id (the SPA appends enactment acts, restarting
มาตรา numbering, after §1755) or at an enactment-act title after §1755.
"""
import csv
import collections
import hashlib
import json
import pathlib
import re
import unicodedata

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOM = ROOT / "sources" / "krisdika-ccc-dom.jsonl"
THAI_DIGITS = {chr(0x0E50 + i): str(i) for i in range(10)}
HEADER_RE = re.compile(r"^มาตรา\s*([๐-๙]+)(?:\s*/\s*([๐-๙]+)|\s*(ทวิ|ตรี))?\s+(.*)$", re.S)
WORD_SUB = {"ทวิ": 2, "ตรี": 3}
CENTER_RE = re.compile(r"text-align:\s*center")

def thai_to_int(tok):
    n = 0
    for ch in tok:
        n = n * 10 + int(THAI_DIGITS[ch])
    return n

def normalize(s):
    s = unicodedata.normalize("NFC", "".join(THAI_DIGITS.get(ch, ch) for ch in s)).strip()
    s = re.sub(r"\[\d+\]", "", s)
    s = re.sub(r"^(?:มาตรา|มาตร)\s*\d+(?:\s*/\s*\d+)?\s*", "", s)
    return re.sub(r"\s+", " ", s).strip()

def cosmetic_key(s):
    # spacing-only differences (Thai phrase-boundary spacing varies by source),
    # footnote markers, commas, and tone/vowel mark-order variants (same glyphs)
    s = re.sub(r"\[\d+\]", "", s).replace(",", "")
    s = unicodedata.normalize("NFC", s)
    for _ in range(2):
        s = re.sub(r"([\u0e48-\u0e4b])([\u0e31\u0e35\u0e36])", r"\2\1", s)
    return re.sub(r"\s+", "", s)

def first_diff(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return min(len(a), len(b))

def load_body_paras():
    paras = []
    for line in DOM.read_text(encoding="utf-8").split("\n"):
        if not line.strip():
            continue
        e = json.loads(line)
        if CENTER_RE.search(e.get("s", "")):
            continue
        text = re.sub(r"\[\d+\]", "", e["t"]).replace("\t", " ").replace("\n", "").strip()
        if text:
            paras.append(text)
    return paras

def parse_body(paras):
    sections, cur, seen = [], None, set()
    for block in paras:
        m = HEADER_RE.match(block)
        if m:
            sub = thai_to_int(m.group(2)) if m.group(2) else WORD_SUB.get(m.group(3), 0)
            sid = (thai_to_int(m.group(1)), sub)
            if sid in seen:
                break  # enactment acts restart มาตรา numbering after §1755
            seen.add(sid)
            cur = (sid[0], sid[1], [block])
            sections.append(cur)
        elif cur is not None:
            if cur[0] == 1755 and cur[1] == 0 and block.startswith("พระราชบัญญัติ"):
                break
            cur[2].append(block)
    return sections

def render(entries, book):
    lines = [f"@book {book}"]
    for base, sub, paras in entries:
        lines.append(f"@s {base} {sub}")
        for i, p in enumerate(paras, 1):
            lines.append(f"@p {i} {p}")
    return "\n".join(lines) + "\n"

def diff_maps(map_a, map_b):
    only_a = sorted(set(map_a) - set(map_b))
    only_b = sorted(set(map_b) - set(map_a))
    diffs = []
    for pid in sorted(set(map_a) & set(map_b)):
        a, b = map_a[pid], map_b[pid]
        if a == b:
            continue
        cls = "cosmetic" if cosmetic_key(a) == cosmetic_key(b) else "substantive"
        i = first_diff(a, b)
        diffs.append((pid, cls, i, a[max(0, i - 30):i + 70], b[max(0, i - 30):i + 70]))
    return only_a, only_b, diffs

def load_v1_multi():
    out = {}
    with (ROOT / "sources" / "civil-and-commercial-datasets.csv").open(encoding="utf-8-sig", newline="") as f:
        for r in csv.DictReader(f):
            mm = re.fullmatch(r"(\d+)(?:/(\d+))?", r["article"].strip())
            if mm:
                out.setdefault((int(mm.group(1)), int(mm.group(2) or 0)), []).append((r["text"] or "").strip())
    return {k: normalize(v[0]) for k, v in out.items()}

def load_canonical(path):
    secs, cur = {}, None
    for line in path.read_text(encoding="utf-8").split("\n"):
        if line.startswith("@s "):
            _, b, s = line.split(); cur = (int(b), int(s)); secs[cur] = []
        elif line.startswith("@p ") and cur is not None:
            secs[cur].append(line[4:])
    return {k: " ".join(normalize(p) for p in ps) for k, ps in secs.items()}

def main() -> int:
    sha = hashlib.sha256(DOM.read_bytes()).hexdigest()
    paras = load_body_paras()
    sections = parse_body(paras)
    ids = [(b, s) for b, s, _ in sections]
    dup = sorted({x for x in ids if ids.count(x) > 1})
    book1 = [e for e in sections if (e[1] == 0 and 1 <= e[0] <= 193) or (e[0] == 193 and e[1] >= 1)]
    (ROOT / "sources" / "ccc-full-frozen-v3.txt").write_bytes(render(sections, "ccc-full-v3").encode("utf-8"))
    (ROOT / "sources" / "ccc-book1-frozen-v3.txt").write_bytes(render(book1, "ccc-book1-v3").encode("utf-8"))

    def nat_list(s):
        nums = [str(ord(ch)) for ch in s]
        chunks = [",".join(nums[i:i + 16]) for i in range(0, len(nums), 16)]
        return "[\n" + ",\n".join(chunks) + "\n]" if chunks else "[]"

    lb = []
    lb.append("-- GENERATED by scripts/extract_ccc_v3.py from sources/ccc-book1-frozen-v3.txt -- do not edit by hand.")
    lb.append("-- Parser agreement for CCC Book I span (plain 1-193 + inserted 193/1-193/35),")
    lb.append("-- real paragraph shape from official corpus v3. One decide theorem per section.")
    lb.append("import ThaiLaw.Basic")
    lb.append("import ThaiLaw.Parse")
    lb.append("")
    lb.append("set_option maxRecDepth 16384")
    lb.append("set_option maxHeartbeats 800000")
    lb.append("")
    lb.append("namespace Book1Data")
    lb.append("")
    for base, sub, paras in book1:
        nm = f"{base}" if sub == 0 else f"{base}_{sub}"
        snippet = f"@s {base} {sub}\n" + "".join(f"@p {i} {pt}\n" for i, pt in enumerate(paras, 1))
        paras_lean = ", ".join(f"⟨{i}, {nat_list(pt)}⟩" for i, pt in enumerate(paras, 1))
        lb.append(f"def raw_{nm} : Text := {nat_list(snippet)}")
        lb.append(f"def exp_{nm} : Section := ⟨⟨{base}, {sub}⟩, [{paras_lean}], []⟩")
        lb.append(f"theorem agree_{nm} : Parse.parse raw_{nm} = [exp_{nm}] := by decide")
        lb.append("")
    lb.append("end Book1Data")
    lb.append("")
    (ROOT / "ThaiLaw" / "CccBook1Data.lean").write_bytes("\n".join(lb).encode("utf-8"))

    v3map = {}
    for b, s, ps in sections:
        v3map.setdefault((b, s), " ".join(normalize(p) for p in ps))
    v1map = load_v1_multi()
    v2map = load_canonical(ROOT / "sources" / "ccc-full-frozen-v2.txt")
    o1, o3, d1 = diff_maps(v1map, v3map)
    o2, o3b, d2 = diff_maps(v2map, v3map)
    def counts(diffs):
        c = collections.Counter(cls for _, cls, *_ in diffs)
        return c.get("cosmetic", 0), c.get("substantive", 0)
    c1, s1 = counts(d1); c2, s2 = counts(d2)

    report = [
        "# CCC corpus v3 (official Krisdika text) — diffs vs v1 (2021 CSV) and v2 (mirror)",
        "",
        f"- DOM capture: `sources/krisdika-ccc-dom.jsonl` (SHA-256 `{sha}`), Krisdika SPA doc `Qko1NGNVa1FhMG9hTTNGcU9sTGxydz09`, captured 2026-12-12 via real browser (`.preview-html p` elements; center-styled headings excluded).",
        f"- v3 sections: {len(sections)}; unique ids: {len(set(ids))}; duplicates: {dup}",
        f"- Book I span sections: {len(book1)}",
        f"- Multi-paragraph sections: {sum(1 for _, _, ps in sections if len(ps) > 1)}",
        "",
        "## v3 vs v1 (2021 CSV)",
        f"- Ids only in v1: {o1}",
        f"- Ids only in v3: {o3}",
        f"- Differing sections: {len(d1)} (cosmetic={c1}, substantive={s1})",
        "- cosmetic = equal after removing commas, footnote markers, all whitespace, and Thai tone/vowel mark-order variants.",
        "",
        "## v3 vs v2 (matralaw mirror)",
        f"- Ids only in v2: {o2}",
        f"- Ids only in v3: {o3b}",
        f"- Differing sections: {len(d2)} (cosmetic={c2}, substantive={s2})",
        "",
    ]
    for pid, cls, i, a, b in sorted(d1, key=lambda d: d[1] != "substantive")[:60]:
        report.append(f"## §{pid[0]}/{pid[1]} [{cls}] vs v1 (char {i})")
        report.append(f"- v1: …{a}…")
        report.append(f"- v3: …{b}…")
        report.append("")
    (ROOT / "sources" / "ccc-v3-diff.md").write_bytes(("\n".join(report) + "\n").encode("utf-8"))

    print(f"v3 sections={len(sections)} unique={len(set(ids))} dup={dup} book1={len(book1)}")
    print(f"vs v1: only_v1={len(o1)} only_v3={len(o3)} diffs={len(d1)} (cosmetic={c1}, substantive={s1})")
    print(f"vs v2: only_v2={len(o2)} only_v3={len(o3b)} diffs={len(d2)} (cosmetic={c2}, substantive={s2})")
    ok = not dup and (1755, 0) in v3map and all((n, 0) in v3map for n in range(1, 194))
    return 0 if ok else 1

if __name__ == "__main__":
    raise SystemExit(main())