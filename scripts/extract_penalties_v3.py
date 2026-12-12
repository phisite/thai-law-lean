#!/usr/bin/env python3
"""Penal Code corpus v3 extractor: official Krisdika DOM capture -> canonical.

Input : sources/krisdika-penal-dom.jsonl ({s,t} per .preview-html <p>,
        Krisdika doc K2dTMURyaDllOXJVWVZqZGJLK09pdz09, captured 2026-12-12
        via real browser; center-styled headings excluded).
Output: sources/penal-frozen-v3.txt   canonical Penal Code (sections/paragraphs)
        sources/penal-v3-diff.md      diff vs the 2021 CSV snapshot

Segmentation mirrors extract_ccc_v3.py (shared helpers imported from it):
footnote markers stripped, duplicate-header stop rule (enactment acts
restart มาตรา numbering after §398), §398 act-title stop.
"""
import csv
import collections
import hashlib
import importlib.util
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("extract_ccc_v3", ROOT / "scripts" / "extract_ccc_v3.py")
ccc3 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ccc3)
DOM = ROOT / "sources" / "krisdika-penal-dom.jsonl"

def load_body_paras():
    paras = []
    for line in DOM.read_text(encoding="utf-8").split("\n"):
        if not line.strip():
            continue
        e = json.loads(line)
        if ccc3.CENTER_RE.search(e.get("s", "")):
            continue
        text = re.sub(r"\[\d+\]", "", e["t"]).replace("\t", " ").replace("\n", "").strip()
        if text:
            paras.append(text)
    return paras

def parse_body(paras):
    # Penal SPA layout: enactment act (§§1-8) + table of contents first,
    # then the code (§1 again), then enactment acts (§1 again) after §398.
    # Slice from the second §1 to the next §1 restart; assert unique inside.
    all_sections, cur = [], None
    for block in paras:
        m = ccc3.HEADER_RE.match(block)
        if m:
            sub = ccc3.thai_to_int(m.group(2)) if m.group(2) else ccc3.WORD_SUB.get(m.group(3), 0)
            cur = (ccc3.thai_to_int(m.group(1)), sub, [block])
            all_sections.append(cur)
        elif cur is not None:
            cur[2].append(block)
    starts = [i for i, e in enumerate(all_sections) if (e[0], e[1]) == (1, 0)]
    if len(starts) < 2:
        return all_sections
    start = starts[1]
    # code ends at the FIRST §398 (amendment acts, incl. a §398 record, follow it)
    i398 = next((i for i in range(start, len(all_sections)) if (all_sections[i][0], all_sections[i][1]) == (398, 0)), None)
    if i398 is None:
        return all_sections[start:]
    return all_sections[start:i398 + 1]

def main() -> int:
    sha = hashlib.sha256(DOM.read_bytes()).hexdigest()
    sections = parse_body(load_body_paras())
    ids = [(b, s) for b, s, _ in sections]
    dup = sorted({x for x in ids if ids.count(x) > 1})
    (ROOT / "sources" / "penal-frozen-v3.txt").write_bytes(ccc3.render(sections, "penal-v3").encode("utf-8"))

    v3map = {}
    for b, s, ps in sections:
        v3map.setdefault((b, s), " ".join(ccc3.normalize(p) for p in ps))
    v1multi = {}
    with (ROOT / "sources" / "criminal-datasets.csv").open(encoding="utf-8-sig", newline="") as f:
        for r in csv.DictReader(f):
            mm = re.fullmatch(r"(\d+)(?:/(\d+))?", r["article"].strip())
            if mm:
                v1multi.setdefault((int(mm.group(1)), int(mm.group(2) or 0)), []).append((r["text"] or "").strip())
    v1sets = {k: {ccc3.normalize(t) for t in v} for k, v in v1multi.items()}
    only_v1 = sorted(set(v1sets) - set(v3map))
    only_v3 = sorted(set(v3map) - set(v1sets))
    diffs = []
    for pid in sorted(set(v1sets) & set(v3map)):
        if v3map[pid] in v1sets[pid]:
            continue
        a = ccc3.normalize(v1multi[pid][0]); b = v3map[pid]
        cls = "cosmetic" if ccc3.cosmetic_key(a) == ccc3.cosmetic_key(b) else "substantive"
        i = ccc3.first_diff(a, b)
        diffs.append((pid, cls, i, a[max(0, i - 30):i + 70], b[max(0, i - 30):i + 70]))
    counts = collections.Counter(cls for _, cls, *_ in diffs)

    report = [
        "# Penal Code corpus v3 (official Krisdika text) — diff vs 2021 CSV snapshot",
        "",
        f"- DOM capture: `sources/krisdika-penal-dom.jsonl` (SHA-256 `{sha}`), Krisdika SPA doc `K2dTMURyaDllOXJVWVZqZGJLK09pdz09`, captured 2026-12-12 via real browser.",
        f"- v3 sections: {len(sections)}; unique ids: {len(set(ids))}; duplicates: {dup}",
        f"- Multi-paragraph sections: {sum(1 for _, _, ps in sections if len(ps) > 1)}",
        f"- Ids only in v1 (2021 CSV): {only_v1}",
        f"- Ids only in v3 (official): {only_v3}",
        f"- Differing sections: {len(diffs)} (cosmetic={counts.get('cosmetic',0)}, substantive={counts.get('substantive',0)})",
        "- cosmetic = equal after removing commas, footnote markers, all whitespace, and Thai tone/vowel mark-order variants.",
        "",
    ]
    for pid, cls, i, a, b in sorted(diffs, key=lambda d: d[1] != "substantive")[:60]:
        report.append(f"## §{pid[0]}/{pid[1]} [{cls}] (char {i})")
        report.append(f"- v1: …{a}…")
        report.append(f"- v3: …{b}…")
        report.append("")
    (ROOT / "sources" / "penal-v3-diff.md").write_bytes(("\n".join(report) + "\n").encode("utf-8"))

    print(f"penal v3 sections={len(sections)} unique={len(set(ids))} dup={dup}")
    print(f"only_v1={only_v1} only_v3={only_v3}")
    print(f"diffs={len(diffs)} cosmetic={counts.get('cosmetic',0)} substantive={counts.get('substantive',0)}")
    print(f"substantive_ids={[f'{a}/{b}' if b else str(a) for a,b,*_ in diffs if _ and _[0]=='substantive'][:40]}")
    ok = not dup and (398, 0) in v3map and all((n, 0) in v3map for n in range(1, 399))
    return 0 if ok else 1

if __name__ == "__main__":
    raise SystemExit(main())