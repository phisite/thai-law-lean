#!/usr/bin/env python3
"""Phase 1 fault linter over the frozen CCC + Penal Code CSV snapshots.

Checks (evidence tiers mirror lean-us-law: mechanical = decidable from text+ids,
reading = candidate needing human/LLM confirmation of legal significance):

  mechanical:
    header_mismatch  section header numeral != row id (incl. ทวิ/ตรี word forms:
                     มาตรา ๒๗๗ ทวิ is id 277/2 in the dataset convention)
    header_missing   no parseable มาตรา header at text start (e.g. typo มาตร)
    duplicate_id     same section id twice in one code
    dangling_ref     มาตรา X referenced, X not in the target code's id set
                     (cross-code when another code is named nearby)
    cancelled_ref    referenced section is flagged is-cancelled (CCC only;
                     the Penal snapshot has no is-cancelled column)
  reading (candidates):
    item_gap / item_dup / item_not_from_one
                     inline (๑)(๒)... item markers out of sequence. NOTE: most
                     of these are paragraph-restart artifacts of the flattened
                     CSV text (วรรค breaks are lost) -- treat as low-precision.

Repealed placeholders (มาตรา ๑๒๗๔ - ๑๒๙๗ (ยกเลิก), มาตรา ๑๐๙๖ ทวิ (ยกเลิก))
are classified separately and counted, not reported as faults.

Paragraph (วรรค) granularity is NOT available: the CSVs flatten paragraph
breaks, so -- as in Phase 0 -- each section is one paragraph. See SOURCES.md.

Output: results/faults.csv  (code,kind,evidence,source_id,target_id,detail)
Exit 0 (findings are expected output; the Lean theorems generated from the
mechanical findings are the proof gate, see scripts/gen_faults.py).
"""
import csv
import collections
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
CODES = {
    "ccc": ("sources/civil-and-commercial-datasets.csv", "ประมวลกฎหมายแพ่งและพาณิชย์"),
    "penal": ("sources/criminal-datasets.csv", "ประมวลกฎหมายอาญา"),
}
EXTERNAL_CODE_NAMES = [
    "ประมวลกฎหมายวิธีพิจารณาความแพ่ง",
    "ประมวลกฎหมายวิธีพิจารณาความอาญา",
    "รัฐธรรมนูญ",
]
THAI_DIGITS = {chr(0x0E50 + i): i for i in range(10)}
WORD_SUB = {"ทวิ": 2, "ตรี": 3}  # dataset convention: 277 ทวิ <-> id 277/2

def num_to_int(tok: str) -> int:
    n = 0
    for ch in tok:
        n = n * 10 + (THAI_DIGITS[ch] if ch in THAI_DIGITS else int(ch))
    return n

def parse_id(article_id: str):
    m = re.fullmatch(r"(\d+)(?:/(\d+))?", article_id.strip())
    return (int(m.group(1)), int(m.group(2) or 0)) if m else None

REF_RE = re.compile(r"มาตรา\s*([๐-๙0-9]+)(?:\s*/\s*([๐-๙0-9]+)|\s*(ทวิ|ตรี))?")
ITEM_RE = re.compile(r"\(([๐-๙0-9]+)\)")
HEADER_RE = re.compile(r"^มาตรา\s*([๐-๙0-9]+)(?:\s*/\s*([๐-๙0-9]+)|\s*(ทวิ|ตรี))?(?:\s*-\s*([๐-๙0-9]+))?\s")
HEADER_PREFIX_RE = re.compile(r"^มาตรา\s")

def fmt_id(t):
    return f"{t[0]}/{t[1]}" if t[1] else str(t[0])

def load_codes():
    corpora = {}
    for key, (rel, name) in CODES.items():
        with (ROOT / rel).open(encoding="utf-8-sig", newline="") as f:
            rows = list(csv.DictReader(f))
        secs, order, non_numeric = {}, [], 0
        for r in rows:
            pid = parse_id(r["article"])
            if pid is None:
                non_numeric += 1
                continue
            secs.setdefault(pid, []).append(((r["text"] or "").strip(),
                                              ((r.get("is-cancelled") or "").strip() == "true")))
            order.append(pid)
        corpora[key] = {"name": name, "secs": secs, "order": order,
                        "non_numeric": non_numeric, "raw_rows": len(rows),
                        "has_cancelled_col": "is-cancelled" in rows[0]}
    return corpora

def classify_window(window, own_code, corpora):
    """('same', own) | ('cross', code) | ('external', None) by codes named nearby."""
    for key, corp in corpora.items():
        if key != own_code and corp["name"] in window:
            return "cross", key
    if any(n in window for n in EXTERNAL_CODE_NAMES):
        return "external", None
    return "same", own_code

def main() -> int:
    corpora = load_codes()
    findings = []
    stats = collections.Counter()

    for code, corp in corpora.items():
        secs = corp["secs"]
        for pid, entries in secs.items():
            if len(entries) > 1:
                findings.append((code, "duplicate_id", "mechanical", fmt_id(pid), "", f"{len(entries)} rows"))
            for text, cancelled in entries:
                # --- header ---
                hm = HEADER_RE.match(text)
                repealed = "(ยกเลิก)" in text[:60]
                if not hm:
                    kind = "header_missing" if not HEADER_PREFIX_RE.match(text) else "header_malformed"
                    findings.append((code, kind, "mechanical", fmt_id(pid), "", text[:50]))
                else:
                    hb = num_to_int(hm.group(1))
                    if hm.group(2):
                        hs = num_to_int(hm.group(2))
                    elif hm.group(3):
                        hs = WORD_SUB[hm.group(3)]
                    else:
                        hs = 0
                    if hm.group(4):  # range header, e.g. ๑๒๗๔ - ๑๒๙๗ (ยกเลิก)
                        he = num_to_int(hm.group(4))
                        if repealed and hb <= pid[0] <= he:
                            stats[("repealed_placeholder", code)] += 1
                            continue
                        findings.append((code, "header_mismatch", "mechanical", fmt_id(pid), fmt_id((hb, hs)), text[:60]))
                    elif repealed and pid[1] and (hb, hs) == pid:
                        stats[("repealed_placeholder", code)] += 1
                        continue
                    elif (hb, hs) != pid:
                        findings.append((code, "header_mismatch", "mechanical", fmt_id(pid), fmt_id((hb, hs)), text[:60]))
                # --- items (reading tier) ---
                items = [num_to_int(t) for t in ITEM_RE.findall(text)]
                if items:
                    if items[0] != 1:
                        findings.append((code, "item_not_from_one", "reading", fmt_id(pid), "", f"first=({items[0]}) seq={items[:8]}"))
                    for a, b in zip(items, items[1:]):
                        if b == a:
                            findings.append((code, "item_dup", "reading", fmt_id(pid), "", f"item {b} repeated seq={items[:10]}"))
                            break
                        if b != a + 1:
                            findings.append((code, "item_gap", "reading", fmt_id(pid), "", f"item {a}->{b} seq={items[:10]}"))
                            break
                # --- refs ---
                hm2 = HEADER_RE.match(text)
                body = text[hm2.end():] if hm2 else text
                for m in REF_RE.finditer(body):
                    stats[("refs_total", code)] += 1
                    target = (num_to_int(m.group(1)),
                              num_to_int(m.group(2)) if m.group(2) else WORD_SUB.get(m.group(3), 0))
                    window = body[max(0, m.start() - 50): m.end() + 40]
                    cls, target_code = classify_window(window, code, corpora)
                    if cls == "external":
                        stats[("refs_external_skipped", code)] += 1
                        continue
                    stats[(f"refs_{cls}", code)] += 1
                    tcorp = corpora[target_code]
                    if target not in tcorp["secs"]:
                        findings.append((code, "dangling_ref", "mechanical", fmt_id(pid), fmt_id(target),
                                         f"target={target_code} ctx=...{body[max(0,m.start()-25):m.end()+15]}..."))
                    elif any(c for _, c in tcorp["secs"][target]):
                        findings.append((code, "cancelled_ref", "mechanical", fmt_id(pid), fmt_id(target),
                                         f"target={target_code} is-cancelled"))

    out = ROOT / "results" / "faults.csv"
    out.parent.mkdir(exist_ok=True)
    with out.open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f)
        w.writerow(["code", "kind", "evidence", "source_id", "target_id", "detail"])
        w.writerows(findings)

    for code, corp in corpora.items():
        print(f"{code}: rows={corp['raw_rows']} numeric_sections={len(corp['secs'])} non_numeric_rows(skipped)={corp['non_numeric']} has_is_cancelled={corp['has_cancelled_col']}")
    counts = collections.Counter((c, k, e) for c, k, e, *_ in findings)
    for (c, k, e), n in sorted(counts.items()):
        print(f"{c} {k} [{e}]: {n}")
    for (k, c), n in sorted(stats.items()):
        print(f"stat {c} {k}: {n}")
    print(f"total findings={len(findings)} -> results/faults.csv")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())