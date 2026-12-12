#!/usr/bin/env python3
"""Corpus v2 extractor: CCC Book I with paragraph (วรรค) structure recovered
from the matralaw.com mirror of the Civil and Commercial Code.

Source HTML: sources/matralaw-ccc.html (vendored snapshot, retrieved
2026-12-12, SHA-256 in sources/SOURCES.md) -- a non-official mirror whose
paragraphs are separate <p> elements. If missing, re-fetched from the URL.

Outputs:
  sources/ccc-book1-frozen-v2.txt  canonical format, one @p per paragraph
  sources/ccc-book1-v2-diff.md     diff report vs the 2021 CSV snapshot (v1)

v1 (CSV) flattened paragraph breaks; v2 preserves them. Text itself is the
statute text (official text, public domain); the mirror is NOT authoritative
-- discrepancies against v1 are reported, not silently adopted.
"""
import csv
import hashlib
import pathlib
import re
import sys
import urllib.request
from html.parser import HTMLParser

ROOT = pathlib.Path(__file__).resolve().parent.parent
HTML_PATH = ROOT / "sources" / "matralaw-ccc.html"
URL = ("https://www.matralaw.com/law/"
       "%E0%B8%9B%E0%B8%A3%E0%B8%B0%E0%B8%A1%E0%B8%A7%E0%B8%A5"
       "%E0%B8%81%E0%B8%8E%E0%B8%AB%E0%B8%A1%E0%B8%B2%E0%B8%A2"
       "%E0%B9%81%E0%B8%9E%E0%B9%88%E0%B8%87%E0%B9%81%E0%B8%A5"
       "%E0%B8%B0%E0%B8%9E%E0%B8%B2%E0%B8%93%E0%B8%B4%E0%B8%8A"
       "%E0%B8%A2%E0%B9%8C")
THAI_DIGITS = {chr(0x0E50 + i): str(i) for i in range(10)}

class Collector(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.events = []  # ('h', level, text) | ('p', text)
        self._tag = None
        self._level = 0
        self._buf = []

    def handle_starttag(self, tag, attrs):
        if tag in ("p", "h1", "h2", "h3", "h4", "h5", "h6"):
            self._tag = tag
            self._level = int(tag[1]) if tag.startswith("h") else 0
            self._buf = []
        elif tag == "br" and self._tag:
            self._buf.append(" ")

    def handle_endtag(self, tag):
        if self._tag and tag == self._tag:
            text = re.sub(r"\s+", " ", "".join(self._buf)).strip()
            text = re.sub("[\u200b\ufeff\u2060]", "", text)  # zero-width contaminants (e.g. §86 header)
            if text:
                kind = "h" if tag.startswith("h") else "p"
                self.events.append((kind, self._level, text))
            self._tag = None

    def handle_data(self, data):
        if self._tag:
            self._buf.append(data)

SEC_RE = re.compile(r"^มาตรา\s*(\d+)(?:\s*/\s*(\d+))?\s+(.*)$")

def normalize(s):
    s = "".join(THAI_DIGITS.get(ch, ch) for ch in s)
    s = re.sub(r"^มาตรา\s*\d+(?:\s*/\s*\d+)?\s*", "", s)
    return re.sub(r"\s+", " ", s).strip()

def first_diff(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return min(len(a), len(b))

def main() -> int:
    if not HTML_PATH.exists():
        print(f"fetching {URL}", file=sys.stderr)
        req = urllib.request.Request(URL, headers={"User-Agent": "thai-law-lean/0.1"})
        HTML_PATH.write_bytes(urllib.request.urlopen(req, timeout=120).read())
    html = HTML_PATH.read_text(encoding="utf-8", errors="replace")
    sha = hashlib.sha256(HTML_PATH.read_bytes()).hexdigest()
    c = Collector()
    c.feed(html)

    # --- locate Book I span by บรรพ headings ---
    starts = [i for i, e in enumerate(c.events) if e[0] == "h" and e[2].startswith(("บรรพ 1", "ข้อความเบื้องต้น"))]
    ends = [i for i, e in enumerate(c.events) if e[0] == "h" and e[2].startswith("บรรพ 2")]
    if not starts:
        print("no บรรพ 1 heading found", file=sys.stderr)
        return 1
    s0 = starts[0]
    s1 = ends[0] if ends and ends[0] > s0 else len(c.events)
    events = c.events[s0:s1]
    headings = [(lv, tx) for k, lv, tx in events if k == "h"]

    sections = []  # (base, sub, [paras])
    cur = None
    stray = 0
    for kind, lv, text in events:
        if kind != "p":
            continue
        m = SEC_RE.match(text)
        if m:
            cur = (int(m.group(1)), int(m.group(2) or 0), [text])
            sections.append(cur)
        elif cur is not None:
            cur[2].append(text)
        else:
            stray += 1
    plain = [b for b, s, _ in sections if s == 0]
    missing = [n for n in range(1, 194) if n not in plain]
    dup = [b for b in set(plain) if plain.count(b) > 1]
    extra = [(b, s) for b, s, _ in sections if s != 0 or not (1 <= b <= 193)]
    multi = [(b, len(ps)) for b, s, ps in sections if len(ps) > 1]

    lines = ["@book ccc-book1-v2"]
    for base, sub, paras in sections:
        lines.append(f"@s {base} {sub}")
        for i, ptext in enumerate(paras, 1):
            lines.append(f"@p {i} {ptext}")
    (ROOT / "sources" / "ccc-book1-frozen-v2.txt").write_bytes(("\n".join(lines) + "\n").encode("utf-8"))

    # --- diff vs v1 CSV snapshot ---
    with (ROOT / "sources" / "civil-and-commercial-datasets.csv").open(encoding="utf-8-sig", newline="") as f:
        v1 = {int(r["article"]): (r["text"] or "").strip() for r in csv.DictReader(f) if r["article"].strip().isdigit()}
    v2map = {(b, s): " ".join(normalize(p) for p in ps) for b, s, ps in sections if s == 0}
    diffs = []
    for n in range(1, 194):
        if n not in v2map:
            continue
        a, b = normalize(v1.get(n, "")), v2map[n]
        if a != b:
            i = first_diff(a, b)
            diffs.append((n, i, a[max(0, i - 30):i + 70], b[max(0, i - 30):i + 70]))

    report = [
        "# CCC Book I corpus v2 (paragraphs recovered) — diff vs 2021 CSV snapshot (v1)",
        "",
        f"- Source: matralaw.com mirror, vendored `sources/matralaw-ccc.html` "
        f"(SHA-256 `{sha}`, retrieved 2026-12-12). Non-official mirror; statute text is official text.",
        f"- Book span headings found: {len(headings)}; stray paragraphs before §1: {stray}",
        f"- v2 sections in Book I span: {len(sections)} (plain 1–193 present: {len([1 for n in range(1,194) if n in plain])}/193; missing: {missing}; duplicate plain ids: {dup})",
        f"- Non-plain/out-of-range sections in span: {extra}",
        f"- Multi-paragraph sections: {len(multi)} of {len(sections)}; distribution: "
        + ", ".join(f"{k} paras×{v}" for k, v in sorted({c: sum(1 for _, cc in multi if cc == c) for _, c in multi}.items())),
        f"- Sections differing from v1 after normalization (Thai→Arabic digits, header stripped, whitespace collapsed): {len(diffs)} of 193",
        "",
    ]
    for n, i, a, b in diffs:
        report.append(f"## §{n} (first diff at char {i})")
        report.append(f"- v1 (2021 CSV): …{a}…")
        report.append(f"- v2 (mirror):   …{b}…")
        report.append("")
    (ROOT / "sources" / "ccc-book1-v2-diff.md").write_bytes(("\n".join(report) + "\n").encode("utf-8"))

    print(f"v2 sections={len(sections)} plain193missing={missing} dup={dup} extra={extra}")
    print(f"multi-paragraph sections={len(multi)} max_paras={max((c for _, c in multi), default=1)}")
    print(f"diffs vs v1: {len(diffs)} sections {[n for n, *_ in diffs]}")
    return 0 if not missing and not dup else 1

if __name__ == "__main__":
    raise SystemExit(main())