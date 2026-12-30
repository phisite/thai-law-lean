#!/usr/bin/env python3
"""MCP drift check — compare our frozen official v3 corpora with the live
PlaToken thai-law MCP (https://owner-law.platoken-ai.com/mcp).

Evidence gate before a release, NOT part of the deterministic pipeline:
it never writes to sources/ or ThaiLaw/ — it only reports
(results/mcp-drift-<date>.md/.json). A mismatch means: re-capture from the
official Krisdika page and rerun the deterministic pipeline; the MCP is the
alert, the official capture is the fix.

Auth: OAuth 2.1 (authorization code + PKCE S256) at login.platoken-ai.com.
  python scripts/check_mcp_drift.py --email you@example.com   # sends a 6-digit code
  python scripts/check_mcp_drift.py --code 123456            # completes login + runs the check
  python scripts/check_mcp_drift.py                          # reuses the cached refresh token
Tokens are kept OUTSIDE the repo (~/.config/platoken/token.json).

Scope (default): every section of sources/ccc-book1-frozen-v3.txt (228) plus
the sections embedded by ThaiLaw/PenalBook1Data.lean (8). --penal-all checks
the full Penal v3 corpus (448 section entries) instead of just the pilot.
"""
import argparse
import base64
import difflib
import hashlib
import html as html_mod
import json
import re
import secrets
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LOGIN = "https://login.platoken-ai.com"
MCP_URL = "https://owner-law.platoken-ai.com/mcp"
REDIRECT = "http://127.0.0.1:8765/cb"
SCOPE = "mcp"
STATE_DIR = Path.home() / ".config" / "platoken"
TOKEN_FILE = STATE_DIR / "token.json"
PENDING_FILE = STATE_DIR / "pending.json"
UA = "thai-law-lean-drift-check/1.0"

TITLES = {"ccc": "ประมวลกฎหมายแพ่งและพาณิชย์", "penal": "ประมวลกฎหมายอาญา"}
# law_code of the two consolidated codes in the MCP's th collection (seen in search meta);
# only used as the fallback when search ranks a section out of its top-k.
LAW_CODES = {"ccc": "ป0003-1D-0002", "penal": "ป0006-1D-0003"}
THAI_DIGITS = str.maketrans("0123456789", "๐๑๒๓๔๕๖๗๘๙")
# VLRS-style byte pins: SHA-256 of the frozen v3 corpora as captured 2026-12-12
# (sources/SOURCES.md). The check refuses to run against different bytes —
# drift in our own files must never masquerade as drift in the MCP database.
PINNED_SHA256 = {
    "sources/ccc-book1-frozen-v3.txt": "30d599a73b3e2c52298baf63cf7b625420e24ef9ad86ff552199f206dd177a38",
    "sources/penal-frozen-v3.txt": "37b0ed331c38b5c62e4c035e86ba6af3b529d4b827a53cb1d28175890b47c087",
    "sources/ccc-full-frozen-v3.txt": "3246d1796f65c32880b84a0cc3ed40409d52a5a5e5881dfb44e5ca79a3a7587a",
}


def verify_corpus_pins():
    """Return {relpath: sha256} for the pinned corpora; abort on any mismatch."""
    out = {}
    for rel, want in PINNED_SHA256.items():
        got = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        if got != want:
            raise SystemExit(f"corpus pin mismatch for {rel}:\n  pinned {want}\n  actual {got}\n"
                             "The frozen corpus on disk is not the pinned capture — re-extract or re-pin deliberately.")
        out[rel] = got
    return out
ITEM_RE = re.compile(r"^\[(\d+)\]\s+(.*?)\s*\|\s*มาตรา\s+([0-9]+(?:/[0-9]+)?)\s*$")
FOOTNOTE_RE = re.compile(r"\[\^\d+\]")


def http(url, *, method="GET", data=None, headers=None, timeout=40):
    req = urllib.request.Request(url, data=data, method=method,
                                 headers={"User-Agent": UA, **(headers or {})})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status, r.headers, r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        return e.code, e.headers, e.read().decode("utf-8", "replace")


def load_json(p):
    try:
        return json.loads(p.read_text(encoding="utf-8"))
    except Exception:
        return {}


def save_json(p, obj):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(obj, ensure_ascii=False, indent=1), encoding="utf-8")


def b64u(raw):
    return base64.urlsafe_b64encode(raw).rstrip(b"=").decode()


# ---------------- OAuth ----------------

def register_client():
    body = {
        "client_name": "thai-law-lean drift check",
        "redirect_uris": [REDIRECT],
        "grant_types": ["authorization_code", "refresh_token"],
        "response_types": ["code"],
        "token_endpoint_auth_method": "none",
        "scope": SCOPE,
    }
    s, _, b = http(LOGIN + "/register", method="POST", data=json.dumps(body).encode(),
                   headers={"Content-Type": "application/json"})
    if s != 201:
        raise SystemExit(f"client registration failed ({s}): {b[:300]}")
    return json.loads(b)["client_id"]


def send_login_code(email):
    cache = load_json(TOKEN_FILE)
    client_id = cache.get("client_id")
    if not client_id:
        client_id = register_client()
        cache["client_id"] = client_id
        save_json(TOKEN_FILE, cache)
    verifier = b64u(secrets.token_bytes(32))
    challenge = b64u(hashlib.sha256(verifier.encode()).digest())
    state = b64u(secrets.token_bytes(9))
    q = urllib.parse.urlencode({
        "response_type": "code", "client_id": client_id, "redirect_uri": REDIRECT,
        "code_challenge": challenge, "code_challenge_method": "S256",
        "scope": SCOPE, "state": state,
    })
    s, h, b = http(f"{LOGIN}/authorize?{q}")
    rid = re.search(r"name=rid value='([^']+)'", b)
    if s != 200 or not rid:
        raise SystemExit(f"authorize failed ({s}): {b[:200]}")
    cookie = "; ".join(c.split(";")[0] for c in (h.get_all("Set-Cookie") or []))
    s2, _, b2 = http(LOGIN + "/login/email", method="POST",
                     data=urllib.parse.urlencode({"rid": rid.group(1), "email": email}).encode(),
                     headers={"Content-Type": "application/x-www-form-urlencoded", "Cookie": cookie})
    if s2 != 200 or "ส่งรหัส" not in b2:
        raise SystemExit(f"login/email failed ({s2}): {re.sub(r'<[^>]+>', ' ', b2)[:240]}")
    save_json(PENDING_FILE, {"client_id": client_id, "verifier": verifier, "state": state,
                             "rid": rid.group(1), "cookie": cookie, "at": time.time()})
    print(f"login code sent to {email}; now run: python scripts/check_mcp_drift.py --code <6 digits>")


def complete_login(code):
    p = load_json(PENDING_FILE)
    if not p.get("rid") or not p.get("verifier"):
        raise SystemExit("no pending login — run --email first")
    if time.time() - p.get("at", 0) > 900:
        raise SystemExit("pending login is older than 15 min — run --email again")
    s, _, b = http(LOGIN + "/login/code", method="POST",
                   data=urllib.parse.urlencode({"rid": p["rid"], "code": code}).encode(),
                   headers={"Content-Type": "application/x-www-form-urlencoded", "Cookie": p["cookie"]})
    m = re.search(r'http-equiv=refresh content="0;url=([^"]+)"', b)
    if s != 200 or not m:
        raise SystemExit(f"login/code failed ({s}): {re.sub(r'<[^>]+>', ' ', b)[:240]}")
    qs = urllib.parse.parse_qs(urllib.parse.urlparse(html_mod.unescape(m.group(1))).query)
    if qs.get("error"):
        raise SystemExit("authorize error: " + qs["error"][0] + " " + (qs.get("error_description") or [""])[0])
    if qs.get("state", [""])[0] != p["state"]:
        raise SystemExit("state mismatch in callback — aborting")
    s2, _, b2 = http(LOGIN + "/token", method="POST",
                     data=urllib.parse.urlencode({
                         "grant_type": "authorization_code", "code": qs["code"][0],
                         "redirect_uri": REDIRECT, "client_id": p["client_id"],
                         "code_verifier": p["verifier"]}).encode(),
                     headers={"Content-Type": "application/x-www-form-urlencoded"})
    if s2 != 200:
        raise SystemExit(f"token exchange failed ({s2}): {b2[:300]}")
    tok = json.loads(b2)
    cache = load_json(TOKEN_FILE)
    cache.update({"client_id": p["client_id"], "access_token": tok["access_token"],
                  "refresh_token": tok.get("refresh_token"),
                  "expires_at": time.time() + tok.get("expires_in", 3600) - 60})
    save_json(TOKEN_FILE, cache)
    PENDING_FILE.unlink(missing_ok=True)
    print("logged in; token cached outside the repo")


def access_token():
    cache = load_json(TOKEN_FILE)
    if cache.get("access_token") and cache.get("expires_at", 0) > time.time() + 30:
        return cache["access_token"]
    if cache.get("refresh_token"):
        s, _, b = http(LOGIN + "/token", method="POST",
                       data=urllib.parse.urlencode({
                           "grant_type": "refresh_token", "refresh_token": cache["refresh_token"],
                           "client_id": cache["client_id"]}).encode(),
                       headers={"Content-Type": "application/x-www-form-urlencoded"})
        if s == 200:
            tok = json.loads(b)
            cache.update({"access_token": tok["access_token"],
                          "refresh_token": tok.get("refresh_token", cache["refresh_token"]),
                          "expires_at": time.time() + tok.get("expires_in", 3600) - 60})
            save_json(TOKEN_FILE, cache)
            return cache["access_token"]
        print(f"refresh failed ({s}): {b[:200]}", file=sys.stderr)
    raise SystemExit("no valid token — run with --email <registered address>, then --code <digits>")


# ---------------- MCP ----------------

def mcp(token, payload):
    s, h, b = http(MCP_URL, method="POST", data=json.dumps(payload).encode(),
                   headers={"Content-Type": "application/json",
                            "Accept": "application/json, text/event-stream",
                            "Authorization": "Bearer " + token})
    if h.get("Content-Type", "").startswith("text/event-stream"):
        msgs = []
        for ln in b.split("\n"):
            if ln.startswith("data:"):
                try:
                    msgs.append(json.loads(ln[5:].strip()))
                except Exception:
                    pass
        out = msgs[-1] if msgs else {}
    else:
        try:
            out = json.loads(b)
        except Exception:
            out = {"_raw": b[:500]}
    if s != 200:
        out.setdefault("_http", s)
    return out


def mcp_search_section(token, query, want_label, want_title):
    res = mcp(token, {"jsonrpc": "2.0", "id": 7, "method": "tools/call",
                      "params": {"name": "search_thai_law",
                                 "arguments": {"query": query, "collection": "th", "k": 1}}})
    if "error" in res:
        return {"status": "error", "note": str(res["error"])[:200]}
    text = ""
    for c in res.get("result", {}).get("content", []):
        if c.get("type") == "text":
            text += c.get("text", "")
    if not text:
        return {"status": "error", "note": "empty tool result"}
    items = parse_items(text)
    hit = pick_item(items, want_label, want_title)
    if hit is None and items:
        # fallback: ask for more results, then pick the right section
        res = mcp(token, {"jsonrpc": "2.0", "id": 8, "method": "tools/call",
                          "params": {"name": "search_thai_law",
                                     "arguments": {"query": query, "collection": "th", "k": 3}}})
        for c in res.get("result", {}).get("content", []):
            if c.get("type") == "text":
                text += c.get("text", "")
        hit = pick_item(parse_items(text), want_label, want_title)
    header = text.split("\n", 1)[0] if text else ""
    if hit is None:
        return {"status": "not_found", "note": "no section มาตรา " + want_label + " in results",
                "mcp_header": header[:200], "raw_len": len(text)}
    return {"status": "ok", "text": " ".join(hit["lines"]), "meta": hit["meta"],
            "source": hit.get("source", ""), "mcp_header": header[:240],
            "items_seen": [(i["title"], i["sec"]) for i in items]}


_DOC_CACHE = {}


def mcp_document_text(token, doc_id):
    """Fetch the full document text in 30k-char character-range chunks (headers stripped)."""
    if doc_id in _DOC_CACHE:
        return _DOC_CACHE[doc_id]
    parts, off, total = [], 0, 0
    while True:
        res = mcp(token, {"jsonrpc": "2.0", "id": 9, "method": "tools/call",
                          "params": {"name": "get_thai_law_document",
                                     "arguments": {"id": doc_id, "collection": "th",
                                                   "offset": off, "max_chars": 30000}}})
        if "error" in res:
            break
        text = "".join(c.get("text", "") for c in res.get("result", {}).get("content", []))
        if not text:
            break
        lines = text.split("\n")
        i = 0
        while i < len(lines) and not lines[i].startswith("---"):
            i += 1
        parts.append("\n".join(lines[i + 1:]) if i < len(lines) else text)
        if not total:
            m = re.search(r"จาก (\d+)", lines[3] if len(lines) > 3 else "")
            total = int(m.group(1)) if m else 0
        off += 30000
        if not total or off >= total:
            break
        time.sleep(0.05)
    out = "".join(parts)
    _DOC_CACHE[doc_id] = out
    return out


def doc_section(token, kind, lab):
    """Extract one section from the full document text; None if the heading is absent."""
    text = mcp_document_text(token, LAW_CODES[kind])
    m = re.search(r"(?m)^มาตรา " + re.escape(lab.translate(THAI_DIGITS)) + r"(?![0-9/])", text)
    if not m:
        return None
    nxt = re.search(r"(?m)^มาตรา ", text[m.end():])
    return text[m.start(): m.end() + nxt.start()] if nxt else text[m.start():]


def parse_items(text):
    items = []
    cur = None
    for ln in text.split("\n"):
        m = ITEM_RE.match(ln)
        if m:
            cur = {"n": int(m.group(1)), "title": m.group(2).strip(), "sec": m.group(3),
                   "meta": "", "lines": [], "source": ""}
            items.append(cur)
            continue
        if cur is None:
            continue
        if ln.startswith("=====") or ln.startswith("ข้อบังคับ") or ln.startswith("ตรวจด้วย AI"):
            cur = None
            continue
        if re.match(r"^\s{2,}", ln):
            st = ln.strip()
            if st.startswith("(") and not cur["meta"]:
                cur["meta"] = st.strip("()")
            elif st.startswith("ที่มา:"):
                cur["source"] = st.split(":", 1)[1].strip()
            continue
        cur["lines"].append(ln)
    return items


def pick_item(items, want_label, want_title):
    cands = [i for i in items if i["sec"] == want_label]
    for i in cands:
        if want_title in i["title"] or i["title"] in want_title:
            return i
    return cands[0] if cands else None


# ---------------- corpora ----------------

def parse_frozen(path):
    secs, cur = {}, None
    for line in path.read_text(encoding="utf-8").split("\n"):
        if line.startswith("@s "):
            _, b, s = line.split()
            cur = (int(b), int(s))
            secs[cur] = []
        elif line.startswith("@p ") and cur is not None:
            parts = line.split(" ", 2)
            if len(parts) == 3:
                secs[cur].append(parts[2].strip())
    return secs


def label_of(key):
    b, s = key
    return str(b) if s == 0 else f"{b}/{s}"


def penal_pilot_keys():
    text = (ROOT / "ThaiLaw" / "PenalBook1Data.lean").read_text(encoding="utf-8")
    nums = sorted({int(m.group(1)) for m in re.finditer(r"^def exp_(\d+)\b", text, re.M)})
    return [(n, 0) for n in nums]


def norm(t):
    return " ".join(FOOTNOTE_RE.sub("", t).split())


def first_diff(a, b):
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag != "equal":
            lo = max(0, i1 - 40)
            return {"ours": a[lo:i2 + 40], "mcp": b[max(0, j1 - 40):j2 + 40],
                    "ratio": round(sm.ratio(), 4)}
    return None


def section_status(meta):
    m = re.search(r"สถานะ:\s*([^·]+)", meta or "")
    return m.group(1).strip() if m else ""


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--email", help="registered address: send a 6-digit login code, then exit")
    ap.add_argument("--code", help="complete the pending login with the 6-digit code")
    ap.add_argument("--penal-all", action="store_true",
                    help="check the full Penal v3 corpus (448 entries) instead of just the pilot")
    args = ap.parse_args()

    if args.email:
        send_login_code(args.email)
        return 0
    if args.code:
        complete_login(args.code)

    pins = verify_corpus_pins()
    print("corpus pins verified (SHA-256):", ", ".join(pins), flush=True)

    tok = access_token()
    init = mcp(tok, {"jsonrpc": "2.0", "id": 1, "method": "initialize",
                     "params": {"protocolVersion": "2025-06-18", "capabilities": {},
                                "clientInfo": {"name": "thai-law-lean-drift-check", "version": "1.0"}}})
    info = init.get("result", {}).get("serverInfo", {})
    print(f"MCP {info.get('name')} v{info.get('version')} protocol {init.get('result', {}).get('protocolVersion')}")

    ccc = parse_frozen(ROOT / "sources" / "ccc-book1-frozen-v3.txt")
    penal = parse_frozen(ROOT / "sources" / "penal-frozen-v3.txt")
    if args.penal_all:
        targets = [("ccc", k, ccc[k]) for k in sorted(ccc)] + \
                  [("penal", k, penal[k]) for k in sorted(penal)]
    else:
        pilot = penal_pilot_keys()
        targets = [("ccc", k, ccc[k]) for k in sorted(ccc)] + \
                  [("penal", k, penal[k]) for k in pilot if k in penal]

    results, errors = [], 0
    mcp_header = ""
    print(f"checking {len(targets)} sections against the MCP…")
    for n, (kind, key, paras) in enumerate(targets, 1):
        lab = label_of(key)
        ours = norm(" ".join(paras))
        query = f"{TITLES[kind]} มาตรา {lab}"
        r = {"code": kind, "section": lab, "query": query, "status": None}
        try:
            got = mcp_search_section(tok, query, lab, TITLES[kind])
        except Exception as e:  # network hiccup: report, do not abort the whole run
            got = {"status": "error", "note": f"{type(e).__name__}: {e}"}
        if got.get("mcp_header"):
            mcp_header = mcp_header or got["mcp_header"]
        if got["status"] == "ok":
            theirs = norm(got["text"])
            r["status"] = "match" if theirs == ours else "mismatch"
            r["method"] = "search"
            r["mcp_status"] = section_status(got.get("meta"))
            r["source"] = got.get("source", "")
            r["ours_len"] = len(ours)
            r["mcp_len"] = len(theirs)
            if r["status"] == "mismatch":
                r["diff"] = first_diff(ours, theirs)
                r["ours"] = ours
                r["mcp"] = theirs
        elif got["status"] == "not_found":
            # search ranked the section out (or index gap): check it via the full document text
            try:
                seg = doc_section(tok, kind, lab)
            except Exception as e:
                seg, r["note_doc"] = None, f"{type(e).__name__}: {e}"
            if seg is not None:
                theirs = norm(seg)
                r["status"] = "match" if theirs == ours else "mismatch"
                r["method"] = "document"
                r["ours_len"] = len(ours)
                r["mcp_len"] = len(theirs)
                if r["status"] == "mismatch":
                    r["diff"] = first_diff(ours, theirs)
                    r["ours"] = ours
                    r["mcp"] = theirs
            else:
                r["status"] = "not_found"
                r["note"] = got.get("note", "")
                r["items_seen"] = got.get("items_seen", [])
        else:
            r["status"] = "error"
            r["note"] = got.get("note", "")
            errors += 1
        results.append(r)
        if n % 25 == 0:
            print(f"  {n}/{len(targets)} …", flush=True)
        time.sleep(0.12)

    counts = {}
    for r in results:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    today = date.today().isoformat()
    suffix = "-penal-all" if args.penal_all else ""
    base = ROOT / "results" / f"mcp-drift-{today}{suffix}"
    payload = {"date": today, "mcp": {"url": MCP_URL, "server": info, "data_as_of": mcp_header},
               "scope": {"ccc_book1": len(ccc), "penal": "all" if args.penal_all else "pilot"},
               "counts": counts, "corpus_sha256": pins, "sections": results}
    Path(str(base) + ".json").write_text(json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8")

    lines = [f"# MCP drift check — {today}{' (full Penal)' if args.penal_all else ''}", "",
             "Frozen official v3 corpora vs live PlaToken thai-law MCP (`owner-law.platoken-ai.com/mcp`).",
             f"MCP server `{info.get('name')}` v`{info.get('version')}`; data line: {mcp_header or 'n/a'}",
             "", "Corpus SHA-256 pins (verified before the run; see sources/SOURCES.md):",
             *[f"- {k}  {v}" for k, v in pins.items()],
             "",
             f"Checked **{len(results)}** sections: " +
             ", ".join(f"{k} {v}" for k, v in sorted(counts.items())) + ".",
             "",
             "Method: `search_thai_law {query: \"<code> มาตรา <n>\", collection: \"th\", k: 1}` (k=3 fallback);",
             "not-found sections fall back to `get_thai_law_document` (full law, 30k chunks) and extracting the `^มาตรา <n>` block;",
             "compare after stripping `[^NN]` footnote markers and collapsing whitespace; footnotes/metadata/source lines ignored.",
             "A mismatch is an alert, not a verdict: re-capture from the official Krisdika page and rerun the pipeline.",
             ""]
    for issue in ("mismatch", "not_found", "error"):
        rows = [r for r in results if r["status"] == issue]
        if not rows:
            continue
        title = {"mismatch": "Mismatches", "not_found": "Not found", "error": "Errors"}[issue]
        lines += [f"## {title} ({len(rows)})", ""]
        for r in rows:
            code = "ป.พ.พ." if r["code"] == "ccc" else "ป.อ."
            lines.append(f"### {code} มาตรา {r['section']} — {r['status']}")
            if r.get("mcp_status"):
                lines.append(f"- MCP status: {r['mcp_status']}")
            if r.get("source"):
                lines.append(f"- MCP source: {r['source']}")
            if r.get("note"):
                lines.append(f"- note: {r['note']}")
            if r.get("items_seen"):
                lines.append(f"- items seen: {r['items_seen']}")
            if r.get("diff"):
                lines += [f"- ours: {r['ours']}", f"- mcp : {r['mcp']}",
                          f"- first diff (±40 chars): ours `{r['diff']['ours']}` / mcp `{r['diff']['mcp']}` (ratio {r['diff']['ratio']})"]
            lines.append("")
    via_doc = [r for r in results if r.get("method") == "document"]
    if via_doc:
        refs = ", ".join(("ป.พ.พ." if r["code"] == "ccc" else "ป.อ.") + " มาตรา " + r["section"] for r in via_doc)
        lines += [f"Verified via full-document fetch (search did not return it): {refs}.", ""]
    if not any(r["status"] != "match" for r in results):
        lines += ["**No drift detected** — every checked section is identical to the frozen v3 text.", ""]
    Path(str(base) + ".md").write_text("\n".join(lines), encoding="utf-8")
    print(f"report: {base}.md / .json — counts {counts}")
    return 0 if counts.get("match", 0) == len(results) else 1


if __name__ == "__main__":
    raise SystemExit(main())