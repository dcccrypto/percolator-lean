#!/usr/bin/env python3
"""r19 differential test of the FeedRelay spec reader against GitHub's own Markdown parser.
The checker reads docs/feed-relay-spec.md through markdown-it (ci/feedrelay_mdscan.mjs, `spec_model`). The ORACLE here is cmark-gfm, the C library GitHub
renders with (python `cmarkgfm`, pinned in ci/requirements-md-oracle.txt): a different parser by different authors. For every variant document
(the real spec with one edge-case snippet from ci/corpus/md-snippets.txt inserted at a block boundary: inside the allow-list section, before it, at the end;
and each snippet alone) both readers give a VERDICT and a READING, and they must agree:
  verdict  ACCEPT iff only the allow-listed constructs occur: cmark-gfm side = HTML tags h1-h6 p ul ol li table thead tbody tr th td pre code strong em, a
           `lean` code block, no heading / table nested in a list item; markdown-it side = `spec_model` has no structure error.
  reading  for an ACCEPTed document: the heading texts in order, the FC row ids of the allow-list section, and the code blocks (text) are equal.
Not visible in cmark-gfm's HTML, so checked on the markdown-it side only (dedicated tests in test-funding-claims.py): backslash escapes / entities (text_special),
link reference definitions. A snippet that uses them is reported as `checker-only` and must be REJECTED by the checker.
Run: python3 -I -B ci/test-md-oracle.py   (needs `pip install -r ci/requirements-md-oracle.txt` and node + npm ci)"""
import os, re, sys, importlib.util
from html.parser import HTMLParser
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location("chk", os.environ.get("FR_CHECKER") or os.path.join(HERE, "ci", "check-funding-claims.py"))
chk = importlib.util.module_from_spec(spec); spec.loader.exec_module(chk)
import cmarkgfm
from cmarkgfm.cmark import Options
OK_TAGS = {"a", "h1", "h2", "h3", "h4", "h5", "h6", "p", "ul", "ol", "li", "table", "thead", "tbody", "tr", "th", "td", "pre", "code", "strong", "em"}
CHECKER_ONLY = re.compile(r"\\.|&(?:#\d+|#[xX][0-9A-Fa-f]+|[A-Za-z][A-Za-z0-9]*);|^ {0,3}\[[^\]\n]+\]:", re.M)

class R(HTMLParser):
    def __init__(self): super().__init__(convert_charrefs=True); self.bad = []; self.stack = []; self.heads = []; self.cur = None; self.pre = None; self.blocks = []; self.cells = []; self.row = None; self.cell = None; self.rows = []; self.pretxt = None
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "a": self.link = (a.get("href", ""), set(a), ""); self.stack.append(tag); return
        if tag not in OK_TAGS: self.bad.append(f"tag <{tag}>"); self.stack.append(tag); return
        if tag in ("table",) and "li" in self.stack: self.bad.append("table in list item")
        if re.fullmatch(r"h[1-6]", tag):
            if "li" in self.stack: self.bad.append("heading in list item")
            self.cur = [tag, ""]
        if tag == "pre":
            if a.get("lang") != "lean": self.bad.append(f"pre lang={a.get('lang')!r}")
            self.pretxt = ""
        if tag == "tr": self.row = []
        if tag in ("th", "td"): self.cell = ""
        self.stack.append(tag)
    def handle_endtag(self, tag):
        if tag == "a" and getattr(self, "link", None):
            href, keys, vis = self.link; self.link = None
            if keys != {"href"} or href not in (vis, "mailto:" + vis, "http://" + vis): self.bad.append(f"link {vis!r} -> {href!r}")
        if self.stack and self.stack[-1] == tag: self.stack.pop()
        if re.fullmatch(r"h[1-6]", tag) and self.cur: self.heads.append((self.cur[0], self.cur[1])); self.cur = None
        if tag == "pre" and self.pretxt is not None: self.blocks.append(self.pretxt); self.pretxt = None
        if tag in ("th", "td") and self.cell is not None and self.row is not None: self.row.append(self.cell); self.cell = None
        if tag == "tr" and self.row is not None: self.rows.append((len(self.heads), self.row)); self.row = None
    def handle_data(self, d):
        if getattr(self, "link", None): self.link = (self.link[0], self.link[1], self.link[2] + d)
        if self.cur is not None: self.cur[1] += d
        if self.pretxt is not None: self.pretxt += d
        if self.cell is not None: self.cell += d
    def handle_comment(self, d): self.bad.append("html comment / raw html")
    def handle_decl(self, d): self.bad.append("html decl")
    def handle_pi(self, d): self.bad.append("html pi")

def oracle(src):
    html = cmarkgfm.github_flavored_markdown_to_html(src, Options.CMARK_OPT_UNSAFE) if False else cmarkgfm.github_flavored_markdown_to_html(src)
    r = R(); r.feed(html); r.close()
    if r.bad: return ("REJECT", None, r.bad[0])
    # reading: heading texts in order, FC ids per the allow-list section (rows whose first cell is FC-n under the section heading), code blocks
    heads = [re.sub(r"[`*_]", "", " ".join(t.split())) for _, t in r.heads]
    sec = None; ids = []
    for idx, row in r.rows:
        h = r.heads[idx - 1] if idx else None
        if h and re.match(re.escape(chk.SEC), " ".join(h[1].split())) or (h and sec == h): pass
    # section = rows after the first heading starting with SEC up to the next heading of that level or higher
    lvl = None; insec = False; ids = []; hi = 0
    for idx, row in r.rows:
        # idx = number of headings seen before this row
        prevs = r.heads[:idx]
        insec = False; L = None
        for tag, t in prevs:
            l = int(tag[1]); tt = " ".join(t.split())
            if re.match(re.escape(chk.SEC), tt) and L is None: L = l; insec = True; continue
            if L is not None and l <= L: L = None; insec = False
        if insec and row and re.fullmatch(r"FC-\d+", row[0].strip()): ids.append(row[0].strip())
    return ("ACCEPT", (heads, ids, [b.rstrip("\n") for b in r.blocks]), "")

def checker(src, root):
    m = chk.spec_model(root, src)
    if m.struct: return ("REJECT", None, m.struct[0])
    # heading texts of the checker are the raw inline content of top-level headings (all headings are top level when accepted)
    heads = [re.sub(r"[`*_]", "", h) for h in m.heads]
    return ("ACCEPT", (heads, sorted(m.allow), [("\n".join(f["body"])).rstrip("\n") for f in m.fences]), "")

base = open(os.path.join(HERE, chk.SPEC), encoding="utf-8").read()
snips = [s.strip("\n") for s in open(os.path.join(HERE, "ci", "corpus", "md-snippets.txt"), encoding="utf-8").read().split("\n=====\n") if s.strip()]
lines = base.split("\n")
def at(marker_re, after=True):
    for i, l in enumerate(lines):
        if re.match(marker_re, l): return i
    raise SystemExit("marker not found: " + marker_re)
fc5 = at(r"\| FC-5 \|")                       # last row of the allow-list table: a snippet after it is INSIDE the section
sec_end = at(r"### Conflict with Toly's AMM liquidity")   # the next heading after the section
purpose = at(r"## Purpose") + 1
variants = []
for si, s in enumerate(snips):
    for nm, pos in (("in-section", fc5 + 1), ("before-section", sec_end - 1 if False else at(r"### Funding-claim allow-list") - 1), ("early", purpose), ("end", len(lines))):
        ls = lines[:pos] + ["", *s.split("\n"), ""] + lines[pos:]
        variants.append((f"s{si:03d}-{nm}", "\n".join(ls)))
    variants.append((f"s{si:03d}-alone", s + "\n"))
nacc = nrej = 0; bad = []; conly = 0; cstrict = 0
for nm, src in variants:
    if "\r" in src: continue
    ov, oread, owhy = oracle(src); cv, cread, cwhy = checker(src, HERE)
    if ov == "ACCEPT" and cv == "REJECT" and CHECKER_ONLY.search(snips[int(nm[1:4])]): conly += 1; continue
    if ov == "ACCEPT" and cv == "REJECT" and "cells differ" in cwhy: cstrict += 1; continue   # by design: a table row whose cells are not the plain `|` split of its line is refused (GitHub drops extra cells / reads pipes in code spans)
    if ov != cv: bad.append(f"{nm}: cmark-gfm {ov} ({owhy}) vs markdown-it {cv} ({cwhy[:120]})"); continue
    if cv == "ACCEPT":
        nacc += 1
        if oread != cread:
            for k, nmk in enumerate(("headings", "FC ids", "code blocks")):
                if oread[k] != cread[k]:
                    a = [x for x in oread[k] if x not in cread[k]][:2]; b = [x for x in cread[k] if x not in oread[k]][:2]
                    bad.append(f"{nm}: reading differs in {nmk}: cmark-gfm-only {a!r} markdown-it-only {b!r} ({len(oread[k])} vs {len(cread[k])})"); break
    else: nrej += 1
for b in bad[:40]: print("MISMATCH", b)
print(f"markdown oracle: {len(variants)} variants from {len(snips)} snippets; both ACCEPT with equal reading {nacc}, both REJECT {nrej}, checker-only (escape / entity / reference definition) {conly}, checker stricter by design (table cell shape) {cstrict}; mismatches {len(bad)}")
if nacc < 10 or nrej < 100: print("FAIL: too few accepted / rejected variants (corpus is vacuous)"); sys.exit(1)
sys.exit(1 if bad else 0)
