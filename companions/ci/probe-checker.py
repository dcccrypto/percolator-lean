#!/usr/bin/env python3
"""Fast probe set for ci/check-funding-claims.py (r19): one small scenario per new reader rule. Used two ways:
  python3 -I -B ci/probe-checker.py [CHECKER.py]   baseline: every probe must pass on the real checker (exit 0)
  ci/test-checker-mutants.py                       runs it on each mutant of the checker (a mutant must fail at least one probe = be killed)
and for the fail-before logs (the same probes on the d6d1a65d checker fail where the new rules matter)."""
import os, sys, importlib.util
sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "ci", "check-funding-claims.py")
spec = importlib.util.spec_from_file_location("chk", path); chk = importlib.util.module_from_spec(spec); spec.loader.exec_module(chk)
SPEC = chk.SPEC
S = open(os.path.join(ROOT, SPEC), encoding="utf-8").read()
SIM = "tests/FeedRelayFundingSim.lean"; FR = "Companions/FeedRelay.lean"; TS = "client/feedrelay.ts"
simsrc = open(os.path.join(ROOT, SIM), encoding="utf-8").read()
FC5 = next(l for l in S.split("\n") if l.startswith("| FC-5 |"))
FAKE = "| FC-6 | the relay never overpays funding | row:ZZ | none | never overpays |"
_i = S.index("`Companions/FeedRelay.lean:293`"); _ls = S.rfind("\n", 0, _i) + 1    # the whole line that carries the label, and the block after it
F2B = S[_ls:]; F2B = F2B[:F2B.index("```\n", F2B.index("```lean") + 7) + 4]; LAB = "`Companions/FeedRelay.lean:293`"
def has(errs, frag): return any(frag in e for e in errs)
def sm(src): return chk.spec_model(ROOT, src)
def sx(src, frag):
    try: return has(sm(src).struct, frag)
    except Exception: return False
def chk_err(texts):
    try: return chk.check(ROOT, texts=texts)[0]
    except Exception as e: return [f"EXC {e}"]
def blocks(src):
    try: return chk.spec_blocks(ROOT, {SPEC: src})[0]
    except Exception as e: return [f"EXC {e}"]
P = []
def probe(name):
    def deco(f): P.append((name, f)); return f
    return deco
@probe("baseline: the spec has no structure error, 52 labelled blocks, 4 allow rows")
def _(): m = sm(S); return not m.struct and len(m.fences) == 52 and set(m.allow) == {"FC-1", "FC-2", "FC-3", "FC-5"} and chk.spec_blocks(ROOT)[1] == 52 and not chk.spec_blocks(ROOT)[0]
@probe("CR: a lone CR in the spec is refused")
def _(): return has(chk_err({SPEC: S.replace("## Purpose", "## Purpose\r", 1)}), "carriage return")
@probe("CR: CRLF in the spec is refused")
def _(): return has(chk_err({SPEC: S.replace("\n", "\r\n")}), "carriage return")
@probe("CR (r18 #1): `--` + lone CR before the sim guard is refused")
def _(): return has(chk_err({SIM: simsrc.replace("if !r.ok then bad := bad + 1", "--\rif !r.ok then bad := bad + 1", 1)}), "carriage return")
@probe("CR: a CR in the client is refused")
def _(): return has(chk_err({TS: open(os.path.join(ROOT, TS), encoding="utf-8").read().replace("\n", "\r\n", 2)}), "carriage return")
@probe("NUL is refused")
def _(): return has(chk_err({FR: "\x00"}), "NUL")
@probe("html block is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n<div>zz</div>\n", 1), "html_block")
@probe("inline html is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\na <span>zz</span> b\n", 1), "html_inline")
@probe("html comment is refused")
def _(): return sx(S.replace(FC5, FC5 + "\n\n<!--\n## x\n-->\n", 1), "html_block")
@probe("block quote is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n> zz\n", 1), "blockquote_open")
@probe("thematic break `- - -` is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n- - -\n", 1), "hr")
@probe("indented code is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n    zz\n", 1), "code_block")
@probe("a heading in a list item is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n- ## zz\n", 1), "inside another block")
@probe("a table in a list item is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n- | a | b |\n  |---|---|\n  | c | d |\n", 1), "inside another block")
@probe("fence info `lean4` is refused, `lean {.x}` and `~~~lean` are read as lean")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n```lean4\nzz\n```\n", 1), "code fence") and not sx(S.replace("## Purpose", "## Purpose\n\n~~~lean {.x}\nzz\n~~~\n", 1), "code fence")
@probe("a link reference definition is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n[zz]: http://x.y\n", 1), "reference")
@probe("a task list item is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n- [ ] zz\n", 1), "task list")
@probe("a backslash escape and an HTML entity are refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\na \\# b\n", 1), "text_special") and sx(S.replace("## Purpose", "## Purpose\n\na &amp; b\n", 1), "text_special")
@probe("a hard break and strikethrough are refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\na  \nb\n", 1), "hardbreak") and sx(S.replace("## Purpose", "## Purpose\n\na ~~b~~ c\n", 1), "s_open")
@probe("a link whose target is hidden is refused; an autolink and `[u](u)` are accepted")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n[a](http://x.y)\n", 1), "refused: only a link") and not sm(S.replace("## Purpose", "## Purpose\n\n<http://x.y> and [http://x.y](http://x.y)\n", 1)).struct
@probe("a link with a title is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n[http://x.y](http://x.y \"t\")\n", 1), "refused: only a link")
@probe("an image is refused")
def _(): return sx(S.replace("## Purpose", "## Purpose\n\n![a](b)\n", 1), "image")
@probe("a table row with a 6th cell is refused (cells differ)")
def _(): return sx(S.replace(FC5, FC5.rstrip() + " hidden claim |", 1), "cells differ")
@probe("a heading inside a list-item fence is code, not a heading: the section does not end there")
def _(): m = sm(S.replace(FC5, FC5 + "\n\n- ```lean\n  ## x\n  ```\n\nafter fence\n", 1)); return "x" not in m.heads and "after fence" in m.seclines
@probe("a real heading ends the allow-list section: the lines after it are not section lines")
def _(): m = sm(S.replace(FC5, FC5 + "\n\n### Zed\n\nzed text\n", 1)); return "Zed" in m.heads and "zed text" not in m.seclines and "### Zed" not in m.seclines
@probe("a sub-heading of the section stays in the section; a table row after it is a section line")
def _(): m = sm(S.replace(FC5, FC5 + "\n\n##### Sub\n\n" + FAKE, 1)); return FAKE in m.seclines and "##### Sub" in m.seclines
@probe("a row appended to the allow-list table is an allow row")
def _(): return "FC-6" in sm(S.replace(FC5, FC5 + "\n" + FAKE, 1)).allow
@probe("a setext heading ends the section like any heading")
def _(): m = sm(S.replace(FC5, FC5 + "\n\nzz\n---\n\n" + FAKE, 1)); return "zz" in m.heads and "FC-6" not in m.allow
@probe("#+NBSP is not a heading")
def _(): return sm("# x\n").heads == [] and sm("## x\n").heads == ["x"]
@probe("bold labels are read from the parser's strong nodes; h4 ids from headings")
def _(): m = sm(S); return len(m.bold) > 3 and len(m.ids) > 10
@probe("a labelled block inside a list item is compared with the source (edited copy fails)")
def _():
    ed = F2B.replace("    (h : base < (premAbs - dead) * mult / 10_000) :\n", "", 1)
    ok = "- " + LAB + "\n  " + F2B[F2B.index("```lean"):].replace("\n", "\n  ").rstrip(" ")
    bad = "- " + LAB + "\n  " + ed[ed.index("```lean"):].replace("\n", "\n  ").rstrip(" ")
    return not blocks(S.replace(F2B, ok + "\n", 1)) and has(blocks(S.replace(F2B, bad + "\n", 1)), "not the source text")
@probe("a ```lean block in a block quote is found (and compared)")
def _():
    ed = F2B.replace("    (h : base < (premAbs - dead) * mult / 10_000) :\n", "", 1)
    bq = "> " + LAB + "\n" + "\n".join("> " + l for l in ed[ed.index("```lean"):].rstrip("\n").split("\n")) + "\n"
    return has(blocks(S.replace(F2B, bq, 1)), "not the source text") and not has(blocks(S.replace(F2B, "> " + LAB + "\n" + "\n".join("> " + l for l in F2B[F2B.index("```lean"):].rstrip("\n").split("\n")) + "\n", 1)), "not the source text")
@probe("an unlabelled lean block is refused by the block compare")
def _(): return has(blocks(S.replace("## Purpose", "## Purpose\n\n```lean\nzz\n```\n", 1)), "without a")
@probe("a block whose last line differs is refused (not only the first lines)")
def _(): return has(blocks(S.replace(F2B, F2B.replace("(relayRate false premAbs dead mult base cap).1 = false", "(relayRate true premAbs dead mult base cap).1 = false", 1), 1)), "not the source text")
@probe("Lean reader: hole comment, guillemet identifier, raw string, char literal, s! prefix")
def _():
    c = chk.lean_classes
    h = 'def s := s!"a{1 /- c -/}b"\n'
    return (c(h)[h.index("/-")] == "C" and c(h)[h.index('"a')] == "S" and "C" not in c("def «--» := 1\n") and "C" not in c('def s := r#"a"b--c"#\n')
            and c("def c := '\"'\n-- x\n").count("C") == 3 and c('s!"x"')[:5] == "TTSSS" and c('def s := "--x"\n').count("C") == 0)
@probe("Lean reader: a comment in a hole is stripped (strip_comments)")
def _(): return "c" not in chk.strip_comments(FR, 'def s := s!"a{1 /- c -/}b"\n').replace("def s", "").replace("s!", "")
PROBES = P
fails = []
for nm, f in P:
    try: ok = bool(f())
    except Exception as e: ok = False; nm += f" [EXC {type(e).__name__}: {str(e)[:80]}]"
    if not ok: fails.append(nm)
for f in fails: print("PROBE FAIL:", f)
print(f"checker probes: {len(P) - len(fails)} / {len(P)} ok")
sys.exit(1 if fails else 0)
