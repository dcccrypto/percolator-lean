#!/usr/bin/env python3
"""Mutation test of the FeedRelay checker's r19 readers (ci/check-funding-claims.py): every mutant below is a one-place change that weakens a rule; each must be
KILLED = fail at least one probe of ci/probe-checker.py (the real checker passes all of them). A mutant that survives is a rule no probe protects: exit 1.
Run: python3 -I -B ci/test-checker-mutants.py [-v]"""
import os, sys, subprocess, tempfile, shutil
sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHK = os.path.join(ROOT, "ci", "check-funding-claims.py"); PROBE = os.path.join(ROOT, "ci", "probe-checker.py")
src = open(CHK, encoding="utf-8").read()
M = [
 ("CR-off: a lone CR is not refused", 'for ch, nm in (("\\r", "carriage return U+000D"), ("\\x00", "NUL U+0000")):', 'for ch, nm in (("\\r\\n", "carriage return U+000D"), ("\\x00", "NUL U+0000")):'),
 ("NUL-off: a NUL is not refused", '("\\r", "carriage return U+000D"), ("\\x00", "NUL U+0000"))', '("\\r", "carriage return U+000D"),)'),
 ("CR-texts-off: a CR in a texts override of a scoped file is not refused", "        else: src = check_bytes_text(rel, src)\n        out[rel]", "        out[rel]") if False else
 ("CR-scan-off: scan_all does not refuse a CR in an override", "            src = read_path(p, rel)\n        else: src = check_bytes_text(rel, src)\n        out[rel] = entries(rel, src)", "            src = read_path(p, rel)\n        out[rel] = entries(rel, src)"),
 ("html_block allowed", '"tbody_close", "tr_open"', '"tbody_close", "html_block", "tr_open"'),
 ("html_inline allowed", 'MD_INLINE_OK = {"text",', 'MD_INLINE_OK = {"html_inline", "text",'),
 ("blockquote allowed", '"tbody_close", "tr_open"', '"tbody_close", "blockquote_open", "blockquote_close", "tr_open"'),
 ("hr allowed", '"tbody_close", "tr_open"', '"tbody_close", "hr", "tr_open"'),
 ("indented code allowed", '"tbody_close", "tr_open"', '"tbody_close", "code_block", "tr_open"'),
 ("nested heading / table allowed", "MD_TOP_ONLY = {\"heading_open\", \"table_open\"}", "MD_TOP_ONLY = set()"),
 ("fence info not checked", '(t["info"].split() or [""])[0] != "lean"', 'False'),
 ("fence info: any first word starting with lean", '(t["info"].split() or [""])[0] != "lean"', 'not (t["info"].split() or [""])[0].startswith("lean")'),
 ("link reference definitions not refused", 'if d["references"]:', 'if False:'),
 ("task list not refused", "and TASK.match(t[\"content\"]):", "and False:"),
 ("text_special (escape / entity) allowed", 'MD_INLINE_OK = {"text",', 'MD_INLINE_OK = {"text_special", "text",'),
 ("hardbreak allowed", 'MD_INLINE_OK = {"text",', 'MD_INLINE_OK = {"hardbreak", "text",'),
 ("strikethrough allowed", 'MD_INLINE_OK = {"text",', 'MD_INLINE_OK = {"s_open", "s_close", "text",'),
 ("image allowed", 'MD_INLINE_OK = {"text",', 'MD_INLINE_OK = {"image", "text",'),
 ("any link accepted", 'if k >= len(kids) or any(x["type"] != "text" for x in inner) or set(at) != {"href"} or href not in (vis, "mailto:" + vis, "http://" + vis):', 'if False:'),
 ("link title accepted", 'or set(at) != {"href"} or', 'or'),
 ("table cell mismatch not refused", "if rawcells != [c.strip() for c in cs]:", "if False:"),
 ("section: a sub-heading ends the section", "if in_sec and lvl > sec_lvl:", "if in_sec and lvl > 99:"),
 ("section: never ends", "            in_sec = False; continue\n        if not in_sec: continue", "            continue\n        if not in_sec: continue"),
 ("headings: nested headings count", 'top = [(i, t) for i, t in enumerate(toks) if t["level"] == 0 and t["map"] and t["type"] != "inline"]', 'top = [(i, t) for i, t in enumerate(toks) if t["map"] and t["type"] != "inline"]'),
 ("fences: only top-level fences are compared", "for i, t in enumerate(toks):\n        if t[\"type\"] != \"fence\": continue", "for i, t in enumerate(toks):\n        if t[\"type\"] != \"fence\" or t[\"level\"] != 0: continue"),
 ("fences: the label may be anywhere (not required)", 'if lab is None: errs.append(', 'if False: errs.append('),
 ("blocks: the body is not compared", "if not ok: errs.append(f\"{SPEC}:{i}: the ```lean block labelled", "if False: errs.append(f\"{SPEC}:{i}: the ```lean block labelled"),
 ("blocks: only the first lines are compared", "got[:-1] == body[:-1] and (", "True and ("),
 ("blocks: last line not compared", "(got[-1] == body[-1] or (got[-1].startswith(body[-1]) and re.fullmatch(r\"\\s*:=.*\", got[-1][len(body[-1]):]) is not None))", "True"),
 ("label: level not required to match", ' and toks[i - 3]["level"] == t["level"]', ""),
 ("bold labels: not read", "m.bold.add(kids[j + 1][\"content\"])", "pass"),
 ("h4 ids: not read", 'if t["tag"] == "h4":', 'if False:'),
 ("Lean lexer: holes are skipped as string text", "                hs = i + 1; i = lex(hs, True)", "                hs = i + 1; i = src.find(\"}\", hs) if src.find(\"}\", hs) >= 0 else n"),
 ("Lean lexer: guillemet identifiers not skipped", 'if c == "\\u00ab":', 'if False:'),
 ("Lean lexer: raw strings not lexed", '        if k > 0 and src[k - 1] == "r" and (k < 2 or not (src[k - 2].isalnum() or src[k - 2] in "_\'.")):', '        if False:'),
 ("Lean lexer: char literals not skipped", 'if c == "\'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_\'.")):', 'if False:'),
 ("Lean classes: the s! prefix is a string", "                s = src.index('\"', s)\n", "                pass\n"),
 ("Lean classes: holes stay string", "                    for k in range(hs, he): cl[k] = \"T\" if src[k] not in \" \\n\" else \" \"", "                    pass"),
 ("strip: comments are not blanked", 'if kind in ("lc", "bc"): out.append(src[pos:s]); out.append(re.sub(r"[^\\n]", " ", src[s:e])); pos = e', 'if kind in ("lc", "bc"): out.append(src[pos:s]); out.append(src[s:e]); pos = e'),
]
M = [m for m in M if m is not None]
verbose = "-v" in sys.argv
r = subprocess.run([sys.executable, "-I", "-B", PROBE, CHK], capture_output=True, text=True)
if r.returncode != 0: print("BASELINE FAIL: the real checker fails its own probes:\n" + r.stdout[-600:]); sys.exit(1)
tmp = tempfile.mkdtemp(prefix="frmut-"); surv = []; killed = 0
try:
    for k, (name, old, new) in enumerate(M):
        if src.count(old) != 1: print(f"MUTANT SETUP FAIL: {name}: pattern occurs {src.count(old)} times"); surv.append(name + " (setup)"); continue
        mp = os.path.join(tmp, f"m{k}.py"); open(mp, "w", encoding="utf-8").write(src.replace(old, new, 1))
        r = subprocess.run([sys.executable, "-I", "-B", PROBE, mp], capture_output=True, text=True)
        fails = [l for l in r.stdout.split("\n") if l.startswith("PROBE FAIL")]
        if r.returncode != 0 and fails: killed += 1; print(f"killed  {name}  <- {fails[0][12:90]}" if verbose else f"killed  {name}")
        else: surv.append(name); print(f"SURVIVED {name}")
finally: shutil.rmtree(tmp)
print(f"checker mutants: {killed} / {len(M)} killed" + ("" if not surv else f"; {len(surv)} survived"))
sys.exit(1 if surv else 0)
