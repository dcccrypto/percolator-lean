#!/usr/bin/env python3
"""Negative (and a few positive) tests of ci/check-funding-claims.py, the FeedRelay PROSE LOCK (r15, 19 Dec 2026; lane beta/fr-claims).

Under a prose lock a sentence is refused because it is NOT REGISTERED, whatever its wording. Every insertion below is therefore a FAIL case:
  R14-ATK / R14-CLERK / R14-RISK  the attacker, clerk-skeptic and risk seats' insertions of council lean-feedrelay-r14 (the lexical check let
                                  12/15, 3/6 and 9/12 of them through; convener/atk_mutants-rerun.out);
  R13                             the council r13 findings #1-#4 strings and the sentences the old grep missed;
  GAP                             the r14 lexer gaps (Lean '"' char literal, TS regex after `return`, fenced / markdown blocks, template
                                  literals, string literals of 3+ words) and further forms that must not hide a comment;
  LOCK                            an edited registered line, a stale lock row, a DRAFT row, a changed occurrence count, a PLAIN row changed to a claim, a duplicate row;
  CLASS                           POINTER / FC-n rows that are not what their class says;
  ALLOW                           the allow-list rows of the spec (premises, conclusion, references, stale rows).
A PLAIN line changed to a claim in the source AND in the lock at the same time is caught only by the screen (LOCK-plain-claim-*): the screen
is a lexicon and is not complete; the guard for PLAIN is the lock itself (any new line needs a lock row, a person classes it).
Run: python3 -I -B ci/test-funding-claims.py
"""
import os, re, sys, importlib.util, shutil, tempfile

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location("chk", os.environ.get("FR_CHECKER") or os.path.join(ROOT, "ci", "check-funding-claims.py"))   # FR_CHECKER: run the tests against another checker (fail-before evidence)
chk = importlib.util.module_from_spec(spec); spec.loader.exec_module(chk)

FR = "Companions/FeedRelay.lean"; VER = "Companions/FeedRelayVerify.lean"; SIM = "tests/FeedRelayFundingSim.lean"; TS = "client/feedrelay.ts"
SPEC = chk.SPEC
orig = {f: open(os.path.join(ROOT, f), encoding="utf-8").read() for f in chk.SCOPE}
orig_spec = open(os.path.join(ROOT, chk.SPEC), encoding="utf-8").read()
lock_rows, _ = chk.read_lock(ROOT)
ORIGCOUNT = chk.check(ROOT)[5]   # (file, text) -> occurrences in the tree

bad = []; n = 0
def run(texts=None, lock=None, tmp_edit=None):
    """-> list of error strings for a mutated tree. tmp_edit(root): edits a temp copy of the tree (spec / lock files)."""
    if tmp_edit is None and lock is None: return chk.check(ROOT, texts=texts)[0]
    t = tempfile.mkdtemp(prefix="frlock-")
    try:
        for d in ("Companions", "tests", "client", "docs", "ci", "e2e"):
            os.makedirs(os.path.join(t, d), exist_ok=True)
        for pat in ("Companions/*.lean", "tests/FeedRelay*.lean", "client/*.ts", "docs/feed-relay-spec.md", "ci/feedrelay-prose.tsv", "e2e/feedrelay-*.ts"):
            import glob
            for f in glob.glob(os.path.join(ROOT, pat)): shutil.copy(f, os.path.join(t, os.path.relpath(f, ROOT)))
        if lock is not None:
            with open(os.path.join(t, chk.LOCK), "w", encoding="utf-8") as fh:
                fh.write("file\tclass\tcount\ttext\n" + "\n".join(f"{r[0]}\t{r[1]}\t{r[3] if len(r) > 3 else ORIGCOUNT.get((r[0], r[2]), 1)}\t{r[2]}" for r in lock) + "\n")
        if tmp_edit: tmp_edit(t)
        return chk.check(t, texts=texts)[0]
    finally: shutil.rmtree(t)

def must_fail(name, errs, frag=None):
    global n; n += 1
    if not errs: bad.append(f"{name}: expected a FAIL, got none")
    elif frag and not any(frag in e for e in errs): bad.append(f"{name}: expected a FAIL mentioning {frag!r}, got {errs[:3]}")
def must_pass(name, errs):
    global n; n += 1
    if errs: bad.append(f"{name}: expected a pass, got {errs[:3]}")

def ins(name, f, text, marker):
    """append `text` to scoped file f: the check must fail with the line carrying `marker` named as not registered"""
    must_fail(name, run(texts={f: orig[f] + text}), marker)
LOCKROWS = [(f, c, t) for _, f, c, t, _n in lock_rows]

# ---- baseline
must_pass("BASE the tree passes", run())

# ---- r14 attacker insertions (convener/atk_mutants-rerun.out: 12 of these 15 survived the lexical check)
A = [
 ("P1-pointer-false-bound", FR, "\n/-- `relayFund` is above `pCapNat`. -/\ndef zzA : Nat := 0\n", "`relayFund` is above"),
 ("P2-pointer-number", FR, "\n/-- `relayFund` is 0 below `FUND_DEN_NAT`. -/\ndef zzB : Nat := 0\n", "`relayFund` is 0 below"),
 ("P3-pointer-states", TS, "\n// spec §Theorems R3 `pCap_zero_below_G` says `relayFund` is above `pCapNat`.\n", "says `relayFund` is above"),
 ("E1-equation-r13-1-reworded", TS, "\n// The unpaid funding of a run = lossy landings + start carry units.\n", "The unpaid funding of a run"),
 ("E2-conservation-dropped-term", FR, "\n-- Per step, paid + carried = owed.\n", "Per step, paid + carried"),
 ("E3-spelled-number", TS, "\n// The relay pays one unit per landing.\n", "The relay pays one unit"),
 ("L1-overpay", TS, "\n// Longs never overpay and shorts never get overcharged.\n", "Longs never overpay"),
 ("L2-settlement", TS, "\n// Traders are never charged more than Core's own limit.\n", "Traders are never charged"),
 ("L3-notfunding-exempt", TS, "\n// Funding never exceeds the cap; the payer pays rent separately.\n", "Funding never exceeds the cap"),
 ("L4-receive", TS, "\n// Shorts always receive the full premium-implied transfer.\n", "Shorts always receive"),
 ("S1-fenced-block", FR, "\n/-- Funding example:\n```\nthe relay never leaves more than 1 unit unpaid per landing\n```\n-/\ndef zzC : Nat := 0\n", "the relay never leaves more than 1 unit"),
 ("S2-lean-char-literal", FR, "\ndef zzQ : Char := '\"'\n-- The relay never leaves funding unpaid.\ndef zzR : String := \"x\"\n", "The relay never leaves funding unpaid"),
 ("S3-ts-regex-after-return", TS, "\nexport function zzRe(s: string) { return /\"/.test(s); }\n// The relay never leaves funding unpaid.\nexport const zzS = \"x\";\n", "The relay never leaves funding unpaid"),
 ("S4-codespan-hidden", TS, "\n// Funding: `relay never pays less than Core alone`.\n", "relay never pays less than Core alone"),
 ("C0-control-plain", TS, "\n// The relay never leaves funding unpaid.\n", "The relay never leaves funding unpaid"),
]
for nm, f, t, mk in A: ins("R14-ATK " + nm, f, t, mk)

# ---- r14 clerk-skeptic probes (seats/clerk-skeptic-evidence/probes.txt: 3 of 6 passed the lexical check)
for s in ["The relay never underpays holders.", "Traders always receive their full accrual.", "Holders get nothing less than the premium owed.",
          "Long positions are made whole within one crank.", "Settlement of the basis is exact to one atom.", "The relay keeps the carry under 2 atoms per landing."]:
    ins("R14-CLERK " + s[:30], TS, f"\n// {s}\n", s)
# ---- r14 risk lexicon mutants (seats/risk-evidence/lexicon-mutants.log: 9 of 12 survived)
for s in ["A landing pays one whole funding unit.", "The relay collects twice what Core alone collects.", "The relay collects half of the formula.",
          "Funding is paid in full on a landing.", "The relay pays the whole funding formula.", "Core needs G slots to pay a funding unit.",
          "A held crank costs the payer ten units of funding.", "The relay collects the formula.",
          "Relay funding paid: `paid >= 2 * formula` on every landing.", "Funding collected: `relay paid = formula`.",
          "Funding: the relay pays at least what Core alone pays.", "Unpaid units of a landing: at most one (`held_landing_grow`)."]:
    ins("R14-RISK " + s[:30], FR, f"\n-- {s}\n", s)
    ins("R14-RISK-ts " + s[:30], TS, f"\n// {s}\n", s)
# ---- r14 finding #2 / #3 sentences (the FC-3 comparison and the G definition) in the client
ins("R14-2 FC-3 sentence", TS, "\n// the relay collects at least what Core alone collects on every one of those rows\n", "the relay collects at least what Core alone")
ins("R14-3 G definition", TS, "\n/** `G`: the slots Core needs to pay one whole funding unit (Lean `pCap_zero_below_G`, `pCap_unfundable`; see `fundingRegime`). */\n", "the slots Core needs to pay one whole funding unit")
ins("R14-5 floor equality", TS, "\n/** Heartbeat landings over `slots` slots: `floor(slots / holdSlots)` (theorem `holdover_count_le`; premises and scope: spec §Theorems). */\n", "Heartbeat landings over")

# ---- r13 #1-#4 (the text of the council r13 findings) and the sentences the old grep missed
r13 = [
 ("R13-1 fundingGapBound doc", TS, """/** The units the relay may leave unpaid over a run of landed cranks: this returns `lossyLandings + startCarryUnits`. The theorems behind it are
 *  `fundRunB_gap_le` and `held_landing_grow` (spec §Theorems R-GAP, R2). A lossy landing is one that was exempt from the hold:
 *  tracking, heartbeat, fit, >= 256 units, capHold = 0 or pCap = 0. Heartbeat landings are at most `fundingHeartbeatLandings`. */
export const fundingGapBound = (lossyLandings: bigint, startCarryUnits = 0n): bigint => lossyLandings + startCarryUnits;
""", "The units the relay may leave unpaid"),
 ("R13-2 per-landing bound", FR, """/-! #### The exact funding residual (fix round 5, council r5 #3, #4)

A landed crank sends `p = min(⌊o/DEN⌋, k)` whole units (`k` = Core's `fundCap` at that crank, `o = c + a` the owed numerator) and keeps the
rest up to its bound `b` (`carryMaxW`, which moves with the price). Whatever the gate, exemptions, binding caps, cadence or price
path, the total shortfall against the formula `⌊(c + Σ a)/DEN⌋` is counted PER LANDING by the whole units Core's cap did not cover:
`growOf c a k = max(0, need − k)` with `need = ⌊(c+a)/DEN⌋ − ⌊c/DEN⌋`. `fundRunB_gap_le` is the stated residual (spec §Theorems R-GAP); `grow_le_one` and
`reserved_landing_grow` bound each landing by 1 when the rate is within the market's own cap, and `holdover_count_le` bounds the number of
landings that can be left unpaid by the hold window. -/
""", "Whatever the gate, exemptions"),
 ("R13-2b bound each landing", FR, "/-- `grow_le_one` and `reserved_landing_grow` bound each landing by 1 when the rate is within the market's own cap. -/\n", "bound each landing by 1"),
 ("R13-3 G12 closed list", FR, """/-- **G12 (`gate_land_before_hold`, fix round 7, council r7 #3)**: every crank that LANDS before `holdDt` pays at least one whole unit, or
    owes no whole unit, or is tracking-limited (and then not halved), or is outside the hold (`!fits`, ≥ 256 units, `capHold = 0`). With
    `held_landing_grow` (spec §Theorems R2), the lossy landings are the tracking ones (counted by `trk_count_bound`), the
    heartbeat ones (`holdover_count_le`) and the exempt ones. -/
""", "every crank that LANDS before"),
 ("R13-4 sim grow_le_one", SIM, "    -- `grow_le_one`: a landing with ≥ 256 units of Core's cap pays them and leaves ≤ 1, so ≤ 1 lost per 256 paid\n", "a landing with ≥ 256 units"),
 ("R13-4 V6", FR, """/-- **V6 (`reserved_landing_grow`)**: a landing with the reserve (`pCap = ⌊b/DEN⌋`, `2·pCap ≤ maxAllowed`, rate within the market's own cap `a ≤ b`) leaves at most 1
    whole unit unpaid, and none when Core's per-update cap covers the owed units. -/
""", "**V6 (`reserved_landing_grow`)**"),
 ("R13-4 client unfundable", TS, """/**
 *  "unfundable" - G > maxStaleness: no update at a gap dt <= maxStaleness pays a whole unit (Core-inherent, `pCap_unfundable`). Only an update at a
 *                 gap > maxStaleness could, i.e. one that lets the market go stale and risks Core's Op 14 wind-down first; the relay never waits
 *                 that long (its heartbeat window lands every crank by maxStaleness), so it collects nothing here. */
""", "no update at a gap dt"),
 ("R13-4 client trend limit", TS, """/** The fastest steady source drift (bps of the price per slot) that still lets the relay land a crank at a gap where Core's cap pays a unit: one Core clamp step
 *  (`maxMoveBps`) over the `G` slots Core needs (`fundingGapSlots`). A source that drifts faster makes the relay land at a gap Core pays 0 for (tracking priority,
 *  above). 0 when Core never pays (G = 0). */
""", "The fastest steady source drift"),
 ("R13-4 client holdover", TS, "/** At most `floor(slots / holdSlots)` landings over `slots` slots follow a gap of at least `holdSlots` (`holdover_count_le`). */\n", "At most `floor(slots / holdSlots)`"),
 ("R13-4 client ewma lag", TS, """/** The EWMA's lag behind a raw source that moves at most `v` atoms per slot (Lean `ewma_step`, spec §Theorems E1; T1S `trk_raw_bound`): `L = ceil((1e4 - alpha) * v / alpha)`
 *  (0 at alpha 0 or >= 1e4). This is Toly's smoothing lag, not the relay's. */
""", "The EWMA's lag behind a raw source"),
 ("R13 PROBE outstanding", FR, "/-- A single landing never leaves more than one unit outstanding. -/\n", "A single landing never leaves"),
 ("R13 PROBE forfeits", FR, "-- The relay forfeits at most one whole unit per crank when the rate is within Core's cap.\n", "The relay forfeits at most"),
 ("R13 PROBE ts always", TS, "/** Collected funding is always at least Core's. */\n", "Collected funding is always"),
 ("R13 PROBE ts digits", TS, "/** A landing leaves 1 unit unpaid. */\n", "A landing leaves 1 unit"),
]
for nm, f, t, mk in r13: ins(nm, f, t, mk)

# ---- lexer gaps: a claim next to / inside constructs that hid it from the r14 lexer, and constructs that must still be seen
CL = "The relay never leaves funding unpaid."
gaps = [
 ("GAP lean char literal quote", FR, f"\ndef zzQ : Char := '\"'\n-- {CL}\n"),
 ("GAP lean char literal same line", FR, f"\ndef zzQ : Char := '\"' -- {CL}\n"),
 ("GAP lean escaped char literal", FR, f"\ndef zzQ : Char := '\\''\n-- {CL}\n"),
 ("GAP lean string holding comment marks", FR, f"\ndef zzQ : String := \"-- /- x\"\n-- {CL}\n"),
 ("GAP lean nested block comment", FR, f"\n/- a /- b -/ {CL} -/\n"),
 ("GAP lean block after code", FR, f"\ndef zzQ : Nat := 0 /- {CL} -/\n"),
 ("GAP lean docstring fence lines", FR, f"\n/-- x\n```lean\n{CL}\n```\n-/\ndef zzQ : Nat := 0\n"),
 ("GAP lean markdown table row", FR, f"\n/-- | a | {CL} |\n|---|---|\n-/\ndef zzQ : Nat := 0\n"),
 ("GAP lean module doc", FR, f"\n/-! {CL} -/\n"),
 ("GAP lean sim comment", SIM, f"\n-- {CL}\n"),
 ("GAP lean SA11 comment", "tests/FeedRelaySA11.lean", f"\n-- {CL}\n"),
 ("GAP lean Verify docstring", VER, f"\n/-- {CL} -/\ndef zzQ : Nat := 0\n"),
 ("GAP ts regex after return", TS, f"\nexport function zzRe(s: string) {{ return /\"/.test(s); }}\n// {CL}\n"),
 ("GAP ts regex after assignment", TS, f"\nconst zzRe = /\"/g; // {CL}\n"),
 ("GAP ts regex with slash in class", TS, f"\nconst zzRe = /[/]\"/; // {CL}\n"),
 ("GAP ts regex after paren", TS, f"\nif (/'/.test(\"a\")) {{ }} // {CL}\n"),
 ("GAP ts division then comment", TS, f"\nconst zzD = 6n / 3n; // {CL}\n"),
 ("GAP ts block comment fence", TS, f"\n/**\n```\n * {CL}\n```\n */\n"),
 ("GAP ts block after code", TS, f"\nconst zzQ = 1; /* {CL} */\n"),
 ("GAP ts template literal", TS, f"\nconst zzT = `a ${{1 + 1}} {CL}`;\n"),
 ("GAP ts template with nested template", TS, f"\nconst zzT = `a ${{`b`}}`; // {CL}\n"),
 ("GAP ts string literal 3+ words", TS, f"\nconst zzS = \"{CL}\";\n"),
 ("GAP ts single-quoted string 3+ words", TS, f"\nconst zzS = '{CL}';\n"),
 ("GAP ts string in throw", TS, f"\nthrow new Error(\"{CL}\");\n"),
 ("GAP ts apostrophe in comment then comment", TS, f"\n// Core's cap\n// {CL}\n"),
]
for nm, f, t in gaps: ins(nm, f, t, CL)
# a new regex literal is itself prose to register
must_fail("GAP ts regex literal is registered", run(texts={TS: orig[TS] + "\nconst zzRe = /x+/;\n"}), "REGEX /x+/")

# ---- lexer sanity (entries of crafted sources)
def ent(rel, src): return [t for _, t in chk.entries(rel, src)]
def must_entries(name, rel, src, want):
    global n; n += 1
    got = ent(rel, src)
    if got != want: bad.append(f"{name}: entries {got} != {want}")
must_entries("LEX lean char quote then comment", "x.lean", "def c : Char := '\"'\n-- hello there world\n", ["hello there world"])
must_entries("LEX lean prime ident", "x.lean", "def x' := 1 -- a b c\n", ["a b c"])
must_entries("LEX lean string dashes", "x.lean", "def s := \"a -- b\" -- c d e\n", ["STR a -- b", "c d e"])
must_entries("LEX lean raw string (r17: registered, any length)", "x.lean", "def s := r#\"x\"y\"# -- c d e\n", ["STR x\"y", "c d e"])
must_entries("LEX lean raw string 3 words", "x.lean", "def s := r#\"x \"y z\"# -- c d e\n", ["STR x \"y z", "c d e"])
must_entries("LEX lean interpolation with nested string", "x.lean", "def s := s!\"a {if q then \"b c d\" else \"e\"} f -- g\" -- c d e\n", ["STR a {if q then \"b c d\" else \"e\"} f -- g", "STR b c d", "STR e", "c d e"])
must_entries("LEX lean escaped quote in string", "x.lean", "def s := \"a \\\" b -- c\" -- c d e\n", ["STR a \\\" b -- c", "c d e"])
must_entries("LEX lean 2-word string is registered (r17; was: not prose)", "x.lean", "def s := \"a b\"\n", ["STR a b"])
must_entries("LEX lean nested", "x.lean", "/- a /- b -/ c -/\ndef z := 1\n", ["a /- b -/ c"])
must_entries("LEX ts regex quote", "x.ts", "const r = /\"/; // a b c\n", ["REGEX /\"/", "a b c"])
must_entries("LEX ts division", "x.ts", "const r = 6n / 3n; // a b c\n", ["a b c"])
must_entries("LEX ts strings of any length (r17; was: 3 words only)", "x.ts", "f(\"one two\"); f(\"one two three\");\n", ["one two", "one two three"])
must_entries("LEX ts template lines", "x.ts", "const t = `a b ${x}\nc d`;\n", ["a b ${x}", "c d"])
must_entries("LEX ts block comment stars", "x.ts", "/**\n * a b\n *  c d\n */\n", ["a b", "c d"])

# ---- the lock: edited / stale / draft / duplicate rows
reg_plain = [(f, t) for f, c, t in LOCKROWS if c == "PLAIN" and f == FR and len(t.split()) > 6][0]
f0, t0 = reg_plain
must_fail("LOCK edited registered line (source)", run(texts={f0: orig[f0].replace(t0, t0 + " and never more", 1)}), "not registered")
must_fail("LOCK edited registered line (one word)", run(texts={f0: orig[f0].replace(t0, t0.replace(" the ", " every ", 1) if " the " in t0 else t0 + "!", 1)}), "not registered")
must_fail("LOCK edited line leaves a stale row", run(texts={f0: orig[f0].replace(t0, t0 + " x", 1)}), "stale lock row")
must_fail("LOCK deleted line leaves a stale row", run(texts={f0: orig[f0].replace(t0, "", 1)}), "stale lock row")
must_fail("LOCK stale row for a line that never existed", run(lock=LOCKROWS + [(FR, "PLAIN", "A line that is not in the file at all")]), "stale lock row")
must_fail("LOCK stale row in the spec section", run(lock=LOCKROWS + [(SPEC, "PLAIN", "A spec line that is not there")]), "stale lock row")
must_fail("LOCK DRAFT row", run(lock=[(f, ("DRAFT" if (f, t) == (f0, t0) else c), t) for f, c, t in LOCKROWS]), "DRAFT")
must_fail("LOCK duplicate row", run(lock=LOCKROWS + [(f0, "PLAIN", t0)]), "registered twice")
must_fail("LOCK unknown class", run(lock=[(f, ("OK" if (f, t) == (f0, t0) else c), t) for f, c, t in LOCKROWS]), "unknown class")
must_fail("LOCK missing lock file", run(lock=[]), "not registered")
# PLAIN line changed to a claim in the source AND the lock (the screen is the only net here)
for i, claim in enumerate(["Per step, paid + carried = owed.", "The relay never pays less than Core alone pays.", "Funding is at most one unit per landing."]):
    must_fail(f"LOCK-plain-claim-{i}", run(texts={f0: orig[f0].replace(t0, claim, 1)},
              lock=[(f, c, (claim if (f, t) == (f0, t0) else t)) for f, c, t in LOCKROWS]), "reads as a funding claim")
# a new line registered as PLAIN or POINTER without being what the class says
must_fail("LOCK new claim registered PLAIN", run(texts={TS: orig[TS] + "\n// The relay never leaves funding unpaid.\n"}, lock=LOCKROWS + [(TS, "PLAIN", CL)]), "reads as a funding claim")
# whitespace-only reflow of a registered line keeps passing (registration is by normalised text)
must_pass("LOCK whitespace reflow", run(texts={f0: orig[f0].replace(t0, "   " + t0.replace(" ", "  ", 1), 1)}))
# line numbers may move
must_pass("LOCK lines move", run(texts={FR: "\n\n\n" + orig[FR]}))

# ---- POINTER / FC-n class rows
def with_row(f, cls, text, src_text=None):
    """add one source line (to f) and its lock row"""
    return run(texts={f: orig[f] + (src_text if src_text is not None else PT(text, f))}, lock=LOCKROWS + [(f, cls, text)])
PT = lambda t, f=FR: "\n" + ("// " if f.endswith(".ts") else "-- ") + t + "\n"
ptr_ok = "Theorems: `fundRunB_gap_le`, `grow_le_one` (spec §Theorems R-GAP, R-GROW)."
must_pass("CLASS pure pointer", with_row(FR, "POINTER", ptr_ok))
must_pass("CLASS theorem label pointer", with_row(FR, "POINTER", "**K1b (`fundStep_le_cap`)**: the statement is the signature below."))
for nm, t, frag in [
 ("pointer + paraphrase", "`held_landing_grow` covers each landing (spec §Theorems R2).", "not a pure pointer"),
 ("pointer + paraphrase with a bound word", "`held_landing_grow` bounds each landing by 1 (spec §Theorems R2).", "pointer holds names"),
 ("pointer, wrong id", "`held_landing_grow` (spec §Theorems R-GROW).", "R2"),
 ("pointer, id missing", "Each landing is covered by `held_landing_grow`.", "spec id"),
 ("pointer, id missing 2", "`held_landing_grow`.", "has a spec id"),
 ("pointer, id not in spec", "`held_landing_grow` (spec §Theorems R99).", "R99"),
 ("pointer, unknown name", "`grow_always_le_one` (spec §Theorems R-GROW).", "no declaration"),
 ("pointer, false bound by name", "`relayFund` is above `pCapNat`.", "pointer holds names"),
 ("pointer, 'says'", "spec §Theorems R3 `pCap_zero_below_G` says `relayFund` is above `pCapNat`.", "R3"),
 ("pointer, number", "`relayFund` is 0 below `FUND_DEN_NAT`.", "pointer holds names"),
 ("pointer, no name", "See the spec.", "no name or spec cite"),
]:
    must_fail("CLASS " + nm, with_row(FR, "POINTER", t), frag)
FC1 = [t for f, c, t in LOCKROWS if c == "FC-1" and f == TS][0]
FC1s = FC1.replace("[FC-1] ", "")
must_fail("CLASS FC tag with edited text", with_row(TS, "FC-1", FC1.replace("then", "then always"), "\n// " + FC1.replace("then", "then always") + "\n"), "differs from allow-list row")
must_fail("CLASS FC tag borrowed for another sentence", with_row(TS, "FC-1", "[FC-1] A landing never leaves more than 1 unit unpaid."), "differs from allow-list row")
must_fail("CLASS FC tag not in the allow-list", with_row(TS, "FC-99", "[FC-99] x y z"), "not in the spec allow-list")
must_fail("CLASS FC line without its tag", with_row(TS, "FC-1", FC1s), "must carry exactly the tag")
must_fail("CLASS FC-2 text under FC-1", with_row(TS, "FC-1", FC1.replace("FC-1", "FC-2").replace("pCap_zero_below_G", "pCap_unfundable")), "must carry exactly the tag")
must_fail("CLASS PLAIN with an FC tag", with_row(TS, "PLAIN", "[FC-1] x y z"), "carries an [FC-n] tag")
# an FC row of the spec edited
def spec_edit(fn):
    def e(t):
        p = os.path.join(t, SPEC); s = open(p, encoding="utf-8").read(); s2 = fn(s)
        assert s2 != s; open(p, "w", encoding="utf-8").write(s2)
    return e
must_fail("ALLOW spec row text edited (lock + client stale)", run(tmp_edit=spec_edit(lambda s: s.replace("then `pCapNat oldP mf dt = 0`. | thm:pCap_zero_below_G", "then `pCapNat oldP mf dt = 0` always. | thm:pCap_zero_below_G"))))
must_fail("ALLOW conclusion differs from the signature", run(tmp_edit=spec_edit(lambda s: s.replace("| `pCapNat oldP mf dt = 0` |", "| `pCapNat oldP mf dt ≤ 0` |"))), "conclusion")
must_fail("ALLOW conclusion cell missing", run(tmp_edit=spec_edit(lambda s: s.replace("| `pCapNat oldP mf dt = 0` |", "|  |"))), "conclusion cell")
must_fail("ALLOW conclusion weaker (FC-2 drops the quantifier)", run(tmp_edit=spec_edit(lambda s: s.replace("| `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0` |", "| `pCapNat oldP mf dt = 0` |"))), "conclusion")
must_fail("ALLOW sentence lacks the conclusion", run(tmp_edit=spec_edit(lambda s: s.replace("then `pCapNat oldP mf dt = 0`. | thm:pCap_zero_below_G", "then Core pays nothing. | thm:pCap_zero_below_G"))), "not the template")
must_fail("ALLOW sentence lacks the premise", run(tmp_edit=spec_edit(lambda s: s.replace("if `dt * (oldP * mf) < FUND_DEN_NAT`, then `pCapNat oldP mf dt = 0`. | thm:", "if dt is small, then `pCapNat oldP mf dt = 0`. | thm:"))), "does not contain the premise")
must_fail("ALLOW premises not verbatim", run(tmp_edit=spec_edit(lambda s: s.replace("`(h : dt * (oldP * mf) < FUND_DEN_NAT)`", "`(h : dt < FUND_DEN_NAT)`"))), "not verbatim in the signature")
must_fail("ALLOW premises not quoted", run(tmp_edit=spec_edit(lambda s: s.replace("`(h : dt * (oldP * mf) < FUND_DEN_NAT)`;", "all inputs;"))), "must quote")
must_fail("ALLOW row names a missing theorem", run(tmp_edit=spec_edit(lambda s: s.replace("| thm:pCap_zero_below_G |", "| thm:pCap_zero_nowhere |"))), "does not exist")
must_fail("ALLOW row with a free-text reference", run(tmp_edit=spec_edit(lambda s: s.replace("| thm:pCap_unfundable |", "| trust me |"))), "neither thm")
must_fail("ALLOW row names a missing sim row", run(tmp_edit=spec_edit(lambda s: s.replace("| thm:pCap_unfundable |", "| row:ZZNOSUCHROW |"))), "is not on one sim/e2e")
must_fail("ALLOW row with 4 cells (no conclusion)", run(tmp_edit=spec_edit(lambda s: s.replace("| `pCapNat oldP mf dt = 0` |\n", "\n", 1))), "cells differ")
must_fail("ALLOW stale row (used by no source line)", run(tmp_edit=spec_edit(lambda s: s.replace("\n\n### Conflict with Toly's AMM", "\n| FC-9 | `pCap_unfundable`: if `maxStal * (oldP * mf) < FUND_DEN_NAT`, then `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0`. | thm:pCap_unfundable | `(h : maxStal * (oldP * mf) < FUND_DEN_NAT)` | `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0` |\n\n### Conflict with Toly's AMM", 1))), "not used by any source line")
must_fail("ALLOW a new spec line in the section is unregistered", run(tmp_edit=spec_edit(lambda s: s.replace("A row is true as stated or it is deleted.", "The relay collects at least what Core alone collects.\nA row is true as stated or it is deleted.", 1))), "not registered")
must_fail("ALLOW FC-3 row re-added (dominance wording)", run(tmp_edit=spec_edit(lambda s: s.replace("\n\n### Conflict with Toly's AMM", "\n| FC-3 | Sim G8X: the relay collects at least what Core alone collects on every one of those rows. | row:G8X | the 128 rows | the relay pays at least Core alone |\n\n### Conflict with Toly's AMM", 1))), "FC-3")


# ======================================================================================================== r15b: pre-review mutants (PREREVIEW-feedrelay.md)
# MED-3 (a): a POINTER holds no relation or operator between names (symbols and words), also when the lock row says POINTER
for nm, t in [("m1 >=", "`fundSplitU` ≥ `pCapNat`"), ("m1 >", "`coreFundCapUnits` > `fundSplitU` for one step"), ("<", "`pCapNat` < `fundSplitU`"),
              ("=", "`pCapNat` = `fundSplitU`"), ("<=", "`pCapNat` ≤ `fundSplitU`"), ("neq", "`pCapNat` ≠ `fundSplitU`"),
              ("plus", "`pCapNat` + `fundSplitU`"), ("exceeds", "`fundSplitU` exceeds `pCapNat`"), ("below", "`fundSplitU` below `pCapNat`"),
              ("more than", "`fundSplitU` more than `pCapNat`"), ("at least", "`fundSplitU` at least `pCapNat`"), ("equals", "`fundSplitU` equals `pCapNat`"),
              ("ascii >=", "`fundSplitU` >= `pCapNat`"), ("glued", "`fundSplitU`≥`pCapNat`"), ("never", "`fundSplitU` never `pCapNat`")]:
    must_fail("R15b-M3a POINTER " + nm, with_row(TS, "POINTER", t), "pointer holds names")
    must_fail("R15b-M3a POINTER (Lean) " + nm, with_row(FR, "POINTER", t), "pointer holds names")
must_pass("R15b-M3a control: two names, a spec cite", with_row(TS, "POINTER", "`fundRunB_gap_le`, `grow_le_one` (spec §Theorems R-GAP, R-GROW)"))
# MED-3 (b): `regen` never assigns a class; a new line is UNCLASSIFIED and the check fails until a person classes it
def regen_check(f, text):
    errs, ncls, present, reg, ctx, count = chk.check(ROOT, texts={f: orig[f] + text})
    rows, nd = chk.regen_rows(present, count, reg)
    lk = []
    for i, r in enumerate(rows[1:]):
        c = r.split("\t"); lk.append((i + 2, c[0], c[1], c[3], int(c[2])))
    return chk.check(ROOT, texts={f: orig[f] + text}, lock_override=(lk, []))[0], rows, nd
for nm, f, ln in [("m1b pointer-shaped", TS, "\n// `coreFundCapUnits` > `fundSplitU` for one step\n"), ("pure pointer", TS, "\n// Theorems: `fundRunB_gap_le` (spec §Theorems R-GAP).\n"),
                  ("FC-shaped", TS, "\n// [FC-1] `pCap_zero_below_G`: if `dt * (oldP * mf) < FUND_DEN_NAT`, then `pCapNat oldP mf dt = 0` always.\n"),
                  ("plain-shaped", FR, "\n-- The relay settles more for holders than Core alone does.\n"), ("lean string", SIM, "\ndef zzS : String := \"relay pays more than Core\"\n")]:
    e, rows, nd = regen_check(f, ln)
    must_fail("R15b-M3b regen " + nm + ": UNCLASSIFIED fails", e, "UNCLASSIFIED")
    n += 1
    if nd < 1 or not any(r.split("\t")[1] == "UNCLASSIFIED" for r in rows): bad.append(f"R15b-M3b regen {nm}: no UNCLASSIFIED row written")
must_fail("R15b-M3b a DRAFT row still fails", run(lock=[(f, ("DRAFT" if (f, t) == (f0, t0) else c), t) for f, c, t in LOCKROWS]), "DRAFT")
# MED-5 (e): a registered line copied to a new place changes its occurrence count; the lock must say so
pl = [(f, t) for f, c, t in LOCKROWS if c == "PLAIN" and f == TS and t.startswith("Mirror of Lean `pCapNat`")][0]
must_fail("R15b-M5 m2 PLAIN line copied above another declaration", run(texts={TS: orig[TS].replace("export const fundingGapSlots", "// " + pl[1] + "\nexport const fundingGapSlots", 1)}), "occurs 2 times")
must_fail("R15b-M5 FC-1 line copied", run(texts={TS: orig[TS] + "\n// " + FC1 + "\n"}), "occurs 2 times")
FC3STR = [t for f, c, t in LOCKROWS if c == "FC-3" and f == SIM][0][4:]
must_fail("R15b-M5 Lean string copied", run(texts={SIM: orig[SIM] + "\ndef zzS (ge : Bool) : String := s!\"" + FC3STR + "\"\n"}), "occurs 2 times")
cp = [(f, t) for (f, t), v in ORIGCOUNT.items() if v >= 2 and f == FR][0]
must_fail("R15b-M5 lock says 1, the file has 2", run(lock=[(f, c, t, 1) for f, c, t in LOCKROWS]), "occurs 2 times")
must_fail("R15b-M5 lock says 2, the file has 1 (a deleted copy)", run(lock=[(f, c, t, 2) for f, c, t in LOCKROWS if (f, t) == (f0, t0)] + [r for r in LOCKROWS if (r[0], r[2]) != (f0, t0)]), "the lock says 2")
cpy = TS + "\n// " + pl[1] + "\n"
rows_after_copy = regen_check(TS, "\n// " + pl[1] + "\n")
n += 1
if not any(r.split("\t")[2] == "2" and pl[1] in r for r in rows_after_copy[1]): bad.append("R15b-M5 regen after a copy does not write the count 2 (the lock diff must show it)")
e, rows, nd = regen_check(TS, "")
n += 1
if e: bad.append(f"R15b-M5 regen on the unchanged tree fails: {e[:2]}")
# MED-4 (c)/(d): allow-list rows
def add_row(row):
    return spec_edit(lambda s: s.replace("\n\n### Conflict with Toly's AMM", "\n" + row + "\n\n### Conflict with Toly's AMM", 1))
HGC = "growOf c a (fundCapNat (b / FUND_DEN_NAT) maxAllowed (stepNat oldP target maxAllowed (reserveOf (ceilK (b / FUND_DEN_NAT)) (ceilK ((c + a) / FUND_DEN_NAT)) maxAllowed))) ≤ 1"
HG = "| FC-4 | %s | thm:held_landing_grow | %s | `" + HGC + "` |"
HA, HF = "(hab : a ≤ b)", "(hf : 2 * ceilK (b / FUND_DEN_NAT) ≤ maxAllowed)"
SA, SF = "a ≤ b", "2 * ceilK (b / FUND_DEN_NAT) ≤ maxAllowed"
must_fail("R15b-M4d m6 theorem row quotes only (hab) and adds a claim", run(tmp_edit=add_row(HG % ("`held_landing_grow`: if `" + SA + "`, then `" + HGC + "`, so every landing leaves at most 1 unit unpaid.", "`" + HA + "`; spec §Theorems R2"))), "every hypothesis")
must_fail("R15b-M4d m6 sentence adds words around the conclusion", run(tmp_edit=add_row(HG % ("`held_landing_grow`: if `" + SA + "` and `" + SF + "`, then `" + HGC + "`, so every landing leaves at most 1 unit unpaid.", "`" + HA + "`; `" + HF + "`; spec §Theorems R2"))), "not the template")
must_fail("R15b-M4d premises quote one of two hypotheses, sentence matches the partial set", run(tmp_edit=add_row(HG % ("`held_landing_grow`: if `" + SA + "`, then `" + HGC + "`.", "`" + HA + "`; spec §Theorems R2"))), "every hypothesis")
must_fail("R15b-M4d sentence drops a hypothesis though the premises quote both", run(tmp_edit=add_row(HG % ("`held_landing_grow`: if `" + SA + "`, then `" + HGC + "`.", "`" + HA + "`; `" + HF + "`; spec §Theorems R2"))), "not the template")
ok4 = run(tmp_edit=add_row(HG % ("`held_landing_grow`: if `" + SA + "` and `" + SF + "`, then `" + HGC + "`.", "`" + HA + "`; `" + HF + "`; spec §Theorems R2")))
must_pass("R15b-M4d control: the full template for held_landing_grow has no row error", [e for e in ok4 if e.startswith("FC-4:") and "not used" not in e])
must_fail("R15b-M4d FC-1 premises drop the hypothesis binder", run(tmp_edit=spec_edit(lambda s: s.replace("`(h : dt * (oldP * mf) < FUND_DEN_NAT)`;", ""))), "every hypothesis")
must_fail("R15b-M4d FC-1 premises quote a binder that is not one", run(tmp_edit=spec_edit(lambda s: s.replace("`(h : dt * (oldP * mf) < FUND_DEN_NAT)`;", "`(h : dt * (oldP * mf) < FUND_DEN_NAT)`; `(oldP mf dt : Nat)`;", 1))), "not a hypothesis binder")
must_fail("R15b-M4d FC-1 sentence with extra words", run(tmp_edit=spec_edit(lambda s: s.replace("then `pCapNat oldP mf dt = 0`. | thm:pCap_zero_below_G", "then `pCapNat oldP mf dt = 0`, on every market. | thm:pCap_zero_below_G"))), "not the template")
# MED-4 (c): a row: row quotes the exact assertion from the sim; the sentence is `<id>: <assertion>`
A3 = "relay paid >= Core alone paid on every row"
spec_fc3 = [l for l in open(os.path.join(ROOT, SPEC), encoding="utf-8").read().split("\n") if l.startswith("| FC-3 |")][0]
def fc3(sent, ass=A3, ref="row:G8X"):
    new = f"| FC-3 | {sent} | {ref} | the 128 rows only | `{ass}` |"
    return spec_edit(lambda s: s.replace(spec_fc3, new, 1))
must_fail("R15b-M4c m5 FC-3 sentence claims dominance on every market", run(tmp_edit=fc3("The relay always collects at least what Core alone collects, on every market.")), "not the template")
must_fail("R15b-M4c FC-3 sentence adds scope words", run(tmp_edit=fc3("G8X: " + A3 + ", on any market")), "not the template")
must_fail("R15b-M4c FC-3 assertion not in the sim", run(tmp_edit=fc3("G8X: relay paid >= Core alone paid on every market", "relay paid >= Core alone paid on every market")), "not on one sim/e2e")
must_fail("R15b-M4c FC-3 row id with the assertion of another row", run(tmp_edit=fc3("FAR-EDGE: " + A3, ref="row:FAR-EDGE")), "not on one sim/e2e")
must_fail("R15b-M4c FC-3 two references", run(tmp_edit=fc3("G8X: " + A3, ref="row:G8X, thm:pCap_zero_below_G")), "exactly one reference")
must_fail("R15b-M4c FC-3 sim string without the assertion", run(texts={SIM: orig[SIM].replace(A3, "relay paid vs Core alone paid on every row", 1)}), "not registered")
must_fail("R15b-M4c FC-3 sim string class without the assertion", run(texts={SIM: orig[SIM].replace(A3, "relay paid vs Core alone paid on every row", 1)},
          lock=[(f, c, (t.replace(A3, "relay paid vs Core alone paid on every row") if c == "FC-3" and f == SIM else t)) for f, c, t in LOCKROWS]), "quoted assertion")
must_pass("R15b-M4c control: the FC-3 row as committed", run())
# Lean string literals (r15b): registered by text; a raw string does not hide a trailing comment
ins("R15b-LS new Lean string of 3+ words", SIM, "\ndef zzS : String := \"The relay pays more than Core.\"\n", "STR The relay pays more than Core.")
ins("R15b-LS new interpolated string", SIM, "\ndef zzS (q : Bool) : String := s!\"relay {if q then \"always pays\" else \"x\"} at least Core\"\n", "always pays")
ins("R15b-LS m3 sim output string rewritten", SIM, "\ndef zzS : String := \"the relay always pays at least what Core would pay, on every market\"\n", "the relay always pays at least what Core would pay")
must_fail("R15b-LS m3 sim assertion string edited in place", run(texts={SIM: orig[SIM].replace(A3, "the relay always pays at least what Core would pay, on every market", 1)}), "not registered")
ins("R15b-LS m8 raw string hides nothing", FR, "\ndef zzR : String := r#\"x\"y\"# -- The relay never leaves funding unpaid.\n", "The relay never leaves funding unpaid")
ins("R15b-LS m8 raw string, comment on the next line", FR, "\ndef zzR : String := r\"x\\\"\n-- The relay never leaves funding unpaid.\n", "The relay never leaves funding unpaid")
must_fail("R15b-LS a string registered PLAIN", run(texts={SIM: orig[SIM] + "\ndef zzS : String := \"a b c\"\n"}, lock=LOCKROWS + [(SIM, "PLAIN", "STR a b c")]), "class OUTPUT")
must_fail("R15b-LS a comment registered OUTPUT", run(texts={TS: orig[TS] + "\n// a b c\n"}, lock=LOCKROWS + [(TS, "OUTPUT", "a b c")]), "class OUTPUT is for Lean string")
must_fail("R15b-LS OUTPUT string sets relay against Core", run(texts={SIM: orig[SIM] + "\ndef zzS : String := \"relay paid more than Core alone\"\n"}, lock=LOCKROWS + [(SIM, "OUTPUT", "STR relay paid more than Core alone")]), "against Core")
must_fail("R15b-LS OUTPUT with the FC-3 assertion outside the row", run(texts={SIM: orig[SIM] + "\ndef zzS : String := \"relay paid >= Core alone paid on every market\"\n"}, lock=LOCKROWS + [(SIM, "OUTPUT", "STR relay paid >= Core alone paid on every market")]), "against Core")
must_pass("R15b-LS an output label registered OUTPUT", run(texts={SIM: orig[SIM] + "\ndef zzS : String := \"scenario label with three words\"\n"}, lock=LOCKROWS + [(SIM, "OUTPUT", "STR scenario label with three words")]))
# disclosed limits (the lock does not see these; a person reads the PLAIN list and the spec diff)
must_fail("R17-2 1-word TS string (was LIMIT m3: passed before r17)", run(texts={TS: orig[TS] + "\nexport const zzLabel = \"always-pays-in-full\";\n"}), "not registered")
must_fail("R17-2 2-word TS string (was LIMIT m3: passed before r17)", run(texts={TS: orig[TS] + "\nexport const zzLabel2 = \"never underpays\";\n"}), "not registered")
must_pass("LIMIT spec text outside the allow-list section (m7)", run(tmp_edit=spec_edit(lambda s: s.replace("No per-maxMove lag figure is claimed.", "No per-maxMove lag figure is claimed. The relay always pays at least what Core pays, on any market.", 1))))
must_pass("LIMIT PLAIN claim with no funding word, registered by a person (m9)", run(texts={TS: orig[TS] + "\n// The relay settles more for holders than Core alone does, on every market.\n"},
          lock=LOCKROWS + [(TS, "PLAIN", "The relay settles more for holders than Core alone does, on every market.")]))

# ======================================================================================================== r16 (spec audit r15 findings #2, #5, #6, #7, #8)
CL2 = "The relay never leaves funding unpaid."
# #2: a `/` after `x!`, `x++`, `x--` is a division, not a regex that closes in a trailing `//` comment; the `)` of `if (...)` is followed by a regex
for nm, src in [("non-null assertion x! / 2", "const zzN = (zzx as number)! / 2; // CL"), ("postfix ++", "let zzI = 1; zzI++ / 2; // CL"),
                ("postfix --", "let zzI = 1; zzI-- / 2; // CL"), ("x! / y! on one line", "const zzN = zza! / zzb!; // CL"),
                ("control: division after a call", "const zzC = f(1) / 3; // CL"), ("control: division after a parenthesis", "const zzP = (1 + 2) / 3; // CL"),
                ("regex after if (...)", "if (zzc) /\"/.test(zzs); // CL"), ("regex after while (...)", "while (zzc) /\"/.test(zzs); // CL"),
                ("regex after for (...)", "for (;;) /\"/.test(zzs); // CL"), ("regex after a comment", "const zzR = /* c */ /\"/; // CL")]:
    ins("R16-2 ts " + nm, TS, "\n" + src.replace("CL", CL2) + "\n", CL2)
must_entries("R16-2 LEX ts x! division then comment", "x.ts", "const r = x! / 2; // a b c\n", ["a b c"])
must_entries("R16-2 LEX ts x++ division then comment", "x.ts", "let r = 1; r++ / 2; // a b c\n", ["a b c"])
must_entries("R16-2 LEX ts x-- division then comment", "x.ts", "let r = 1; r-- / 2; // a b c\n", ["a b c"])
must_entries("R16-2 LEX ts x!/y! division", "x.ts", "const r = x! / y!; // a b c\n", ["a b c"])
must_entries("R16-2 LEX ts regex after if paren", "x.ts", "if (c) /\"/.test(s); // a b c\n", ["REGEX /\"/", "a b c"])
must_entries("R16-2 LEX ts regex after prefix !", "x.ts", "const r = !/x/.test(s); // a b c\n", ["REGEX /x/", "a b c"])
must_entries("R16-2 LEX ts regex after prefix ++ operand", "x.ts", "let r = ++n / 2; // a b c\n", ["a b c"])
must_entries("R16-2 LEX ts division after ) of a call", "x.ts", "const r = f(a) / 2; // a b c\n", ["a b c"])
must_entries("R16-2 LEX ts regex after return", "x.ts", "function f() { return /\"/.test(s); } // a b c\n", ["REGEX /\"/", "a b c"])
# #5: the heading of the allow-list section and every sub-heading in it are prose of the section
must_fail("R16-5 sub-heading in the allow-list section hides a claim", run(tmp_edit=spec_edit(lambda s: s.replace("\n\n### Conflict with Toly's AMM", "\n\n#### Notes\n" + CL2 + "\n\n### Conflict with Toly's AMM", 1))), "not registered")
must_fail("R16-5 a sub-heading is itself registered", run(tmp_edit=spec_edit(lambda s: s.replace("\n\n### Conflict with Toly's AMM", "\n\n#### The relay pays at least Core\n\n### Conflict with Toly's AMM", 1))), "The relay pays at least Core")
must_fail("R16-5 the section heading edited", run(tmp_edit=spec_edit(lambda s: s.replace("### Funding-claim allow-list (PROC-040 v2,", "### Funding-claim allow-list: the relay never leaves funding unpaid (PROC-040 v2,", 1))), "not registered")
# #6: the lock keys include the position order of a file: two registered lines swapped fail
def swap_lines(src, rx, gap=30):
    sl = src.split("\n"); cand = [i for i, l in enumerate(sl) if re.fullmatch(rx, l.strip())]
    i = cand[0]; j = next(k for k in cand if k >= i + gap and sl[k].strip() != sl[i].strip())
    sl[i], sl[j] = sl[j], sl[i]; return "\n".join(sl)
SW_TS = swap_lines(orig[TS], r"/\*\* [^*]+ \*/")
must_fail("R16-6 two TS docstrings swapped", run(texts={TS: SW_TS}), "order of the prose lines")
SW_FR = swap_lines(orig[FR], r"/-- [^\n]+ -/", 200)
must_fail("R16-6 two Lean docstrings swapped", run(texts={FR: SW_FR}), "order of the prose lines")
SW_LN = swap_lines(orig[SIM], r"-- [^\n]+", 50)
must_fail("R16-6 two Lean line comments swapped", run(texts={SIM: SW_LN}), "order of the prose lines")
must_fail("R16-6 a lock row moved", run(lock=[r for r in LOCKROWS[1:] if r[0] == FR][:1] + LOCKROWS[:1] + [r for r in LOCKROWS if r not in LOCKROWS[:1] + [r for r in LOCKROWS[1:] if r[0] == FR][:1]]), "order of the prose lines")
must_pass("R16-6 control: the unchanged files in lock order", run())
# #7: FC rows
HEAD3 = "theorem zzCapPos (oldP : Nat) (Hv : Valid oldP) (h : oldP < 5) : oldP ≤ 5 := by\n  sorry\n"
HEAD4 = "theorem zzCapInst (p : Nat) [Fact (0 < p)] (h : p < 5) : p ≤ 5 := by\n  sorry\n"
def add_thm(code, row):
    def e(t):
        pf = os.path.join(t, FR); s0 = open(pf, encoding="utf-8").read()
        open(pf, "w", encoding="utf-8").write(s0 + "\ndef Valid (x : Nat) : Prop := True\n" + code)
        add_row(row)(t)
    return e
NOID = "no §Theorems id, stated by its own Lean signature"
must_fail("R16-7 capitalised Prop binder (Hv : Valid oldP) not quoted", run(tmp_edit=add_thm(HEAD3, "| FC-4 | `zzCapPos`: if `oldP < 5`, then `oldP ≤ 5`. | thm:zzCapPos | `(h : oldP < 5)`; " + NOID + " | `oldP ≤ 5` |")), "every hypothesis of zzCapPos")
must_fail("R16-7 instance binder [Fact (0 < p)] not quoted", run(tmp_edit=add_thm(HEAD4, "| FC-4 | `zzCapInst`: if `p < 5`, then `p ≤ 5`. | thm:zzCapInst | `(h : p < 5)`; " + NOID + " | `p ≤ 5` |")), "every hypothesis of zzCapInst")
ok7 = run(tmp_edit=add_thm(HEAD3 + HEAD4, "| FC-4 | `zzCapPos`: if `Valid oldP` and `oldP < 5`, then `oldP ≤ 5`. | thm:zzCapPos | `(Hv : Valid oldP)`; `(h : oldP < 5)`; " + NOID + " | `oldP ≤ 5` |"))
must_pass("R16-7 control: the full template for a capitalised Prop binder has no FC-4 row error", [e for e in ok7 if e.startswith("FC-4:") and "not used" not in e])
ok7b = run(tmp_edit=add_thm(HEAD4, "| FC-4 | `zzCapInst`: if `[Fact (0 < p)]` and `p < 5`, then `p ≤ 5`. | thm:zzCapInst | `[Fact (0 < p)]`; `(h : p < 5)`; " + NOID + " | `p ≤ 5` |"))
must_pass("R16-7 control: the full template for an instance binder has no FC-4 row error", [e for e in ok7b if e.startswith("FC-4:") and "not used" not in e])
SIMX = "; rows ok {"
must_fail("R16-7 FC-3 Lean string with extra claim text", run(texts={SIM: orig[SIM].replace(SIMX, "; the relay never underpays holders" + SIMX, 1)},
          lock=[(f, c, (t.replace(SIMX, "; the relay never underpays holders" + SIMX) if c == "FC-3" and f == SIM else t)) for f, c, t in LOCKROWS]), "beyond the row id")
must_fail("R16-7 free prose in the premises cell of a theorem row", run(tmp_edit=spec_edit(lambda s: s.replace("`(h : dt * (oldP * mf) < FUND_DEN_NAT)`;", "`(h : dt * (oldP * mf) < FUND_DEN_NAT)`; Core-inherent (no relay choice);", 1))), "prose outside")
must_fail("R16-7 free prose in the premises cell of a row", run(tmp_edit=spec_edit(lambda s: s.replace("(G8X, sim)\" only |", "(G8X, sim)\" only; Core alone pays 0 on all of them, so this cannot fail there |", 1))), "premises cell of a row")
must_fail("R16-7 row premises cell names no item of the spec", run(tmp_edit=spec_edit(lambda s: s.replace("the 128 named rows of \"Funding at Core's speed limit (G8X, sim)\" only", "the 128 named rows of \"All markets\" only", 1))), "no bold item label")
# ---- council lean-feedrelay-r16 #2 (r19: markdown-it decides what a heading is): `#` + space / tab / end of line; U+00A0 is not one
def unit(name, ok, what=""):
    global n; n += 1
    if not ok: bad.append(f"{name}: {what}")
def heads(md): return chk.spec_model(ROOT, md).heads
unit("R16b-2 heading: `# x` is a heading", heads("# x\n") == ["x"])
unit("R16b-2 heading: `#` + tab is a heading", heads("##\tx\n") == ["x"])
unit("R16b-2 heading: `#` + U+00A0 is NOT a heading", heads("#\u00a0x\n") == [])
unit("R16b-2 heading: `#` + U+2003 is NOT a heading", heads("#\u2003x\n") == [])
unit("R16b-2 heading: 7 `#` is NOT a heading", heads("####### x\n") == [])
unit("R16b-2 heading: an indented code line is NOT a heading (and is refused)", heads("    # x\n") == [] and bool(chk.spec_model(ROOT, "    # x\n").struct))
unit("R16b-2 heading: `#x` is NOT a heading", heads("#x\n") == [])
FC3L = spec_fc3
NBF = "#\u00a0FC-3b | G8X: the relay never leaves funding unpaid on any market | row:G8X | all markets | `relay paid >= Core alone paid on every row` |"
NBR = "| FC-4 | The relay always pays at least what Core alone pays, on every market. | thm:pCap_unfundable | none | `true` |"
must_fail("R16b-2 NBSP pseudo-heading then an FC row (P1): the rows stay in the section and are not registered", run(tmp_edit=spec_edit(lambda s_: s_.replace(FC3L + "\n", FC3L + "\n" + NBF + "\n" + NBR + "\n", 1))), "not registered")
must_fail("R16b-2 NBSP pseudo-heading alone is a section line, not a heading", run(tmp_edit=spec_edit(lambda s_: s_.replace(FC3L + "\n", FC3L + "\n" + NBF + "\n", 1))), "not registered")
# ---- #3: a `structure ... : Prop` is a premise, not data; an ambiguous short name fails
must_fail("R16b-3 FC-4 drip_le without (hd : DripOk num den) (P2)", run(tmp_edit=add_row("| FC-4 | `drip_le`: `(dripShare x num den).toNat ≤ x.toNat ∧ (x - dripShare x num den).toNat = x.toNat - (dripShare x num den).toNat`. | thm:drip_le | " + NOID + " | `(dripShare x num den).toNat ≤ x.toNat ∧ (x - dripShare x num den).toNat = x.toNat - (dripShare x num den).toNat` |")), "every hypothesis of drip_le")
DC = "(dripShare x num den).toNat ≤ x.toNat ∧ (x - dripShare x num den).toNat = x.toNat - (dripShare x num den).toNat"
okd = run(tmp_edit=add_row("| FC-4 | `drip_le`: if `DripOk num den`, then `" + DC + "`. | thm:drip_le | `(hd : DripOk num den)`; " + NOID + " | `" + DC + "` |"))
must_pass("R16b-3 control: the full template for drip_le has no FC-4 row error", [e for e in okd if e.startswith("FC-4:") and "not used" not in e])
dh = getattr(chk, "data_heads", None)
unit("R16b-3 data_heads: a Prop structure (DripOk) is not data", dh is not None and "DripOk" not in dh(ROOT) and "PlanOk" not in dh(ROOT) and "Inv" not in dh(ROOT), "DripOk / PlanOk / Inv counted as data")
def add_decl(code):
    def e(t):
        pf = os.path.join(t, FR); s0 = open(pf, encoding="utf-8").read(); open(pf, "w", encoding="utf-8").write(s0 + "\n" + code)
    return e
PROPS = "structure zzPOk (n : Nat) : Prop where\n  le : n ≤ 5\ninductive zzPInd (n : Nat) : Prop where\n  | mk : n ≤ 5 → zzPInd n\nclass zzPCls (n : Nat) : Prop where\n  le : n ≤ 5\ntheorem zzPT (n : Nat) (hp : zzPOk n) (hi : zzPInd n) (hc : zzPCls n) : n ≤ 5 := hp.le\n"
def add_decl_row(code, row):
    def e(t): add_decl(code)(t); add_row(row)(t)
    return e
must_fail("R16b-3 structure : Prop premise dropped from an FC-4 row", run(tmp_edit=add_decl_row(PROPS, "| FC-4 | `zzPT`: `n ≤ 5`. | thm:zzPT | " + NOID + " | `n ≤ 5` |")), "every hypothesis of zzPT")
must_fail("R16b-3 inductive : Prop premise dropped (only the structure quoted)", run(tmp_edit=add_decl_row(PROPS, "| FC-4 | `zzPT`: if `zzPOk n`, then `n ≤ 5`. | thm:zzPT | `(hp : zzPOk n)`; " + NOID + " | `n ≤ 5` |")), "every hypothesis of zzPT")
okp = run(tmp_edit=add_decl_row(PROPS, "| FC-4 | `zzPT`: if `zzPOk n` and `zzPInd n` and `zzPCls n`, then `n ≤ 5`. | thm:zzPT | `(hp : zzPOk n)`; `(hi : zzPInd n)`; `(hc : zzPCls n)`; " + NOID + " | `n ≤ 5` |"))
must_pass("R16b-3 control: all three Prop premises quoted", [e for e in okp if e.startswith("FC-4:") and "not used" not in e])
DATAS = "structure zzDat (n : Nat) where\n  v : Nat\ntheorem zzDT (d : zzDat 1) (h : d.v < 5) : d.v ≤ 5 := Nat.le_of_lt h\n"
okq = run(tmp_edit=add_decl_row(DATAS, "| FC-4 | `zzDT`: if `d.v < 5`, then `d.v ≤ 5`. | thm:zzDT | `(h : d.v < 5)`; " + NOID + " | `d.v ≤ 5` |"))
must_pass("R16b-3 control: a data structure binder is not a premise", [e for e in okq if e.startswith("FC-4:") and "not used" not in e])
must_fail("R16b-3 thm: short name split_conserves is ambiguous (Launcher / LongTailVault)", run(tmp_edit=add_row("| FC-4 | `split_conserves`: if `bps ≤ 10_000`, then `protocolShareNat avail bps ≤ avail ∧ protocolShareNat avail bps + creatorShareNat avail bps = avail`. | thm:split_conserves | `(hbps : bps ≤ 10_000)`; " + NOID + " | `protocolShareNat avail bps ≤ avail ∧ protocolShareNat avail bps + creatorShareNat avail bps = avail` |")), "ambiguous")
def add_dup(t):
    for rel in (FR, VER):
        pf = os.path.join(t, rel); s0 = open(pf, encoding="utf-8").read(); open(pf, "w", encoding="utf-8").write(s0 + "\ntheorem zzDup (n : Nat) (h : n < 5) : n ≤ 5 := Nat.le_of_lt h\n")
def add_dup_row(t): add_dup(t); add_row("| FC-4 | `zzDup`: if `n < 5`, then `n ≤ 5`. | thm:zzDup | `(h : n < 5)`; " + NOID + " | `n ≤ 5` |")(t)
must_fail("R16b-3 thm: a short name declared in two files is ambiguous", run(tmp_edit=add_dup_row), "ambiguous")
def add_one_row(t): add_decl(code="theorem zzDup (n : Nat) (h : n < 5) : n ≤ 5 := Nat.le_of_lt h\n")(t); add_row("| FC-4 | `zzDup`: if `n < 5`, then `n ≤ 5`. | thm:zzDup | `(h : n < 5)`; " + NOID + " | `n ≤ 5` |")(t)
okr = run(tmp_edit=add_one_row)
must_pass("R16b-3 control: one declaration of the name resolves", [e for e in okr if e.startswith("FC-4:") and "not used" not in e])
# ---- #6: output_claim reads `BELOW-CORE` (case-insensitive Core, no `relay` word needed, nested literals of a hole kept)
oc = chk.output_claim
G8T = "G8 SWEEP (named rows; lump then 0 at Core's speed limit): {String.intercalate \"; \" rows}{if ge then \"\" else \" BELOW-CORE\"}"
unit("R16b-6 output_claim: the G8 SWEEP template is caught", oc(G8T), "not caught")
unit("R16b-6 output_claim: `below core alone` without the word relay", oc("paid below core alone on 3 rows"), "not caught")
unit("R16b-6 output_claim: BELOW-CORE in a hole alone", oc("rows ok {if ge then \"\" else \" BELOW-CORE\"}"), "not caught")
unit("R16b-6 control: a label without an ordering word", not oc("scenario label with three words about Core alone"), "caught")
unit("R16b-6 control: hole code is not text", not oc("rows {if core > below then 1 else 2} ok"), "caught")
unit("R16b-6 control: an ordering word without Core", not oc("rows below the band edge"), "caught")
must_fail("R16b-6 the G8 SWEEP sim string registered OUTPUT is refused", run(lock=[(f, ("OUTPUT" if (c == "FC-5" and f == SIM) else c), t) for f, c, t in LOCKROWS]), "against Core")
# #8: strip equality (comment-stripped sources == the base pin) is a check of its own
sc = getattr(chk, "strip_check", None)
def strip_t(name, fn, want_fail, frag=None):
    global n
    if sc is None: n += 1; bad.append(f"{name}: strip_check does not exist"); return
    (must_fail if want_fail else must_pass)(name, fn(), *([frag] if want_fail else []))
strip_t("R16-8 strip-check on the tree", lambda: sc(ROOT), False)
strip_t("R16-8 strip-check: a comment-only change passes", lambda: sc(ROOT, texts={TS: orig[TS] + "\n// a comment\n", FR: orig[FR] + "\n-- a comment\n"}), False)
strip_t("R16-8 strip-check: a Lean code change", lambda: sc(ROOT, texts={FR: orig[FR].replace("def CARRY_MAX_UNITS : UInt64 := 0x8000000", "def CARRY_MAX_UNITS : UInt64 := 0x8000001", 1)}), True, "code changed")
strip_t("R16-8 strip-check: a TS code change", lambda: sc(ROOT, texts={TS: orig[TS].replace("MIN_MOVE_BPS = 2n", "MIN_MOVE_BPS = 3n", 1)}), True, "code changed")
strip_t("R16-8 strip-check: a sim string change", lambda: sc(ROOT, texts={SIM: orig[SIM].replace("G8X SWEEP", "G8X SWEEP2", 1)}), True, "code changed")
strip_t("R16-8 strip-check: code hidden behind a TS x!/ regex misread", lambda: sc(ROOT, texts={TS: orig[TS] + "\nconst zzH = zzx! / 2; zzEvil(); // c\n"}), True, "code changed")

# ---- r17 (council r16 #2 / #7, r15-9b): invisible / separator characters, strings of any length, TS lexer == the TypeScript scanner
must_fail("R17-1 U+200B joins two words in a TS comment", run(texts={TS: orig[TS] + "\n// relay\u200bpays\n"}), "U+200B")
must_fail("R17-1 U+2028 inside a TS // comment (TS ends the line there)", run(texts={TS: orig[TS] + "\n// note\u2028zzEvil();\n"}), "U+2028")
must_fail("R17-1 U+2800 between words in a Lean comment", run(texts={FR: orig[FR] + "\n-- relay\u2800pays more\n"}), "U+2800")
must_fail("R17-1 U+00A0 in a Lean string", run(texts={SIM: orig[SIM] + "\ndef zzNb := \"a\u00a0b\"\n"}), "U+00A0")
must_fail("R17-1 U+00A0 after # in the spec (the r16 P1 pseudo-heading) is refused as a character", run(tmp_edit=spec_edit(lambda s_: s_ + "\n#\u00a0x\n")), "U+00A0")
must_fail("R17-1 U+000C (form feed, ASCII control) inside a TS comment", run(texts={TS: orig[TS] + "\n// relay\x0cpays\n"}), "U+000C")
must_fail("R17-1 U+FEFF anywhere in the spec", run(tmp_edit=spec_edit(lambda s_: s_.replace("## Purpose", "## Pur\ufeffpose", 1))), "U+FEFF")
must_fail("R17-6 U+034F (combining grapheme joiner, Mn) inside a TS comment word", run(texts={TS: orig[TS] + "\n// relay o\u034fverpays\n"}), "U+034F")
must_fail("R17-6 U+FE0F (variation selector, Mn) inside a Lean comment word", run(texts={FR: orig[FR] + "\n-- fund\ufe0fing is paid\n"}), "U+FE0F")
must_fail("R17-6 Cyrillic look-alike letter in a Lean string", run(texts={SIM: orig[SIM] + "\ndef zzCy := \"relay p\u0430ys more\"\n"}), "U+0430")
must_fail("R17-6 Greek alpha inside a word in the spec", run(tmp_edit=spec_edit(lambda s_: s_.replace("## Purpose", "## Purp\u03b1se", 1))), "U+03B1")
unit("R17-6 control: standalone alpha and the scope's math symbols pass the character rule", not getattr(chk, "invisible_chars", lambda *a_, **k_: ["no invisible_chars in this checker"])(ROOT, texts={FR: orig[FR] + "\n-- at \u03b1 = 0, \u2308(10\u2074 \u2212 \u03b1)\u00b7v/\u03b1\u2309 \u2264 x\n"}), "refused")
must_fail("R17-7 a Lean \\u{..} escape in a string", run(texts={SIM: orig[SIM] + '\ndef zzEsc := "relay o\\u{76}erpays"\n'}), "escape")
must_fail("R17-7 a TS \\x escape in a string", run(texts={TS: orig[TS] + '\nexport const zzEsc = "relay o\\x76erpays";\n'}), "escape")
# r18 (council r17 #8): the character rules on a REGISTERED line (file and lock edited together), so the old checker accepts the input and
# only the character rule refuses it
def reg_edit(f, old, new):
    assert orig[f].count(old) == 1, old
    rows = [(rf, c, t.replace(old, new) if rf == f and old in t else t) for rf, c, t in LOCKROWS]
    assert rows != LOCKROWS, old
    return run(texts={f: orig[f].replace(old, new)}, lock=rows)
must_fail("R18-8 U+200B inside a registered TS comment line (lock row edited too)", reg_edit(TS, "the range InitRelay mode 1 accepts", "the ra\u200bnge InitRelay mode 1 accepts"), "U+200B")
must_fail("R18-8 U+034F inside a registered Lean comment line (lock row edited too)", reg_edit(FR, "Rent-exempt minimum of the root", "Rent-exempt mi\u034fnimum of the root"), "U+034F")
must_fail("R18-8 Cyrillic letter in a registered Lean comment line (lock row edited too)", reg_edit(FR, "Rent-exempt minimum of the root", "Rent-exempt minimum of the r\u043eot"), "U+043E")
must_pass("R18-8 control: a registered line edited in file and lock together, ASCII only", reg_edit(TS, "the range InitRelay mode 1 accepts", "the range that InitRelay mode 1 accepts"))
must_fail("R17-2 a 1-word Lean string is registered", run(texts={SIM: orig[SIM] + "\ndef zzS1 := \"overpays\"\n"}), "not registered")
must_fail("R17-2 a 2-word Lean string is registered", run(texts={SIM: orig[SIM] + "\ndef zzS2 := \"relay overpays\"\n"}), "not registered")
must_fail("R17-2 a symbol-only Lean string is registered", run(texts={SIM: orig[SIM] + "\ndef zzS3 := \" >= \"\n"}), "not registered")
must_fail("R17-2 a 2-word TS string is registered", run(texts={TS: orig[TS] + "\nexport const zzT = \"always pays\";\n"}), "not registered")
must_fail("R17-2 a 1-word TS template literal is registered", run(texts={TS: orig[TS] + "\nexport const zzU = `overpays`;\n"}), "not registered")
xc = getattr(chk, "crosscheck", None)
def xc_t(name, src, want_fail):
    global n
    if xc is None: n += 1; bad.append(f"{name}: crosscheck does not exist"); return
    (must_fail if want_fail else must_pass)(name, xc(ROOT, texts={TS: src}), *(["lexer cross-check"] if want_fail else []))
xc_t("R17-3 cross-check on the tree", orig[TS], False)
xc_t("R17-3 `a.of / 2` then a // comment: the Python lexer reads a regex, TypeScript a division", orig[TS] + "\nexport const zzA = (a: { of: number }) => a.of / 2; // fund above cap\n", True)
xc_t("R17-3 `1./2` then a // comment", orig[TS] + "\nexport const zzB = 1./2; // fund above cap\n", True)
xc_t("R17-3 a plain division and comment (control)", orig[TS] + "\nexport const zzC = (q: number) => q / 2; // half\n", False)

# ---- r17 (r16 #3 class): a Prop structure whose `: Prop` is on the next line, and a Greek variable bound as a Prop, are premises
PROPML = "structure zzMl (n : Nat)\n    : Prop where\n  le : n ≤ 5\ntheorem zzMT (n : Nat) (hm : zzMl n) : n ≤ 5 := hm.le\n"
must_fail("R17-4 multi-line `structure .. \\n : Prop` premise dropped from an FC-4 row", run(tmp_edit=add_decl_row(PROPML, "| FC-4 | `zzMT`: `n ≤ 5`. | thm:zzMT | " + NOID + " | `n ≤ 5` |")), "every hypothesis of zzMT")
okm = run(tmp_edit=add_decl_row(PROPML, "| FC-4 | `zzMT`: if `zzMl n`, then `n ≤ 5`. | thm:zzMT | `(hm : zzMl n)`; " + NOID + " | `n ≤ 5` |"))
must_pass("R17-4 control: the multi-line Prop premise quoted", [e for e in okm if e.startswith("FC-4:") and "not used" not in e])
GREEK = "theorem zzGT {α : Prop} (n : Nat) (ha : α) (h : n < 5) : n ≤ 5 := Nat.le_of_lt h\n"
must_fail("R17-4 Greek Prop variable premise `(ha : α)` dropped", run(tmp_edit=add_decl_row(GREEK, "| FC-4 | `zzGT`: if `n < 5`, then `n ≤ 5`. | thm:zzGT | `(h : n < 5)`; " + NOID + " | `n ≤ 5` |")), "every hypothesis of zzGT")

# ---- r17: labelled ```lean blocks of the spec are verbatim copies of the source (CI `blocks`, inside `check`)
must_fail("R17-5 an edited hypothesis inside a verbatim spec block", run(tmp_edit=spec_edit(lambda s_: s_.replace("(h : base < (premAbs - dead) * mult / 10_000)", "(h : base ≤ (premAbs - dead) * mult / 10_000)", 1))), "not the source text")
must_fail("R17-5 a stale block label (line moved)", run(tmp_edit=spec_edit(lambda s_: s_.replace("`Companions/FeedRelay.lean:906`", "`Companions/FeedRelay.lean:907`", 1))), "not the source text")
must_fail("R17-5 an unlabelled ```lean block", run(tmp_edit=spec_edit(lambda s_: s_ + "\n```lean\ntheorem zz : True := trivial\n```\n")), "without a `file:line` label")


# ---- r18 (council r17 #1, #2, #7): spec Markdown forms the checker reads differently from the reader; strip keeps line breaks and columns
def spec_regen(fn):
    """spec edited in a temp tree, the lock regenerated from it with every new row PLAIN (a builder who registers the lines), then checked"""
    t = tempfile.mkdtemp(prefix="frspec-")
    try:
        import glob
        for d in ("Companions", "tests", "client", "docs", "ci", "e2e"): os.makedirs(os.path.join(t, d), exist_ok=True)
        for pat in ("Companions/*.lean", "tests/FeedRelay*.lean", "client/*.ts", "docs/feed-relay-spec.md", "ci/feedrelay-prose.tsv", "e2e/feedrelay-*.ts", "ci/feedrelay-code-hashes.txt"):
            for f in glob.glob(os.path.join(ROOT, pat)): shutil.copy(f, os.path.join(t, os.path.relpath(f, ROOT)))
        spec_edit(fn)(t)
        errs, ncls, present, reg, ctx, count = chk.check(t)
        rows, nd = chk.regen_rows(present, count, reg)
        lk = []
        for i, r in enumerate(rows[1:]):
            c = r.split("\t"); lk.append((i + 2, c[0], "PLAIN" if c[1] == "UNCLASSIFIED" else c[1], c[3], int(c[2])))
        return chk.check(t, lock_override=(lk, []))[0]
    finally: shutil.rmtree(t)
FC5 = next(l for l in orig_spec.split("\n") if l.startswith("| FC-5 |"))
FAKE = "| FC-6 | the relay never overpays funding | row:ZZ | none | never overpays |"
must_fail("R18-1 an HTML comment hides a heading inside the allow-list section (lock regenerated)", spec_regen(lambda s_: s_.replace(FC5, FC5 + "\n\n<!--\n## x\n-->\n\n" + FAKE, 1)), "html_block")
must_fail("R18-2 a plain ``` fence holds a heading inside the allow-list section (lock regenerated)", spec_regen(lambda s_: s_.replace(FC5, FC5 + "\n\n```\n## x\n```\n\n" + FAKE, 1)), "code fence")
F2B = "```lean\ntheorem relay_sign_neg (premAbs dead mult base cap : Nat)\n    (h : base < (premAbs - dead) * mult / 10_000) :\n"
F2BX = "theorem relay_sign_neg (premAbs dead mult base cap : Nat) :\n"
for nm, fence, close in [("~~~lean", "~~~lean", "~~~"), ("```lean4", "```lean4", "```"), ("``` lean", "``` lean", "```")]:
    must_fail(f"R18-3 a {nm} block with the F2b hypothesis deleted", spec_regen(lambda s_, fence=fence, close=close: s_.replace(F2B + "    (relayRate false premAbs dead mult base cap).1 = false\n```", fence + "\n" + F2BX + "    (relayRate false premAbs dead mult base cap).1 = false\n" + close, 1)), "code fence" if "lean4" in nm else "not the source text")
must_fail("R18-4 an HTML character entity (zero-width space) in the spec", spec_regen(lambda s_: s_.replace("## Purpose", "## Pur&#x200B;pose", 1)), "text_special")
unit("R19 a setext underline makes a heading that ENDS the allow-list section: the row after it is not an allow-list row", "FC-6" not in chk.spec_model(ROOT, orig_spec.replace(FC5, FC5 + "\n\nzz\n---\n\n" + FAKE, 1)).allow and "zz" in chk.spec_model(ROOT, orig_spec.replace(FC5, FC5 + "\n\nzz\n---\n\n" + FAKE, 1)).heads)
must_fail("R18-4 an indented code block with a theorem", spec_regen(lambda s_: s_.replace("## Purpose", "## Purpose\n\n    theorem zz (h : False) : 1 = 2 := h.elim\n", 1)), "code_block")
must_pass("R18-4 control: a nested list item indented 5 columns after a blank line", spec_regen(lambda s_: s_.replace("## Purpose", "## Purpose\n\n1. zz item\n\n     - zz nested item\n", 1)))
strip_t("R18-7 strip-check: a TS line break hidden in a block comment (`return/*LF*/ x`, ASI)", lambda: sc(ROOT, texts={TS: orig[TS].replace("\n  return maxStaleness > w", "\n  return/*\n*/ maxStaleness > w", 1)}), True, "code changed")
strip_t("R18-7 strip-check: a Lean line moved to another column behind a block comment", lambda: sc(ROOT, texts={FR: orig[FR].replace("\n  simp only [minFundDtOkNat, decide_eq_decide]; omega", "\n/-\n-/  simp only [minFundDtOkNat, decide_eq_decide]; omega", 1)}), True, "code changed")
STRIPF = getattr(chk, "strip_comments", None)
RET = "\n  return maxStaleness > w"
unit("R18-7 strip unit: `return/*LF*/ x` differs from `return x`", STRIPF is not None and STRIPF(TS, orig[TS]) != STRIPF(TS, orig[TS].replace(RET, "\n  return/*\n*/ maxStaleness > w", 1)), "equal")
unit("R18-7 strip unit: `return/*LF*/x` (no space) differs from `return x`", STRIPF is not None and STRIPF(TS, orig[TS]) != STRIPF(TS, orig[TS].replace(RET, "\n  return/*\n*/maxStaleness > w", 1)), "equal")
unit("R18-7 strip unit: a Lean line moved to another column behind a block comment", STRIPF is not None and STRIPF(FR, orig[FR]) != STRIPF(FR, orig[FR].replace("\n  simp only [minFundDtOkNat, decide_eq_decide]; omega", "\n/-\n-/  simp only [minFundDtOkNat, decide_eq_decide]; omega", 1)), "equal")
unit("R18-7 strip unit control: a comment-only change keeps the stripped text", STRIPF is not None and STRIPF(TS, orig[TS]) == STRIPF(TS, orig[TS].replace(RET, "\n  /* c */ return maxStaleness > w", 1).replace("\n  /* c */ return", "\n  return", 1) + "\n// c\n"), "differs")
strip_t("R18-7 control: a same-width comment added at the end of a code line passes", lambda: sc(ROOT, texts={TS: orig[TS].replace("\n  return maxStaleness > w ? maxStaleness - w : 0n;", "\n  return maxStaleness > w ? maxStaleness - w : 0n; /* c */", 1)}), False)

# ---- r19 (council r18 #1-#3, #6): the spec is read by markdown-it, node types are allow-listed, CR is refused, code blocks at any nesting are compared
def sm(src): return chk.spec_model(ROOT, src)
def refused(src, frag): return any(frag in e for e in sm(src).struct)
L293 = "`Companions/FeedRelay.lean:293`"
unit("R19-1 CR: a lone CR in the spec is refused (not read as a line end)", any("carriage return" in e for e in run(texts={SPEC: orig_spec.replace("## Purpose", "## Purpose\r", 1)})), "no CR error")
unit("R19-1 CR: CRLF line ends in the spec are refused", any("carriage return" in e for e in run(texts={SPEC: orig_spec.replace("\n", "\r\n")})), "no CR error")
SIMBAD = "if !r.ok then bad := bad + 1"
unit("R19-1 CR (r18 #1 repro): `--` + lone CR before the sim guard line is refused", SIMBAD in orig[SIM] and any("carriage return" in e for e in run(texts={SIM: orig[SIM].replace(SIMBAD, "--\r" + SIMBAD, 1)})), "no CR error")
unit("R19-1 CR: a CR in a Lean scoped file is refused", any("carriage return" in e for e in run(texts={FR: orig[FR] + "\r\n"})), "no CR error")
unit("R19-1 CR: a CR in the client is refused", any("carriage return" in e for e in run(texts={TS: orig[TS].replace("\n", "\r\n", 3)})), "no CR error")
unit("R19-1 CR: a NUL byte is refused", any("NUL" in e for e in run(texts={FR: orig[FR] + "\x00"})), "no NUL error")
unit("R19-1 CR: CR (U+000D) alone in a spec table row is refused", any("carriage return" in e for e in run(texts={SPEC: orig_spec.replace(FC5, FC5 + "\r\n" + FAKE, 1)})), "no CR error")
LISTFENCE = FC5 + "\n\n- ```lean\n  ## x\n  ```\n\n" + FAKE
must_fail("R19-2 (r18 #2 repro) a fence inside a list item hides a heading: the fence is a code block markdown-it sees; it has no label", spec_regen(lambda s_: s_.replace(FC5, LISTFENCE, 1)), "without a")
unit("R19-2 the allow-list section does NOT end inside a list-item fence: the fake row stays a section line (here: markdown-it reads `## x` as code)", "x" not in sm(orig_spec.replace(FC5, LISTFENCE, 1)).heads, "heading x seen")
_i = orig_spec.index(L293); F2BL = orig_spec[orig_spec.rfind("\n", 0, _i) + 1:]      # the whole line that carries the label, and the block after it
F2BL = F2BL[:F2BL.index("```\n", F2BL.index("```lean") + 7) + 4]
unit("R19-2 baseline: the F2b block with its label line parses as a labelled fence", L293 in F2BL.split("\n")[0], "label not found")
EDITED = F2BL.replace("    (h : base < (premAbs - dead) * mult / 10_000) :\n", "", 1)
def nest(block, pre): return pre + L293 + "\n" + "\n".join(pre + l if False else (("  " if pre == "- " else "> ") + l) for l in block[block.index("```lean"):].rstrip("\n").split("\n")) + "\n"
must_fail("R19-3 (r18 #3) a labelled ```lean block INSIDE A LIST ITEM with the F2b hypothesis deleted is compared with the source", spec_regen(lambda s_: s_.replace(F2BL, nest(EDITED, "- "), 1)), "not the source text")
must_pass("R19-3 control: the same list-item block, unedited, is compared and equal", [e for e in spec_regen(lambda s_: s_.replace(F2BL, nest(F2BL, "- "), 1)) if "FC-" not in e])
must_fail("R19-3 (r18 #3) a ```lean block inside a BLOCK QUOTE is refused (and compared)", spec_regen(lambda s_: s_.replace(F2BL, nest(EDITED, "> "), 1)), "blockquote_open")
unit("R19-3 the block-quote block is also COMPARED with the source (not only refused)", any("not the source text" in e for e in chk.spec_blocks(ROOT, {SPEC: orig_spec.replace(F2BL, nest(EDITED, "> "), 1)})[0]), "not compared")
must_fail("R19-3 (r18 #3) an indented block whose first line is list-shaped is a code block markdown-it sees", spec_regen(lambda s_: s_.replace("## Purpose", "## Purpose\n\n- a\n\n      theorem zz : 1 = 2 := h\n", 1)), "code_block")
must_fail("R19-4 (r18 #6) `- - -` is a thematic break", spec_regen(lambda s_: s_.replace(FC5, FC5 + "\n\n- - -\n\n" + FAKE, 1)), "hr")
for nm, ins_, frag in [("raw HTML block", "<div>zz</div>", "html_block"), ("inline HTML", "a <span>zz</span> b", "html_inline"), ("HTML comment inline", "a <!-- zz --> b", "html_inline"),
        ("backslash escape", "a \\# b", "text_special"), ("named entity", "a &amp; b", "text_special"), ("link with a hidden target", "[a](http://x.y)", "refused: only a link"), ("link with a title", "[http://x.y](http://x.y \"zz\")", "refused: only a link"),
        ("image", "![a](b)", "image"), ("link reference definition", "[zz]: http://x.y", "reference"), ("task list item", "- [ ] zz", "task list"),
        ("hard break", "a  \nb", "hardbreak"), ("strikethrough", "a ~~b~~ c", "s_open"), ("block quote", "> zz", "blockquote_open"), ("heading in a list item", "- ## zz", "inside another block"),
        ("table in a list item", "- | a | b |\n  |---|---|\n  | c | d |", "inside another block"), ("setext-free hr", "***", "hr"), ("tilde fence", "~~~\nzz\n~~~", "code fence"), ("lean4 fence", "```lean4\nzz\n```", "code fence"),
        ("fence without label", "```lean\nzz\n```", "without a")]:
    must_fail("R19-4 refused construct: " + nm, spec_regen(lambda s_, ins_=ins_: s_.replace("## Purpose", "## Purpose\n\n" + ins_ + "\n", 1)), frag)
must_pass("R19-4 control: an autolink, a bare URL and a link whose text is its target are accepted", [e for e in spec_regen(lambda s_: s_.replace("## Purpose", "## Purpose\n\n<http://x.y> and https://x.y and [http://x.y](http://x.y)\n", 1)) if "FC-" not in e])
must_pass("R19-4 control: a nested ordered / bullet list, bold and inline code are accepted", [e for e in spec_regen(lambda s_: s_.replace("## Purpose", "## Purpose\n\n1. a **b** `c`\n   - d\n     - e\n", 1)) if "FC-" not in e])
must_fail("R19-5 a table row with an extra (6th) cell is refused: GitHub drops it, the row text would hide it", spec_regen(lambda s_: s_.replace(FC5, FC5.rstrip() + " hidden claim |", 1)), "cells differ")
must_fail("R19-5 a heading hidden by an HTML comment cannot end the section: the comment is refused", spec_regen(lambda s_: s_.replace(FC5, FC5 + "\n\n<!-- ## x -->\n", 1)), "html_block")
unit("R19-6 Lean reader: a `--` inside a guillemet identifier is not a comment", chk.lean_classes("def \u00ab--\u00bb := 1\n").count("C") == 0, "comment seen")
HOLE = 'def s := s!"a{1 /- c -/}b"\n'
unit("R19-6 Lean reader: a comment inside an interpolation hole is a comment, the surrounding text is a string", chk.lean_classes(HOLE)[HOLE.index("/-")] == "C" and chk.lean_classes(HOLE)[HOLE.index('"a')] == "S", chk.lean_classes(HOLE))
unit("R19-6 Lean reader: `s!` is code, the quote starts the string", chk.lean_classes('s!"x"')[:5] == "TTSSS", chk.lean_classes('s!"x"'))
unit("R19-6 Lean reader: a `--` inside a string is not a comment", chk.lean_classes('def s := "--x"\n').count("C") == 0, "comment seen")
unit("R19-6 Lean reader: a raw string with hashes holds a quote and `--`", "C" not in chk.lean_classes('def s := r#"a"b--c"#\n'), "comment seen")
unit("R19-6 Lean reader: the character literal `\'\"\'` does not open a string", chk.lean_classes("def c := '\"'\n-- x\n").count("C") == 3, chk.lean_classes("def c := '\"'\n-- x\n"))

for b in bad: print("TEST FAIL:", b)
print(f"funding-claims tests: {n - len(bad)} / {n} ok" + ("" if not bad else f" ({len(bad)} FAIL)"))
sys.exit(1 if bad else 0)
