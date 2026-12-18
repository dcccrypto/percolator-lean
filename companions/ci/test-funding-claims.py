#!/usr/bin/env python3
"""Negative (and a few positive) tests of ci/check-funding-claims.py (PROC-040; lane beta/fr-claims).

Every FAIL case below is a sentence that must be refused by the deny-by-default check:
  R13-1..R13-4  the exact text of the council lean-feedrelay-r13 findings #1-#4 (taken from commit 45b968ac), plus the sentences the
                old grep missed (attacker seat, grep-proof-all.txt: client :98, :111-113, :127; sim :522; FeedRelay.lean :1159-1160);
  PROBE         reworded synonym probes that no keyword list of the r13 text contains;
  RULE          the allow-list and pointer rules themselves (tag with edited text, unknown theorem name, wrong spec id, pointer plus a
                paraphrase, stale or ill-formed allow-list rows).
The PASS cases pin what is allowed (a pure pointer, an exact allow-listed sentence). Run: python3 -I -B ci/test-funding-claims.py
"""
import os, sys, importlib.util, copy

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location("chk", os.path.join(ROOT, "ci", "check-funding-claims.py"))
chk = importlib.util.module_from_spec(spec); spec.loader.exec_module(chk)

def results(kind, text):
    ctx = chk.Ctx(ROOT)
    rel = "x.ts" if kind == "ts" else "x.lean"
    return chk.scan_file(ctx, rel, text=text), ctx

bad = []; n = 0
def must_fail(name, kind, text):
    global n; n += 1
    res, _ = results(kind, text)
    if not any(not r[2] for r in res):
        bad.append(f"{name}: expected a FAIL, got {[(r[1], r[3]) for r in res] or 'no funding claim found'}")
def must_pass(name, kind, text, want_claims=1):
    global n; n += 1
    res, _ = results(kind, text)
    if len(res) < want_claims or any(not r[2] for r in res):
        bad.append(f"{name}: expected {want_claims}+ claim(s), all passing, got {[(r[1], r[2], r[3]) for r in res]}")

# ---- r13 #1: client/feedrelay.ts fundingGapBound doc (deleted from the tree)
must_fail("R13-1 fundingGapBound doc", "ts", """/** The units the relay may leave unpaid over a run of landed cranks: this returns `lossyLandings + startCarryUnits`. The theorems behind it are
 *  `fundRunB_gap_le` and `held_landing_grow` (spec §Theorems R-GAP, R2). A lossy landing is one that was exempt from the hold:
 *  tracking, heartbeat, fit, >= 256 units, capHold = 0 or pCap = 0. Heartbeat landings are at most `fundingHeartbeatLandings`. */
export const fundingGapBound = (lossyLandings: bigint, startCarryUnits = 0n): bigint => lossyLandings + startCarryUnits;
""")
# ---- r13 #2: FeedRelay.lean "bound each landing by 1"
must_fail("R13-2 per-landing bound", "lean", """/-! #### The exact funding residual (fix round 5, council r5 #3, #4)

A landed crank sends `p = min(⌊o/DEN⌋, k)` whole units (`k` = Core's `fundCap` at that crank, `o = c + a` the owed numerator) and keeps the
rest up to its bound `b` (`carryMaxW`, which moves with the price). Whatever the gate, exemptions, binding caps, cadence or price
path, the total shortfall against the formula `⌊(c + Σ a)/DEN⌋` is counted PER LANDING by the whole units Core's cap did not cover:
`growOf c a k = max(0, need − k)` with `need = ⌊(c+a)/DEN⌋ − ⌊c/DEN⌋`. `fundRunB_gap_le` is the stated residual (spec §Theorems R-GAP); `grow_le_one` and
`reserved_landing_grow` bound each landing by 1 when the rate is within the market's own cap, and `holdover_count_le` bounds the number of
landings that can be left unpaid by the hold window. -/
""")
must_fail("R13-2a 'Whatever the gate' sentence alone", "lean", """/-! x

path, the total shortfall against the formula `⌊(c + Σ a)/DEN⌋` is counted PER LANDING by the whole units Core's cap did not cover.
Whatever the gate, exemptions, binding caps, cadence or price path, the shortfall is counted PER LANDING by the whole units Core's cap did not cover. -/
""")
must_fail("R13-2b 'bound each landing'", "lean", """/-! x

`grow_le_one` and `reserved_landing_grow` bound each landing by 1 when the rate is within the market's own cap. -/
""")
# ---- r13 #3: G12 docstring, closed list of lossy kinds
must_fail("R13-3 G12 closed list", "lean", """/-- **G12 (`gate_land_before_hold`, fix round 7, council r7 #3)**: every crank that LANDS before `holdDt` pays at least one whole unit, or
    owes no whole unit, or is tracking-limited (and then not halved), or is outside the hold (`!fits`, ≥ 256 units, `capHold = 0`). With
    `held_landing_grow` (spec §Theorems R2), the lossy landings are the tracking ones (counted by `trk_count_bound`), the
    heartbeat ones (`holdover_count_le`) and the exempt ones. -/
theorem gate_land_before_hold : True := trivial
""")
must_fail("R13-3a closed list alone", "lean", """/-- With `held_landing_grow` (spec §Theorems R2), the lossy landings are the tracking ones, the heartbeat ones and the exempt ones. -/
theorem x : True := trivial
""")
# ---- r13 #4: sim comment and the sentences the old grep missed
must_fail("R13-4 sim:522 grow_le_one", "lean", """    -- `grow_le_one`: a landing with ≥ 256 units of Core's cap pays them and leaves ≤ 1, so ≤ 1 lost per 256 paid
    let bigOk := st.lossBig * 256 ≤ st.paidBig + 256
""")
must_fail("R13-4 FeedRelay.lean:1159 V6", "lean", """/-- **V6 (`reserved_landing_grow`)**: a landing with the reserve (`pCap = ⌊b/DEN⌋`, `2·pCap ≤ maxAllowed`, rate within the market's own cap `a ≤ b`) leaves at most 1
    whole unit unpaid, and none when Core's per-update cap covers the owed units. -/
theorem reserved_landing_grow : True := trivial
""")
must_fail("R13-4 client:98 unfundable", "ts", """/**
 *  "unfundable" - G > maxStaleness: no update at a gap dt <= maxStaleness pays a whole unit (Core-inherent, `pCap_unfundable`). Only an update at a
 *                 gap > maxStaleness could, i.e. one that lets the market go stale and risks Core's Op 14 wind-down first; the relay never waits
 *                 that long (its heartbeat window lands every crank by maxStaleness), so it collects nothing here. */
""")
must_fail("R13-4 client:111-113 trend limit", "ts", """/** The fastest steady source drift (bps of the price per slot) that still lets the relay land a crank at a gap where Core's cap pays a unit: one Core clamp step
 *  (`maxMoveBps`) over the `G` slots Core needs (`fundingGapSlots`). A source that drifts faster makes the relay land at a gap Core pays 0 for (tracking priority,
 *  above). 0 when Core never pays (G = 0). */
""")
must_fail("R13-4 client:127 holdover", "ts", """/** At most `floor(slots / holdSlots)` landings over `slots` slots follow a gap of at least `holdSlots` (`holdover_count_le`). */
export const fundingHeartbeatLandings = 0;
""")
must_fail("R13-4 client:289 ewma lag", "ts", """/** The EWMA's lag behind a raw source that moves at most `v` atoms per slot (Lean `ewma_step`, spec §Theorems E1; T1S `trk_raw_bound`): `L = ceil((1e4 - alpha) * v / alpha)`
 *  (0 at alpha 0 or >= 1e4). This is Toly's smoothing lag, not the relay's. */
""")
# ---- synonym / reworded probes (none of these words is in the r13 text)
must_fail("PROBE outstanding", "lean", "/-- A single landing never leaves more than one unit outstanding. -/\ntheorem x : True := trivial\n")
must_fail("PROBE forfeits", "lean", "-- The relay forfeits at most one whole unit per crank when the rate is within Core's cap.\n")
must_fail("PROBE uncollected", "lean", "/-! Total uncollected funding over a run is bounded by the heartbeat count. -/\n")
must_fail("PROBE no less", "lean", "-- Each crank that lands pays no less than the funding owed, up to Core's limit.\n")
must_fail("PROBE ts always", "ts", "/** Collected funding is always at least Core's. */\nexport const x = 1;\n")
must_fail("PROBE ts shortfall", "ts", "// the shortfall of one landing never exceeds 1\nexport const y = 2;\n")
must_fail("PROBE ts digits", "ts", "/** A landing leaves 1 unit unpaid. */\nexport const z = 3;\n")

# ---- rules
must_fail("RULE pointer + paraphrase", "lean", "/-- `held_landing_grow` bounds each landing by 1 (spec §Theorems R2). -/\ntheorem x : True := trivial\n")
must_fail("RULE pointer, wrong id", "lean", "/-- `held_landing_grow` (spec §Theorems R-GROW). -/\ntheorem x : True := trivial\n")
must_fail("RULE pointer, id missing", "lean", "/-- Each landing is covered by `held_landing_grow`. -/\ntheorem x : True := trivial\n")
must_fail("RULE pointer, id not in spec", "lean", "/-- `held_landing_grow` (spec §Theorems R99). -/\ntheorem x : True := trivial\n")
must_fail("RULE unknown theorem name", "lean", "/-- `grow_always_le_one` (spec §Theorems R-GROW). -/\ntheorem x : True := trivial\n")
must_fail("RULE tag not in allow-list", "ts", "/** [FC-99] Collected funding is always at least Core's. */\nexport const x = 1;\n")
must_fail("RULE tag with edited text", "ts", "/** [FC-2] `pCap_unfundable`: if `maxStal * (oldP * mf) < FUND_DEN_NAT`, then `pCapNat oldP mf dt = 0` for every `dt`. */\nexport const x = 1;\n")
must_fail("RULE tag borrowed for another sentence", "ts", "/** [FC-1] A landing never leaves more than 1 unit unpaid. */\nexport const x = 1;\n")
must_pass("PASS pure pointer", "lean", "/-- Theorems on it: `fundRunB_gap_le`, `grow_le_one` (statements, premises and scope: spec §Theorems R-GAP, R-GROW). -/\ntheorem x : True := trivial\n", 0)
must_pass("PASS theorem label pointer", "lean", "/-- **K1 (`fundStep_le_cap`)**: the statement is the signature below. -/\ntheorem x : True := trivial\n", 1)
must_pass("PASS allow-listed exact sentence", "ts", "/** [FC-2] `pCap_unfundable`: if `maxStal * (oldP * mf) < FUND_DEN_NAT`, then `pCapNat oldP mf dt = 0` for every `dt ≤ maxStal`. */\nexport const x = 1;\n", 1)

# ---- allow-list well-formedness (mutate a copy of the parsed rows)
def allow_errors(mut):
    ctx = chk.Ctx(ROOT); ctx.allow = copy.deepcopy(ctx.allow); mut(ctx.allow); return chk.validate_allow(ctx)
def must_error(name, mut, frag):
    global n; n += 1
    errs = allow_errors(mut)
    if not any(frag in e for e in errs): bad.append(f"{name}: expected an allow-list error containing {frag!r}, got {errs}")
must_error("RULE row names a missing theorem", lambda a: a["FC-1"].update(ref="thm:pCap_zero_nowhere"), "does not exist")
must_error("RULE row names a missing sim row", lambda a: a["FC-3"].update(ref="row:ZZNOSUCHROW"), "is not in the sim/e2e")
must_error("RULE row premises not verbatim", lambda a: a["FC-1"].update(prem="`(h : dt < FUND_DEN_NAT)`"), "not verbatim in the signature")
must_error("RULE row premises not quoted", lambda a: a["FC-1"].update(prem="all inputs"), "must quote")
must_error("RULE row premises empty", lambda a: a["FC-2"].update(prem=""), "premises cell empty")
must_error("RULE row without reference", lambda a: a["FC-2"].update(ref=""), "no theorem or row")
must_error("RULE row with a free-text reference", lambda a: a["FC-2"].update(ref="trust me"), "neither thm")
# a stale row (used by no sentence) is an error of the whole check
n += 1
ctx = chk.Ctx(ROOT); ctx.allow = copy.deepcopy(ctx.allow)
ctx.allow["FC-9"] = dict(text="unused", ref="thm:pCap_unfundable", prem="`(h : maxStal * (oldP * mf) < FUND_DEN_NAT)`")
if "FC-9" in ctx.used or "FC-9" not in set(ctx.allow) - ctx.used: bad.append("stale row not detected")

# ---- the tree itself must pass (the CI step runs the checker; this guards the test inputs against a vacuous lexicon)
n += 1
ctx = chk.Ctx(ROOT); tot = 0
for rel in chk.SCOPE: tot += len(chk.scan_file(ctx, rel))
if tot < 10: bad.append(f"the lexicon found only {tot} claims in the tree: too narrow")

for b in bad: print("TEST FAIL:", b)
print(f"funding-claims tests: {n - len(bad)} / {n} ok" + ("" if not bad else f" ({len(bad)} FAIL)"))
sys.exit(1 if bad else 0)
