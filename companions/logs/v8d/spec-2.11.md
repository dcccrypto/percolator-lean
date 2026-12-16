### 2.11 RiskController v8b: the stress-padded LP lock (PROD-016, PROD-018, PROD-020; lanes lean-risk-v8b / v8c / v8d, branch feat/rc-v8)
**Why.** Owner decision PROD-016: no RC holder may ever need to deposit more than their own position's IM to exit. Under v8,
the 9.51% window (pad 1000) left the last same-side holder needing a deposit sized by the LP's leg once the window passed. Council
lean-risk-r10c #2 measured it: 5,635 USDC to exit a 115 USDC notional at +15%. v8b moves the cost to the LP, on OPENS only. Exits
are never gated.

**Lock (`stressReq`, RiskController.lean).** σ = `padBps` ∈ [PAD_MIN 2000, PAD_MAX 5000], with default PAD_DEFAULT 2000 (InitRisk
pad 0). SetDials and InitRisk refuse σ < 2000 with 1023. The lock uses one requirement on the IM leg W = max(wL, wS) and the
loss leg L* = max(wL + aL, wS + aS), where aL = rcL + rxL and aS = rcS + rxS:
`stressReq(W, L*) = IM(W at pS) + fee(W at pS) + ⌈L*·up/1e6⌉`, where `up = ⌈mark·σ/1e4⌉` and `pS = mark + up`. IM is Core's
`computeMarginWithAdlFloor` with the worst-case ADL dust margin `⌊(W−1)/2e6⌋+1` and the minMm floor. Every term rounds up and
saturates, so a wrapped term can only refuse. The gated actions are unchanged:
- opens and uncovered fills: 1035;
- LpWithdraw: 1029;
- Drain hand-offs: 1035.

The change only tightens. The stored λ / tier dials and the `tieOk` check keep working as before (PROD-004 machinery unchanged).
The lock caps the LP's own leverage at W·p/E ≤ 1/(σ + (1+σ)(im+fee)):
- 3.83× at σ 20%, im 5%, fee 0.1% (`CapitalV8.lev_cap`);
- v8 at pad 1000 already capped it at 6.62×;
- a λ dial above 3.83× therefore no longer adds capacity.

The arithmetic for one unit of W at $100 is IM 5% of $120 = $6, plus fee $0.12, plus the $20 move: $26.12 (`CapitalV8.lock_numbers`,
row LOCK2b).

**Why L*, not W (self-attack r3 OSC, ROOTCAUSE.md).** Covered exits are ungated, so between gated actions they move the
LP's leg; a loss term `up·W` assumes a fixed leg. The broken case was the LP long 105 with short records 205:
- the mark fell 8%;
- mallory's covered exit flipped the LP to short 95;
- the mark rose to +8%;
- the LP lost $2,360 against a loss term of $2,100, and alice was refused 107.

Summation by parts gives the right bound. With every mark in [p0 − up, p0 + up], the mark-to-market loss is
≤ up·(|s| + U + D), where U ≤ aL and D ≤ aS are the leg's moves, and |s| + U + D ≤ L*. For the common book (holders on one
side, LP the mirror) L* = W, so the fix costs nothing there.

**What drains the LP (K, not the mark).** Core settles each leg against its side's K index, and UpdateOracle moves K by the
price step plus the funding `fundE6` in one `applySidePay` (SO:211-249; price and funding share the per-update maxMoveBps
budget). So between two gated actions the LP loses `s·ΔK`, where ΔK is the price move plus the funding paid to longs per unit.
v8b-r4 (A3-FUND) showed that a band on the mark alone is not the promise on a funding market: with the R9S book and maximum
adverse funding the hand-off was refused at a +10.6% mark. Owner decision PROD-018 (no money-path change): the band is on K.
In `CapitalV8.Path` a funding event `fund f` moves K by f and leaves the mark; a mark event `px p` moves both by the same
step; `upd p f` is one Core UpdateOracle (mark to p, K by the price step plus f in ONE step, as Core nets them), so only the K
after each whole update must be in the band (`upd_net_instance`: funding to +20%, then mark +5% with 5% funding back, lands).
`Path.k_sub_p`: K − p0 = (mark − p0) + Σ funding since the lock.

**Window (proved).** `CapitalV8.window_path`, built from `Path.path_drain`, `Path.tv_le_lstar` and `window_handoff`. Its
hypotheses, every binder of the theorem, and what each one is:
| hypothesis | statement | status |
|---|---|---|
| `hlock` | at its last landed lock check (see "The anchor") the LP's settled equity E0 met `stressReqN W l p0 σ` | checked by the runtime (`lpCovers`) |
| `hb` | **the window**: K in price units per effective unit (k − p0 = mark move + funding paid to longs since the lock, `k_sub_p`) stayed in [p0 − up, p0 + up] after EVERY event (mark step, funding step, one netted UpdateOracle incl. funding-only ones, covered exit), BOTH directions | the promise's condition (user text) |
| `hp` | the mark at the hand-off is ≤ p0 + up (a falling mark only lowers IM) | the promise's condition (user text) |
| `hwL`, `hwS`, `hl` | the lock's W sides and l ≥ L* = max(wL + aL, wS + aS) | checked by the runtime at the lock |
| `hUa`, `hDa` | the covered exits since the lock moved the LP leg by U ≤ aL up and D ≤ aS down | **assumed of the runtime**, not proved |
| `hbook` | the LP's equity fell only by Core's settle loss on that path (price and funding, through K) plus earlier hand-off fees | **assumed of the runtime**; literally false while LP gains are pending (conservative) |
| `hfees` | the hand-off fees since the lock plus this one fit the lock's fee term on W at pS | **assumed of the runtime**; Core rounds each hand-off fee up twice (`cdivN_add_ge`), ≤ 2 atoms per hand-off beyond the single fee term |
| `hpost` | the hand-off's post leg is ≤ W | **assumed of the runtime** |
| (no binder) | no liquidation / ADL on the market since the lock (`Path.Ev` has no ADL event; `k` is the drain per effective unit, and on a side with oi < raw Core's kSide moves by oi/raw of it) | **assumed of the runtime** (self-attack r6) |

Then Core's requirement on the hand-off holds: `handReqN post q … p1 ≤ E1`. That is IM on the LP's new leg (ADL dust, minMm)
plus the buyer fee on q (K:1102-1112, the 107/108 checks). Not in the model (stated residual): the one-atom settle rounding
(since r1), the double hand-off fee ceil (≤ 2 atoms per hand-off, only absorbed through `hfees`) and, on an ADL'd side, the
per-update loser-K ceil.
`CapitalV8.band_20pct`: at σ = 2000 a K move (price plus funding) within 20% of p0 in EITHER direction is inside the band.
`CapitalV8.fund_edge_instance` instantiates every hypothesis at the FUND edge (R9S book, mark +10%, funding 10%, K at +20%).

The runtime kernel `stressImFee` is sound for that requirement: `CapitalV8.Refine.stressImFee_sound` gives
`min(imMax + fee, 2^64−1) ≤ r` on every `.ok` run.

**The anchor (self-attack r5 A3-RANCH).** "The lock" is the LP's state at the last LANDED `lpCovers` check: an open or
uncovered fill (1035), LpWithdraw src 0 (1029), or a Drain of case 0 / 4 (1035). A case-3 Drain, a qty-0 Drain (both
permissionless) and a receiver LpWithdraw (src 1/2, `rxWdOk` only) do not check the lock and do not restart the window
(r5 rows RANCH.5-9: after a no-op Drain at K +18.8%, a hand-off at K +2.8% past that Drain, +21.9% past the real lock, is refused
107, as `window_path` says). The anchor is not stored on chain; emitting the lock mark, K and slot at each passing `lpCovers` is
queued for the next ELF change.

So, **the window is two-sided (owner decision PROD-020, exactly `hb` + `hp`): while, since the last landed lock check, the K
move (the LP-side drained quantity per effective unit: mark move plus funding paid to longs) stays within ±20% of the lock mark
after every oracle update (funding-only ones included), in EITHER direction, and the mark at the exit is at most 20% above the lock mark, a same-side exit (a hand-off into the LP, case
0 / 1 / 4) lands with no deposit by anyone, on any path and in any exit order. An excursion of K beyond 20% in either direction
ends the guarantee, even if K later comes back, including one caused by funding paid TO the LP's side or by a price move in
the LP's favour; afterwards: wait / P2P / wind-down. Assumed: no liquidation / ADL on the market since the lock.** On a fundingCfg = 0 market K is the mark. A one-way 20% adverse move is
a special case.
- **Favourable excursion (council r11 veto; PROD-020; rows FUND22 / FUND23 on the unchanged ELF 9caf1d01).** Why the lower
  edge matters for a short LP: units handed into the LP while K is below p0 − 20% (the LP gains there, and covered hand-offs do
  not check the lock) and then carried back to the top of the band move by more than the 2σ per unit the lock covers. Book: LP
  short 296, short records alice 2 + mallory 100 (W 398, L* 500), at its lock $12,435.76. Longs pay maximum funding with a flat
  mark until K is at the trough; mallory hands her 100 off into the LP there; shorts pay the funding back (Σ funding 0); the mark
  rises to +19.9%. FUND22 (trough −23%: outside the window, the promise is not claimed): alice is refused 107. FUND23 (trough
  −19.8%: inside): alice exits with no deposit. See the lane RESULT.md for the measured numbers.
- **Funding (PROD-018, rows FUND20 / FUND21 on the unchanged ELF 9caf1d01).** The R9S book on a funding market (cap 10%/8h),
  each update moving the mark +0.1% with maximum adverse funding (the whole remaining maxMove budget, 0.1%, paid by shorts):
  at a K move of +19.9% (mark +9.96%, 95 updates) alice and bo both exit with no deposit; at +21.5% (mark +10.7%, 102 updates)
  alice is refused 107. The LP's settled-equity drop equals 296 × the K move (row FUND*.4b). Lean calibration
  (scratch FundWalk.lean): lands through +21.02%, first refusal at +21.24%. Funding alone (no price move) uses up the band once
  accrued funding reaches about 21.7% of the mark (the lock's MEASURED edge, not the promise): at a 1%/8h cap that is about 7
  days, at 10%/8h about 17 h. The promised window (20%) ends earlier: about 6.5 days at 1%/8h, 16 h at 10%/8h (self-attack r6
  A1: 32 half-hour updates in the band, 33 out).
  A full day of maximum funding at a 1%/8h cap uses about 3 of the 20 points (funding is charged on the current mark, so at
  most 3.6 points with the mark at +20%).
- Short side (mark rises): the edge sits just above σ. For the shipped book, R9S20 (+20%) and R9S205 (+20.5%) land and
  R9S21 (+21%) is refused 107; the model edge is ≈ 20.63%.
- Long side (mark falls): the IM falls with the mark, so the edge is wider. R9L22 (−22%) lands and R9L23 (−23%) is refused;
  the model edge is ≈ 22.8%.
- Two-way paths: OSC8 (−8%, then mallory's flip, then +8%) and OSC20 (the same at ±20%) land with no deposit. OSC8 was
  refused 107 on the v8b-1 ELF 3674f773.
- Opposite-side exits (case 3, mode 1) reduce both legs and need no LP capital. They land until the LP's settle is bankrupt
  (≈ 26.1% here).

`CapitalV8.pool_dominates`: Core IM is subadditive, so one pooled LP covers any hand-off that a split of the same capital across
portfolios would. No book or receiver split extends the window. That is why there is one LP, and why the window cannot be
widened without more LP capital.

**User stories (shipped config: im 5%, mm 2.5%, fee 0.1%, σ 20%; book of rows R9 / R9S).**
- Alice and Bo are each short 2 units at $100 through the RC. An outsider opens a 300-unit long through the RC, then closes it
  P2P, which leaves the LP short 296.
  W = 300 and L* = 304, so the LP's stress lock is $7,916, and the LP cannot withdraw below that.
  - The mark rises 20% to $120. The LP's settled equity is now $1,996. Alice's hand-off needs IM(298 at $120) + fee = $1,788.24,
    so it lands. Bo's needs $1,800.24, so it lands. Neither deposits anything (rows R9S20.5-7).
  - At +21% the LP has $1,700 against $1,803.14. Core refuses 107 (row R9S21).
- Alice is short 5. An outsider leaves the LP long 105 with mallory's 200 short behind it, so W = 105, L* = 305 and the lock is
  $6,742.60.
  - The mark falls 20%, mallory takes profit, and the LP is flipped short 95.
  - The mark rises to +20%. The LP still has $835 against the $600.60 alice's exit needs, so she exits with no deposit (OSC20).
- The long mirror (the LP long 296, the mark falling): −22% lands ($1,404 against $1,170.16) and −23% is refused ($1,108 against
  $1,147.45) (R9L22 / R9L23).
- The r10c story (a short LP with s = 999 units, a 1-unit short holder, +15%): under v8b the LP had to hold $26,140. Its settled
  equity after the move is $11,155 against the $5,750 the hand-off needs, so it lands with no deposit (it cost 5,635 USDC under v8).

**Beyond the window (exact; no gift-free same-side exit exists in Core).** Past ≈ σ of K (price plus funding) on the side
that drains the LP, a same-side hand-off needs LP capital the LP does not have; past σ on the other side it may, if a
leg was handed in down there and K returns (FUND22). Either way the promise no longer holds.
- By `pool_dominates`, no re-split of RC capital helps.
- Withdrawing anything from the LP needs its IM.
- Core liquidation of the LP does not free a same-side holder:
  - mode 1 is a takeover by a third party with IM (solvent LP only), and it moves the problem, not the holder;
  - mode 0 runs ADL against the OPPOSITE side and leaves the LP flat with ≈ 0 equity, so a later hand-off into it still needs IM.

What a same-side holder can do past the window, with no gift: **wait / P2P / wind-down**:
- wait for a lock check that passes (an open or uncovered fill, an LpWithdraw src 0, a Drain of case 0 / 4), which re-arms the
  band at the then-current mark and K (it lands only if the LP then covers its lock); a reversal of price or funding may let a
  hand-off land again, but after an excursion that is not promised;
- trade P2P with any willing Core counterparty;
- on a stale oracle, StartWindDown and then ClearDeadLeg (permissionless).

Park (a refundable ≤ IM + fee claim) is not built (owner decision, PROD-016 follow-up). The funding-horizon lock term (option
(c) of NEEDS-KHUBAIR v8b §0) is not built; it would be an opt-in dial if long-tail funding markets show sustained capped funding.

**User doc paragraph (exits).** "While your own position is solvent, you can close it in one transaction without anyone else depositing anything, as long as, since the pool's lock was last checked: (1) after every oracle update (including ones that only charge funding), the pool's price-plus-funding index has moved by no more than 20% of the price at that check, up or down, and (2) when you close, the price is at most 20% above the price at that check. The index moves with the price and with funding: funding paid by shorts pushes it up, funding paid by longs pushes it down, whichever side the pool is on. A move of the index beyond 20% in either direction ends the guarantee, even a move in the pool's favour and even if the index later comes back. The guarantee also assumes no forced deleveraging (ADL) on this market since that check. In one rare case (a one-unit mismatch with the pool) the close first tops up a small helper account from your own wallet; the pool sizes it on-chain, and in every test it has been far below your own position's margin. The lock is checked by every new position or uncovered fill through the pool, every withdrawal from the pool's own account, and every drain that hands a position into the pool; other drains and withdrawals from the pool's receivers do not restart the window. With a flat price, maximum funding in one direction uses the whole window in about 6.5 days on a market capped at 1%/8h, or 16 hours at 10%/8h. Beyond the window you can wait (the next lock check that passes restarts the window; a close may also go through without it, but that is not promised), close peer-to-peer with any counterparty, or, if the oracle goes stale, use the market's wind-down. To back this, the pool's own exposure is capped at 3.83x its capital (at the 20% setting)."
(client `EXIT_WINDOW_TEXT`, client/risk-exit.ts.)

**Receiver top-up (council r10c #3 / #4).** With the holder's 4 token accounts appended, Split (op 13) runs Core
DepositCollateral itself from the holder, sized by `rxSplitNeed` + `shortfallTo`:
- `rxSplitNeed` = IM(e + j + 1 + 4) + fee on that + fee(j);
- `shortfallTo` adds the receiver's settle DEBT (`settleNet`), so the deposit covers Core's settle first.

The RC books the deposit in `rxHeld[side]` (cfg v6, 552 B, @536/@544) and logs event 168. LpWithdraw from a receiver now needs
`IM(leg + 4) + fee + rxHeld ≤ settled equity` (`rxWdOk`, 1037), so lpAuth can never take a holder's top-up, before or after a Drain.
- Rows: TOPD.2-3c (a receiver in debt on a minMm-1 market at −20%: the case-5 exit lands; the top-up includes the debt; client ==
  event == token delta; ≤ the holder's IM); TOPD.5 (lpAuth refused 1037 for the top-up after a Drain); TOPD.6 (v8d: after a
  third party adds 100 atoms, lpAuth takes exactly what is above gate + held, TOPD.6b one atom more is refused 1037, TOPD.6c the
  held top-up stays).
- `CapitalV8.split_topup_ok`: once topped up, the Split's Core checks and the post-Split `rxCovers` hold.
- Residual: `rxHeld` only grows. Any later receiver loss is borne by that held amount before lpAuth's own capital in the receiver,
  so lpAuth's receiver withdrawals are over-locked. This is LP-side liveness only.

**Per-case landing conditions (q = holder close cap, c = the LP's opposite cap; holder solvent; oracle fresh, ACTIVE).**
| case | steps | lands iff (no other party's signature or capital) |
|---|---|---|
| q = 0 | Core ClearDeadLeg (own leg) | the leg is Core dust (F1): permissionless, no capital |
| 0 | hand-off of q into a flat / same-side LP | LP 108: free capital ≥ fee(q at p1); LP 107: equity ≥ IM(post leg) (+ADL dust, minMm). `window_path`: holds while K (price + funding) stays within ±σ of its lock value after every update, either direction, and the mark ≤ +σ, since the last landed lpCovers check |
| 1 | Core ClearDeadLeg (LP dust leg), then case 0 | as case 0 with post = q ≤ W |
| 3 | mode 1 of q (both legs reduce) | neither settle bankrupt (no IM check on a pure reduce) |
| 4 | mode 4 of c + q2 (the LP closes c, takes q2 on her side) | as case 0 with post = q2 ≤ W (`route_of_case` gives ∃ q2; grids tie q2 to the runtime) |
| 5 | Split j ≤ 4 atoms into her receiver (RC top-up from her tokens), then case 3 / 0 | 1032: her record covers the atoms Core burns; 1037 after the top-up, by `split_topup_ok`; top-up ≤ IM(j+1 atoms) + fee(j) + the receiver's loss since its last gate |
| stale / WINDDOWN | Core StartWindDown, then ClearDeadLeg | permissionless, no capital |

**Refinement, stated exactly (council r10c #5).** Every compiled-to-model theorem runs in one direction: if the compiled kernel
returns `.ok r`, then r equals (or for the lock is ≥) the Nat model.
- `legCloseCap_ok`, `prr_ok`, `scr_ok`, `exitCase_toNat`, `splitJ_toNat` (q, c < 2^63).
- `stressImFee_sound` is a lower bound.
- The converse (the kernel does not error whenever the model is defined) is not proved. Grids tie it (ci/check-risk-grids.sh,
  0 mismatches).
- `route_of_case` case 4 gives only ∃ q2.
- The `stressReq` wrapper (the market getters, `up`, the loss term, L* in `lpCovers`) is TESTED, not proved: rows R9*.3 /
  R9S*.3 / R9L*.3 / OSC*.3 bound the chain's binary-searched withdrawal to within 1 USDC above the client model's lock, and
  OSC*.2b checks W = 105, L* = 305.

**Evidence.**
- ELF sha256 9caf1d01…, 95,312 B (lean-svm 24dcb46 --certify, 4 stages CERTIFIED), pinned in ci/risk-elf-hashes.txt and
  e2e/risk-elf.sha256. The v8b-1 ELF 3674f773 (loss on W) is kept for the OSC RED.
- RED is the reviewed ELF 450063d1; GREEN is the ELF above. Both are listed in the lane RESULT.md.
- v8c (PROD-018): no ELF change; FUND20 / FUND21 GREEN on 9caf1d01 (e2e/v8/risk-fund-e2e.ts, lane lean-risk-v8c RESULT.md).
- v8d (PROD-020): no ELF change; the window is stated two-sided everywhere; FUND22 / FUND23 on 9caf1d01 (lane lean-risk-v8d RESULT.md).
