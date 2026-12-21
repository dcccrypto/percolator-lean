### 2.11 RiskController v8b: the stress-padded LP lock (PROD-016, PROD-018, PROD-020, PROD-022; lanes lean-risk-v8b / v8c / v8d / v8e / v8f, branch feat/rc-v8)
**Why.** Owner decision PROD-016: no RC holder may ever need to deposit more than their own position's IM to exit. Under v8,
the 9.51% window (pad 1000) left the last same-side holder needing a deposit sized by the LP's leg once the window passed. Council
lean-risk-r10c #2 measured it: 5,635 USDC to exit a 115 USDC notional at +15%. v8b moves the cost to the LP, on OPENS only. The stress
pad does not gate exits. PROD-016 is the goal. Where it is met is stated exactly below: the risk window, for hand-offs. It is not
proved for case 5: see the dust residual under "Receiver top-up".

**Lock (`stressReq`, RiskController.lean).** σ = `padBps` ∈ [PAD_MIN 2000, PAD_MAX 5000], with default PAD_DEFAULT 2000 (InitRisk
pad 0). SetDials and InitRisk refuse σ < 2000 with 1023. v8f (council r13 #1): a SetDials RAISE of σ is itself a lock check at
the new σ (1035), and a lowering needs none (row σ below). The lock uses one requirement on the IM leg W = max(wL, wS) and the
loss leg L* = max(wL + aL, wS + aS), where aL = rcL + rxL and aS = rcS + rxS:
`stressReq(W, L*) = IM(W at pS) + fee(W at pS) + ⌈L*·up/1e6⌉`, where `up = ⌈mark·σ/1e4⌉` and `pS = mark + up`. IM is Core's
`computeMarginWithAdlFloor` with the worst-case ADL dust margin `⌊(W−1)/2e6⌋+1` and the minMm floor. Every term rounds up and
saturates, so a wrapped term can only refuse. The gated actions are unchanged:
- opens and uncovered fills: 1035;
- LpWithdraw: 1029 (v8e: also the lock at the anchor mark p0 while holder records are open; v8f: at both ends of the anchor range, "The anchor");
- Drain hand-offs: 1035;
- (v8f) a SetDials raise of σ: 1035, with the LP and both receivers passed (without them also 1035).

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

**The risk window (exact; owner decision PROD-022, lane v8e).** The user text promises a no-deposit close only "while the
pool is inside its risk window". The risk window is DEFINED here as the conjunction of every hypothesis of
`CapitalV8.window_path` (Companions/RiskControllerCapitalV8.lean, kernel-checked, standard axioms), plus the one premise
the model has no binder for (no liquidation or ADL). Nothing else is promised. The theorem, verbatim:
```
theorem window_path (w l post q p0 p1 σ im minMm fee oi raw E0 E1 feesPrev : Nat) (s0 aL aS wL wS : Int) (es : List Path.Ev)
    (hlock : stressReqN w l p0 σ im minMm fee ≤ E0)
    (hb : Path.inBand p0 (upN p0 σ) (Path.lock s0 p0) es)
    (hUa : (Path.run (Path.lock s0 p0) es).U ≤ aL)
    (hDa : (Path.run (Path.lock s0 p0) es).D ≤ aS)
    (hwL : s0 + aL ≤ wL) (hwS : aS - s0 ≤ wS) (hl : max (wL + aL) (wS + aS) ≤ l)
    (hbook : 1000000 * (E0 : Int) ≤ 1000000 * (E1 + feesPrev) + (Path.run (Path.lock s0 p0) es).loss)
    (hfees : feesPrev + mReqN q p1 fee ≤ mReqN w (pSigN p0 σ) fee)
    (hp : p1 ≤ pSigN p0 σ) (hpost : post ≤ w) :
    handReqN post q oi raw p1 im minMm fee ≤ E1
```
Conclusion: Core's buyer requirement on the LP for a same-side hand-off of `q` at mark `p1` (IM on the LP's new leg `post`
with ADL dust and minMm, plus the buyer fee on `q`; Kernels K:1102-1112, the 107 / 108 checks) is ≤ the LP's settled equity
`E1`. That covers exit cases 0, 1 (after Core clears the LP's dust leg) and 4 (the second fill), for a holder whose position
is covered by her RC record (an uncovered fill is gated, 1035). `mReqN` is Core's fee formula with both ceils. The statement
is about Core's Nat model of those checks, not about the ELF. The route itself (that the RC's steps take the holder flat
over Toly's kernels, capital aside) is `ExitV8.solo_exit_v8`.

"The lock" (p0, E0, s0) is the LP's state at its last LANDED `lpCovers` check (see "The anchor"). `es` is every event since
then: one Core UpdateOracle (`upd`, price and funding netted), a mark step, a funding step, or a covered exit (`leg`).

| binder | what it says at runtime | who ensures it |
|---|---|---|
| σ (parameter) | the cfg's `padBps` now, and `hlock` holds at it | the runtime (v8f): InitRisk / SetDials admit only 2000..5000 (1023); a SetDials RAISE runs `lpCovers` at the new σ (1035) and is an anchor; a lowering or the same σ runs no check and moves no anchor, and the lock at the old σ implies it at the new one (`CapitalV8.lock_lowered`, kernel-checked). Rows SD / SDC (RED on 9caf1d01, where a raise landed unchecked: council r13 #1) |
| `hlock` | at the lock, the LP's settled equity E0 ≥ `stressReqN` on W = w and L* = l at mark p0 and σ | the runtime (`lpCovers`, 1035 / 1029); kernel ≥ model by `Refine.stressImFee_sound`; the wrapper (getters, `up`, loss term, L*) TESTED (R9*.3 / OSC*.3), not proved |
| `hwL`, `hwS`, `hl` | W's two sides bound the leg plus the records on each side, and l ≥ L* = max(wL + aL, wS + aS) | computed by the runtime at the lock; TESTED (OSC*.2b), not proved |
| `hb` | after EVERY event since the lock, K (price units per effective unit: k − p0 = mark move + funding paid to longs, `Path.k_sub_p`) is in [p0 − up, p0 + up], up = ⌈p0·σ/1e4⌉; BOTH directions, and an excursion ends it even if K returns (FUND22 / FUND23) | nobody: a path fact (oracle and funding) |
| `hp` | the mark at this hand-off is ≤ p0 + up | nobody: a path fact |
| `hUa`, `hDa` | the covered exits since the lock moved the LP leg up by U ≤ aL and down by D ≤ aS in total | nobody checks it; the records bound covered exits by construction (argued, not proved of the runtime) |
| `hbook` | 1e6·E0 ≤ 1e6·(E1 + feesPrev) + `loss`, where `loss` = `(Path.run (Path.lock s0 p0) es).loss` is the MODEL's exact settle loss Σ s·ΔK along `es` (atoms × 1e6, unrounded; `Path.step`), and E1 is the LP's real settled equity. Core ceils each LP loss-settle (K:806-809), so the real drop exceeds `loss`/1e6 by < 1 atom per LP loss-settle (plus, on an ADL'd side, the K ceil / floor dust). With E0 = the settled equity at the lock, `hbook` is therefore false by those atoms whenever a settle rounds; `window_path` applies with E0 lowered by them ONLY where `hlock` also holds at the lowered E0 (a lock met with equality fails at E0 − 1; council r14 checked an instance), and the runtime does NOT ensure that: it checks `hlock` at the real E0 only. Where it does not hold, the hand-off is outside the risk window | nobody; literally false while LP gains are pending (Core burns them later, K:757-782); that the runtime is then no worse is argued (FUND22/23 re-derive the drop to the atom), not proved |
| `hfees` | feesPrev (the fee part of `hbook`: the buyer fees Core actually charged the LP on the hand-offs since the lock) plus this hand-off's model fee ≤ ONE buyer fee on W at p0 + up | nobody. FALSE on a reachable path: others hand off at a mark above p0 + up while funding holds K in band. Core charges each fee at the current mark from LP capital, and a covered hand-off runs no lock check (`postFillGate` returns before `lpCovers` on a pure covered exit). Council r12 veto; rows HF1 (refused, not claimed) / HFC (lands). Core ceils each fee separately (notional, then bps), so rounding can also break it; no bound on that is proved (`cdivN_add_ge` is one ceil level) |
| `hpost` | the LP's leg after this hand-off is ≤ W | nobody checks it; the records bound it by construction (argued) |
| (no binder) | no liquidation or ADL on the market since the lock (`Path.Ev` has no ADL event; on a side with oi < raw Core's kSide moves by oi/raw of the per-effective-unit K) | nobody |

Core effects the model does not track: the per-settle rounding atom; on an ADL'd side, the per-update loser-K ceil and winner-K
floor (SimpleOps.lean:145-167). Each lowers the LP's real equity E1 against the model loss. `hbook` is stated on the real E1,
so where one of them matters, `hbook` fails and the hand-off is outside the risk window. No bound on how often that happens is
proved. A row that lands is evidence that the ELF covered that path. It is not evidence that every hypothesis held there:
FUND23 lands with `hbook` literally false (an LP gain pending).

The risk window is per exit, not a state of the pool: `hp` (the mark at THIS hand-off), `hfees` (this exit's q) and `hpost`
(this exit's post leg) depend on the exit, so at one instant a small holder can be inside and a large one outside.

A holder cannot verify most of these rows in advance: they depend on other holders' hand-offs, pending LP gains and the oracle
path. That is why the user text gives no numbers (ROOTCAUSE.md v8e: no plain-language window equals this theorem without
restating it). The band rows `hb` / `hp` are what σ buys. The rows below measure where the ELF actually refuses.

`CapitalV8.band_20pct`: at σ = 2000 a K move (price plus funding) within 20% of p0 in EITHER direction is inside the band.
`CapitalV8.fund_edge_instance` instantiates every hypothesis at the FUND edge (R9S book, mark +10%, funding 10%, K at +20%).

The runtime kernel `stressImFee` is sound for that requirement: `CapitalV8.Refine.stressImFee_sound` gives
`min(imMax + fee, 2^64−1) ≤ r` on every `.ok` run.

**The anchor (self-attack r5 A3-RANCH; v8f SetDials; v8e anchor p0, PROD-031, replacing v8d PROD-030).** "The lock" is the LP's state at the
last LANDED `lpCovers` check: an open or uncovered fill (1035), a Drain of case 0 / 4 (1035), (v8f) a SetDials that RAISES σ (1035;
rows SD.5 / SDC.7), and an LpWithdraw src 0 (1029). A Drain of case 0 / 4 checks the live lock at its own mark and does nothing
else: it neither moves nor checks the range (v8f below: it moves a receiver leg into the LP at the live mark, as a covered exit does). A SetDials that lowers or keeps σ (rows SD.4 / SDC.8)
checks nothing and does not move the anchor; the lock at the anchor still holds at the new σ (`CapitalV8.lock_lowered`). A case-3
Drain, a qty-0 Drain (both permissionless) and a receiver LpWithdraw (src 1/2, `rxWdOk` only) do not check the lock and do not restart
the window (r5 rows RANCH.5-9: after a no-op Drain at K +18.8%, a hand-off at K +2.8% past that Drain, +21.9% past the real lock, is
refused 107, as `window_path` says).

v8e (anchor p0, PROD-031; council lean-ltv-r6 A2 and lean-ltv-r8 VETO A6), for every LP (a plain `lpAuth` key or a vault). On v8c every landed
LpWithdraw src 0 under open holder records was an anchor at its own mark, so the LP could walk the lock down (r6 A2). v8d stored a
budget that only shrank, which kept the walk closed but locked the LP once holders had come and gone (r8 A6, row XGR: 0.04 of
9,887.95 withdrawable after a max open and close). v8e stores one mark instead:
- p0 is the mark of the landed lock check that found holder records open and no p0 stored: the fill that takes rcLong + rcShort from
  0 to non-zero. Fills (opens, uncovered fills, dust), exits, Drains and SyncRec never move a stored p0. Any update that leaves rcLong
  and rcShort at 0 clears it (`updateAgg`, `anchorNext_flat`). Storage: the cfg word @496 keeps σ in bits 0-15, p0 in bits 16-55
  (Core's MAX_PRICE 1e12 < 2^40, `maxPrice_fits`) and the tag 0xE8 in bits 56-63 (`packP0`, `anchorP0`, `anchorP0_pack`,
  `packP0_pad`, `anchorP0_setPad`; written with div / mod so the lemmas are `omega` proofs). Cfg size (552 B) and version byte (6) are
  unchanged.
- An LpWithdraw src 0 while records are open on a market that is not RESOLVED / TOMBSTONED (and not closed: "Closed market (v8d)")
  needs the cfg writable (1029) and, besides `W ≤ N` and the live lock, the lock at p0 (`lpHeadP … p0`, 1029).
- A SetDials σ raise with p0 stored also needs the lock at p0 at the new σ (1035).
- "The lock at p0" (`lpHeadP`, `stressReqAt`, `eqAt`): the requirement is `stressReq` with mark p0 on the CURRENT W and L* (the
  records and the receivers' legs at the live (oi, raw)) at the cfg's σ. The equity is the settled equity (`freshEquity`: capital +
  lockedMm − pending loss net of posPnl; pending gains not counted) with the LP's current effective leg m re-marked from the live mark
  pm to p0, price only: a loss costs ⌈m·|p0 − pm|/1e6⌉ (equity floored at 0), a gain adds ⌊(m − 1)·|p0 − pm|/1e6⌋. Funding already
  charged, the entry and the fees stay as `freshEquity` counts them. Approximations (ASSUMED, each only refuses more): the rounding
  versus the exact s·(p0 − pm); Core's K rounding dust; a gain the LP has pending at pm is not in `freshEquity` but the re-mark
  still removes it, so after a move in the LP's favour the lock at p0 reads low by that gain (row PRKM2: LP short, mark 100 → 85,
  equity at p0 342.40 against a requirement of 642.40, withdrawal 0 until the gain is realized; the LP or anyone realizes it by
  RefreshLeg on the losing holder, then on the LP, see LOW-1 under v8f below).
- Upgrade in place: a word without the tag (v8c: bits 16-63 zero; v8d: its budget code) reads as "no p0" (`anchorP0_untagged`). The
  first landed lock check with records open (an open or uncovered fill, a σ raise, or an LpWithdraw src 0, which then checks the live
  lock only) stores its mark, and the v8d code is dropped. That is one anchor move more than v8c already allowed at that moment and
  none after (rows PUP1-PUP5). Collision: a v8d code in [0xE8·2^40, 0xE9·2^40) atoms (about 255M USDC) would read as a p0; no v8d cfg
  exists outside simnet. LongTailVault passes the cfg read-only: v7 never sends LpWithdraw while records are open (1128,
  docs/ltv-spec.md R30h), and an LTV without that lock (v6 ad3be625) is refused 1029 there by this rule.

What holds (models PROVEN, kernel-checked, standard axioms; that the handlers apply them as described is code reading plus the rows
below, TESTED):
- Withdrawals cannot take the equity at p0 below the requirement at p0 (`CapitalV8.Anchor.lock_kept`): over any sequence of
  LpWithdraws and mark moves, once the lock at p0 holds (or once any withdrawal lands) it holds at the end; a mark move leaves the
  equity at p0 unchanged (`at0_px`). The walk bound (`Anchor.walk_bound`): the LP takes in total at most its headroom at p0 at the
  start, whatever the marks and their order; `Anchor.walk_instance` evaluates the r6 walk: 483,599,990 atoms, not 1,369,332,310.
  The model's equity at p0 is the exact linear re-mark; the runtime's `eqAt` is that value rounded against the LP and without
  pending gains (ASSUMED, code reading; rows PRW / PUL / PMF measure it against the client model `lpModel(...).lp.head`).
- The requirement at p0 is monotone in the exposure (`Anchor.req_mono`, `imMaxN_mono`), and a holder's close cannot raise it: an exit
  of x ≤ the records on that side does not raise W or L* (`exit_long_noninc`, `exit_short_noninc`, `req_after_exit`). So when holders
  leave, the LP's withdrawable amount rises to the lock at p0 on what remains (rows XGR2 / XGR5 / PKO2 / PRG2), unlike v8d.
- The window from the check at p0 (`Anchor.window_rewind`): the check is a lock at p0 followed by one mark step to the live mark, and
  `window_path_legs` (the K band needed only at exit events and at the hand-off, `Path.legBand`, `inv_run_legs`, `path_drain_legs`)
  then covers every later path whose K is inside the band around p0 at each exit and at the hand-off, however far the live mark
  was from p0 at the withdrawal. Each other row of the risk-window table keeps its status.
- Not covered on v8e (UNRESOLVED there; v8f below covers it with the range): a holder who opens while the mark is far from p0 is
  covered by the band around p0 and by the band of the latest lock check, not by a band around its own opening mark; the LP can still move the latter by withdrawing down to the lock at
  p0 (bounded by the slack of that lock, e.g. PMF2: 2,100.01 at mark 80 against 2,832.61 live). A deposit into the LP while records
  are open raises the headroom at p0 one for one; funding is charged to the settled equity and so moves the equity at p0 by the same
  amount (the model `noFund` excludes it; `wrun_conserve` keeps the books).

**v8f: the anchor RANGE (BRIEF-v8f; pre-review PREREVIEW-v8e HIGH-1, HIGH-2, the mirror route, hedged to directional, MED-1).**
v8e checked one mark, p0. That left open the holders who open far from p0. The pre-review showed four ways to use that:
- HIGH-1: a 1-atom record at 40, then holders at 100; the LP walks at 100.
- HIGH-2: a sybil opens far from p0, the LP withdraws, then the sybil exits there.
- The mirror route.
- Hedged to directional: one side of a hedged book exits, and the LP turns directional against a book it withdrew on as hedged.

v8f keeps a range instead of a mark.

The range:
- `[lo, hi]` = the lowest and highest marks of every landed gated fill (open or uncovered fill) with an opening part since records
  were last at zero (`rangeTouch`, `loNext`, `hiNext`; `range_fresh`, `range_extends`: exact, no rounding).
- Hand-offs without an opening part, covered exits, Drains, SyncRec, mark moves and SetDials never move it.
- Records at zero clear it (`range_flat`).
- There is no size floor: every opening extends the range, however small. A floor would leave a sub-floor record outside the
  range, and its exit outside the band would lower the lock (a sub-floor HIGH-2, up to ~238 USDC per fill at a 200 USDC floor).

Storage:
- `lo` is v8e's p0 field (word @496 bits 16-55, tag 0xE8).
- `hi` is the same 40-bit field of the word @264, tagged 0xE8; bits 0-15 of @264 stay the spread, and every reader masks them
  (`quotePx`, SetDials; `hiNext_pad`, `loNext_pad`).
- An untagged @264 reads `hi = lo` (`rangeHi_untagged`), so every v8c / v8e cfg, upgraded in place, starts with `[p0, p0]`, the
  v8e lock.
- An extending fill stores `hi` TAGGED. The first v8f build (b68089a7) did not do this, and the kernel proof of `range_extends`
  failed on it: its `hi` was stored only when the mark rose above it. An untagged `hi` then read as the NEW `lo` after a lower fill,
  so the range collapsed. Row PMF2 measured the result: 2,832.61 taken against 2,052.01. That build is now mutant Rc8fHiUntag.
- Cfg size (552 B) and version byte (6) are unchanged.

The range lock (`rangeOk`; 1035 on gated fills and σ raises; 1029 on LpWithdraw src 0 under open records):
- The lock at `lo` AND at `hi`. Each is v8e's lock at a mark y (`lpHeadP … y`: the requirement at y on the CURRENT W and L*, and the
  settled equity re-marked to y) plus an exit charge `⌈aL·(qhi − y − ⌊yσ⌋)⁺/1e6⌉ + ⌈aS·(y − ⌊yσ⌋ − qlo)⁺/1e6⌉`, where
  `qhi = hi + ⌈hiσ⌉` and `qlo = lo − ⌈loσ⌉` (`rangeCharge`).
- `Q = [qlo, qhi]` is the union of the open records' bands. A long record exiting at q ≤ qhi or a short one at q ≥ qlo costs the
  LP at y at most what the loss term and the charge reserve.
- On a gated fill the check runs after the range update, so the fill's own mark is an end.

What holds for the range (models PROVEN in `CapitalV8.Range`, kernel-checked, standard axioms; exact arithmetic scaled ×1e14):
- Two ends suffice (`range_lock`): the requirement and the charge are convex in the mark and the re-marked equity is affine, so
  the lock at lo and hi gives the lock at every mark between them (`Conv`, `endpoints`).
- Covered exits inside Q keep the lock at EVERY mark (`exit_long`, `exit_short`): an exit of u at q adds
  `u·(max(x + up(x), qhi) − q) ≥ 0` (long) to the slack at x. This uses `L*' ≤ L* − u`, W not rising (`reqX_shift`, from the v8e
  `exit_long_noninc`).
- Mark moves (`eqX_px`) and SyncRec (`sync_keeps`) keep it.
- Over ANY run of LpWithdraws, mark moves, SyncRecs, gated fills / σ raises (each checked at both ends of its range) and covered
  exits and Drains inside the band of the range current at the exit, the lock holds at the end at every mark of the final range for
  the final exposure, and the range only grows (`run_inv`).
- What the LP took is bounded at every such mark x (`walk_bound_range`):
  `1e14·taken ≤ equity at x at the start + the LP's non-withdrawal flows at x (exit trades, fills) − (requirement + charge) at x`.
- Rounding (`req_sound`, `charge_sound`, `check_sound`): the runtime's `stressReqN` and `chargeN` are each at least the exact
  model, so a passing runtime check at an end is the exact lock there.
  - Premises: σ ≤ 100%; `lo > 0`; `eqAt` rounds against the LP (as `window_rewind`).
  - The other direction, at an interior mark: the runtime requirement exceeds the exact one by less than
    `W·(im + fee)/1e10 + (im + fee)/1e4 + L*/1e6 + 3` atoms (each ceiling adds < 1 of its unit). That is about 184 atoms
    (0.000184 USDC) at W = L* = 180 u. This is code arithmetic, not a kernel lemma.
- That the handlers call these as described: code reading plus the rows below (TESTED). The UInt64 → Nat refinement of
  `rangeCharge` (no overflow below 2^64; `satAdd` saturates upward, so overflow can only refuse) is ASSUMED, as for `stressReq`.

What does not hold (disclosed):
- **The literal I-A2 is not achievable with exits at arbitrary marks.** A covered exit is ungated and lands at the live mark. A long
  holder's exit at q costs the LP `u·(q − x)` at x, which no withdrawal rule can bound for every q; any design that lets the LP
  withdraw has this. Example: in the hedged-to-directional path, bob exits far above the range and even PRW1's accepted 483.60
  would be uncovered.
  - v8f covers exits inside Q, the band of every open record.
  - An exit outside Q needs a mark move of more than σ past every opening mark. That is the event `window_path` excludes too.
- **Drains** (any case; permissionless) are not checked against the range. A Drain moves a receiver leg (a few atoms; the
  receivers count in aL / aS) into the LP at the live mark, or (case 3) nets it against an opposite LP. That is a covered exit for
  the model, so inside Q it keeps the lock (`exit_long` / `exit_short`), and outside Q its cost is that of an exit of a few atoms.
  A first v8f build also checked the range on Drain case 0 / 4. It was dropped for two reasons: no row could separate it (the
  receiver legs are too small), and it could refuse a Drain an exit route needs once an out-of-band move had broken the range lock.
- **σ lowering (LOW-2).** A SetDials that lowers σ runs no check (`lock_lowered` covers the lock at the new σ, not the old band).
  If riskAuth is the LP's own key, the LP can lower σ and then withdraw to the lower band's lock against holders who opened under
  the higher σ. The holders rely on riskAuth: a trust assumption, not enforced on chain. The cfg shows riskAuth and lpAuth, so an
  app can warn when they are the same key.
- **Funding** is charged to the settled equity and moves the equity at every mark of the range by the same amount. The model
  excludes it (no funding event in `REv`), as v8e's `noFund`.
- **The outsider pin (MED-1 class; rows PIN).**
  - Who: anyone. Cost: one atom of opening notional plus the record's rent, plus the margin of any exposure they add later.
  - Effect: one atom at mark p extends the range to p, and from then on every gated fill and every LpWithdraw must hold the lock
    at p on the then exposure.
  - Amplification (PIN1, market S, LP 2,000): eve's atom at 100, then a fall to 40. A sybil opens the largest long that the
    range lock still admits at 40 (17.22 u; a hedging short gets 0). The LP's withdrawable is then 0.00 against a live headroom of
    1,613.88, for 207.74 of the sybil's IM: 7.76×. The extra requirement is about (hi/x − 1) × the live requirement plus the
    charge on the sybil's units. On v8e the same pin held the LP at 0.00 with a hedged 30 u / 30 u book (pre-review MED-1). On v8f
    the range lock refuses opens past that point instead.
  - No time decay (PIN2).
  - Escapes: the lock relaxes as exposure leaves (PIN3: when the sybils close, the LP withdraws to the lock on what remains), and
    the pinner's own close at any mark clears the range when records reach zero (PIN4). The LP cannot clear another holder's atom
    on chain.
  - Honest flow produces the same lock with no attacker: an old record plus new open interest after a large move.
- **The pending gain (LOW-1, v8e PRKM2).** After a move in the LP's favour, the lock at p0 reads low by the LP's unrealized gain.
  The LP, or anyone, realizes it permissionlessly: RefreshLeg on the losing holder first, then RefreshLeg on the LP. After that
  the equity at the range ends counts the gain. The LP does not have to wait for the holders to close.

Rows (TESTED, e2e/v8/rc-ratchet-e2e.ts sha 18950210, market S; each a single path): LATE (HIGH-1), EXIT20 / EXIT40 (HIGH-2),
MIR (the mirror route), HTD (hedged to directional), SYN (lo binds), RHI (hi word and spread), PIN (MED-1, asserted). All are RED
on v8e 8697c226 (LATE4, EXIT204-205, EXIT404, MIR4, HTD4, SYN1, RHI1, PIN1) and GREEN on v8f f1b26dba; all 83 v8e rows still
pass (PMF1 and PDO2 re-expressed, PMF2 re-measured 2,052.01 vs 2,100.01). XGR2 / XGR5 / PKO2 / PRG2 are equal to v8e
(9,976.84 / 10,088.18 / 9,940.08 / 1,322.40). Numbers and runs: ci/ltv-evidence.txt (v8f block).

**A: cohort ranges (BRIEF rc-cohort-a; PREREVIEW-v8f HIGH-1, HIGH-2, MED-1; DECISION-rc-anchor-1219 option A).** v8f's one range
never narrows while any record is open: a 1-atom holder, or an honest holder left open after a drift, pins every lock to the widest
range ever seen (HIGH-1). A splits the range into at most 4 cohorts, each with its own `[lo, hi]` and its own record sums.

Storage (cfg 552 → 720 B, version byte still 6; the LTV reads only bytes < 456, so its v7 binding is unchanged):
- @552 `coEpoch` (u64, the newest epoch ever opened); @560 + 40·i, i < 4: `{fe, aL, aS, lo, hi}` (first epoch, raw record sums,
  range). A slot is live iff `aL | aS ≠ 0`; a slot whose sums reach zero drops out with its range.
- Record v3 = 88 B (version 3), its cohort epoch u64 @80. A v2 record (80 B) reads epoch 0. A record belongs to the live slot with
  the largest `fe ≤ epoch` (`coFind`, model `coFindN`).
- Op 15 GrowCfg `[rcfg(W), mkt]` grows a 552 B cfg in place (the caller pre-funds the rent). Open records become the legacy cohort
  (slot 0, `fe = 0`, sums `rcLong` / `rcShort`, range = the v8f range, or the live mark with none stored). InitRec (op 7) on a v2
  record upgrades it to v3 (epoch 0). An open on a v2 record that needs a new epoch is refused (1032).

Membership (`coRec`, every fill; SyncRec / Split: `coMove`):
- The record's old `(side, mag)` leaves its cohort and the new one enters one, so the sums stay exact.
- No opening part (covered exit, hand-off): same cohort, range unchanged.
- A fresh or flipped open joins a live cohort if the hull with its mark stays within the width (`hi·1e4 ≤ lo·(1e4 + σ)`). Any
  live cohort qualifies, not only the newest; among those that fit, the newest wins. Joining an older one stops a mark round trip
  from burning a slot. Otherwise the open starts a new cohort `[m, m]`.
- A continuing record (same side, part still held) extends its own cohort if that stays within the width or if it is the sole
  member. Otherwise it moves alone to a new cohort `hull(own, m)`.
- With 4 live cohorts, a new one first merges the epoch-ADJACENT live pair with the narrowest hull (`⌊hi·1e6/lo⌋`; on a tie the
  first in slot order). Sums are added, the range becomes the hull, and the older `fe` is kept. Adjacent epochs keep the mapping:
  every record of either cohort maps to the merged slot.
  - PREREVIEW-A HIGH-1: merging the two OLDEST folded a long-lived cohort into a far one. The merged range never narrows while a
    member is open, so four temporary 1-atom cohorts on a 3x drift and back left a hedged 20/20 book at 7,780 against 1,527
    (row DRM).

The lock (`coOk`; 1035 on gated fills and σ raises, 1029 on LpWithdraw src 0 under open records):
- `lpHeadP` at `lo` and at `hi` of EVERY live cohort.
- The charge at an end x of cohort k (`coCharge … lo_k hi_k`, `coEndOk`) is the sum of three terms:
  - each live cohort j's v8f charge on the HULL of its range and k's (`qhi = max(qhi_j, qhi_k)`, `qlo = min(qlo_j, qlo_k)`). This is
    PREREVIEW-A MED-1: an older cohort's record may exit anywhere in k's band while the mark is there. For a point cohort it is j's
    own band; otherwise it is at most k's own width;
  - the receivers' few atoms on the hull band;
  - the exit fee Core takes from the LP on each hand-off (MED-1): `⌈⌈aL_j·qhi_j/1e6⌉·fee/1e4⌉ + ⌈⌈aS_j·x/1e6⌉·fee/1e4⌉`.
- σ lowering is refused while records are open (HIGH-2, 1035); flat, it lands. A raise checks the lock at the new σ.

What holds (models PROVEN in `CapitalV8.Cohort`, kernel-checked):
- The lock at both ends of every cohort gives the lock at every mark of every cohort range (`cohort_lock`).
- A covered exit inside its own cohort's band keeps it, fee included (`exit_long_c`, `exit_short_c`).
- Any record's covered exit at a mark inside cohort k's band keeps k's lock, fee included: the A2 property for k's holders
  (`exit_long_k`, `exit_short_k`, `exit_in_band_k`, `run_inv_k`).
- Table coverage: after any membership step, every open record's opening marks lie in its cohort's range
  (`cov_join`, `cov_create`, `cov_own_*`, `create_join_ok`).
- Per-holder safety (`holder_safe`). Rounding: `fee_sound`, `chC_sound`.
- The UInt64 → Nat refinement of `coCharge` / `coRec` is ASSUMED, as for `stressReq`.

What does not hold (disclosed):
- **A held record pins its own cohort.** The record's cohort keeps its range until the record closes. A 1-atom holder still costs
  the LP the lock at its cohort's ends, but only its own cohort's. Once the record closes the cohort drops out, and the drift and
  free pins return to the v8c/v8e numbers (rows DR3 / DR10 / PINF / PINH, e2e/v8/rc-cohort-e2e.ts).
- **Per-cohort excursion (row HTD4b).** Cohort k's lock reserves every record's exit at a mark inside k's band (`exit_in_band_k`).
  An exit at a mark OUTSIDE k's band, but inside another live cohort's band, can leave k's stress lock short until it is restored.
  - HTD: alice / bob hedged at 100, carol / dave at 60; the LP withdraws at 60, then bob exits at 60. Cohort [100]'s slack at
    100 falls short by about the v8e amount (v8e: −401.20; v8f, whose one range [60, 100] reserved it: +238.80).
  - The holders' closes land (HTD5), and no refused exit is known.
  - The next gated fill or LpWithdraw must restore every cohort's lock.
  - Closing this fully means charging every record on the union of all live bands at every end. That is v8f's charge, which is
    paid while far cohorts are live.
- **Merges.** When a 5th cohort is needed, the narrowest adjacent pair merges, and that pair's range never narrows while any member
  is open. An outsider who holds atoms in 3 cohorts at σ-separated marks can choose which pair is narrowest. That pin is bounded by
  the narrowest gap, about one extra σ width; a far end is never folded into a long-lived cohort unless it is the nearest one.
- **The free in-width pin (PREREVIEW-A LOW-1).** A 1-atom open and close within one σ width of a live cohort widens that cohort
  until it empties. Example: a hedged 20/20 book in `[100,100]`, eve's atom at 120 → `[100,120]`, which costs 2,152.16 against
  1,526.80 (625.36 USDC of LP withdrawable). It is bounded to one σ width per cohort and cannot be ratcheted, unlike v8f's PINF.
- **Legacy aggregates (INFO).** GrowCfg trusts `rcLong` / `rcShort` as the legacy cohort's sums. If they are already below the sum
  of the v2 records (inexact v8f state), the legacy cohort can empty early and those records can then only exit in full. Run
  SyncRec on the v2 records, and GrowCfg in the program-upgrade transaction (between the two, every op on the 552 B cfg is
  refused).
- Core rounds the per-exit fee to ≤ 2 atoms more than the model.
- The charge does not subtract the one fee the requirement already reserves. This is conservative, about 2–4 USDC less
  withdrawable on a hedged book than v8e.

**The down-walk (council lean-ltv-r6 A2) on v8e.** On RC 54f02ed6 every landed LpWithdraw src 0 was an anchor. Withdrawals at marks
100, 84, 70.56, 59.27, 49.79 and 41.82 took 1,369.33 of 2,006 (r6 attacker log; this file's rows PRW / LRW reproduce it), and then
a holder close at mark 119 was refused 107. On v8e the same walk takes the headroom at p0 (483.60) and nothing after.

Rows (TESTED; `e2e/v8/rc-ratchet-e2e.ts`, runner `e2e/v8/e2e-ltv-rcv8-close.sh`; each a single path; P = a plain `lpAuth` key,
L = LongTailVault v6 ad3be625, which has no creator lock of its own; counts and logs: `ci/ltv-evidence.txt`, v8e block). LP take in
USDC; v8d = f61ecde4 (r8):

| row | path | RC 54f02ed6 v8c (RED) | v8d | v8e |
|---|---|---|---|---|
| PRW / LRW | hedged pair 20 u at 100; LP withdraws to the bound at 100, then at 84 / 70.56 / 59.27 / 49.79 / 41.82; mark 119; both close | 483.60 + 885.73 = 1,369.33; closes 107 | 483.60, then 0 | P: 483.60, then 0 (1029); L: 0 (1029, read-only cfg); closes land; full exit when flat |
| PRKD / LRKD | the same book; second withdrawal at 81; closes at 119 | 289.25 more | 0 more | 0 more; closes land |
| PRKM / LRKM | max-leverage market, alice long 20 u; second withdrawal at 85; close at 115 | 96.36 more | 0 more | 0 more (PRKM2: the pending gain, above); close lands |
| PWT | no withdrawal at 100; the mark falls to 84 | 727.18 (live at 84) | 483.60 | 483.60 (the headroom at p0) |
| PDO | after the first withdrawal and a fall to 84, a third party opens 1 atom | 243.58 | 0 | 0; p0 stays 100 |
| PSD | σ raised 2000 → 3000 at 100 (LP 4,000); the mark falls to 84 | 2,340.62 | 2,023.40 | 2,023.40 (the lock at p0 at σ 3000) |
| PSD2 | the mark moves in the LP's favour, it withdraws to the lock at p0, then a σ raise the live lock admits | - | - | refused 1035: at σ 3000 the live lock holds (1,161.38 ≤ 1,442.40) and the lock at p0 does not (1,382.60 > 1,122.40); σ stays 2000 |
| PUL | LP long vs bob short; mark 90: the re-mark credits the loss since p0 | - | - | 791.83 (the live lock binds; at p0 879.59 with the credit, 679.59 without); bob closes at 81 |
| PUP (CHEAT) | a v8c word under open records; PUP4: a v8d word (code 1) | 483.60, then 243.58 at 84 | 483.60, then 0 | 483.60 then 0; PUP4: the v8d code is ignored, one anchor at the first withdrawal, then 0 |
| PRO | open records: LP withdraws with the cfg read-only | lands | 1029 | 1029; writable lands; read-only lands once flat |
| PRV (CHEAT) | rcLong forced to 1 | ACTIVE: lands | ACTIVE 1029; RESOLVED lands | ACTIVE 1029; RESOLVED: 1,000 lands; TOMBSTONED lands |
| PRKM4a / PRKM6 | records reach 0; a new holder opens 2 u at 115 | - | code 0; new budget 234.51 | p0 cleared; new p0 115; the LP withdraws 234.51 |
| XGR (r8 A6) | alice 2 u; eve max open 177.78 u then closes; carol 1 u, eve 1 atom held | 9,976.84 / 10,088.18 (live lock only) | 0.04 | XGR2: 9,976.84 after eve closes; XGR5: 10,088.18 with eve's atom held; XGR7 eve's close clears p0 |
| PKO | peak OI by bob / carol (no attacker), then they close | 9,940.08 | 0.04 after they close | 0.04 at the peak, 9,940.08 after |
| PRG | alice 20 u + bob 1 u; withdraw at 100; mark 90; alice closes (LP realizes 210.00) | 1,338.01 | 0 (budget spent) | 1,322.40 (live 1,338.01); bob closes at 119 |
| PMF | fills at 100 / 95 / 90 / 85 / 85 short / 80 and a partial close; withdraw at 80; all close at 119 | 2,832.61 (closes at 119 still land on this path) | 2,742.82 | p0 stays 100; 2,100.01 (live 2,832.61); every close lands |

The suite (test sha256 0c37e592) is 83 ok / 0 failed / 12 info on v8e 8697c226; 49 ok / 32 failed on 54f02ed6 (every ratchet row
above, plus PSD2, PUL1, PMF1-2, PUP4-5 and PRKM6, which read p0); 19 ok / 9 failed with SCEN XGR,PKO,PRG,PMF,PUL,PSD on v8d f61ecde4
(XGR2, XGR5, PKO2 and PRG2 are the r8 A6 liveness rows; PSD1-2, PUL1 and PMF1-2 read p0). Each new check has a mutant killed by a named row; four are killed by the kernel instead (`make-variants-risk-v8.sh`
header, `ci/check-risk-mutants.sh`).

**Measured rows (TESTED, each a single path).** FUND / HF / R9* / OSC rows were measured on ELF 9caf1d01, and the v8f final
pass re-runs them on the v8f ELF (lane v8f RESULT.md). The band is two-sided (PROD-020). On a fundingCfg = 0 market K is the
mark, and a one-way 20% adverse move is a special case.
- **σ after the lock (council r13 #1; lane v8f; rows SD / SDC, risk-fund-e2e.ts).** The R9S book (W 300, L* 304) at its lock
  at σ 2000 ($7,916.13 settled vs a lock of $7,916.00; at σ 3000 the lock would be $11,109.00).
  - SD.4: SetDials at the same σ with no extra accounts lands.
  - SD.5: a raise to 3000 with [lp, rxL, rxS] is refused 1035. SD.6: the raise with no accounts is refused 1035. SD.6b: σ is still 2000.
  - SD.7-8: the mark rises 25%. Alice is refused 108 (Core, on the LP), and SD.8 checks that the mark is above the stored σ's band top,
    so the refusal is outside the risk window. On 9caf1d01 the raise lands (SD.5 / SD.6 / SD.6b RED), σ reads 3000, and the
    same refusal sits inside the stored σ's band (SD.8 RED): the r13 #1 gap on the ELF.
  - SDC (controls): with the LP topped up to cover σ 3000, a raise with no accounts is still refused 1035 (SDC.6), a raise
    with RX_L in the LP's slot is refused 1021 (SDC.5), and a covered raise lands (SDC.7, an anchor). A lowering to 2000 with
    no accounts lands, and the lock holds there (SDC.8b, an instance of `lock_lowered`).
  - Mutants of the guard (make-variants-risk-v8.sh, killed by named rows): Rc8DialsNoLock (no check: SD.5), Rc8DialsOldPad
    (checked at the old σ: SD.5), Rc8DialsLe (the same σ also needs accounts: SD.4).
- **Others' hand-offs above the band (council r12 veto; PROD-022; rows HF1 / HFC, risk-fund-e2e.ts).** A flat LP whose W is
  1000.1 (an outsider's RC long closed P2P) sits at its lock on a funding market (cap 10%/8h, maxMove 0.4%). Alice is short 0.1
  and mallory short 1000 through the RC. Longs pay funding until K is at the band bottom (−20%). The mark then rises with equal
  funding, so K stays at −20%. Mallory hands her 1000 into the LP at mark mh. K and the mark both return to +20% (every update
  in band), and alice closes.
  - HF1 (mh = +40%): mallory's hand-off fee at +40% exceeds the lock's fee term at +20%, so `hfees` fails. Alice is refused
    (outside the risk window; not claimed).
  - HFC (mh = +20%): `hfees` holds with equality (120,000,000 + 12,000 atoms = one fee on W = 1000.1 at +20%), and `hb` / `hp`
    hold (row HFC.6.band-hb-hp). Alice lands with no deposit.
  See the lane RESULT.md for the measured numbers.
- **Favourable excursion (council r11 veto; PROD-020; rows FUND22 / FUND23 on the unchanged ELF 9caf1d01).** Why the lower
  edge matters for a short LP: units handed into the LP while K is below p0 − 20% (the LP gains there, and covered hand-offs do
  not check the lock) and then carried back to the top of the band move by more than the 2σ per unit the lock covers. Book: LP
  short 296, short records alice 2 + mallory 100 (W 398, L* 500), at its lock $12,435.76. Longs pay maximum funding with a flat
  mark until K is at the trough; mallory hands her 100 off into the LP there; shorts pay the funding back (Σ funding 0); the mark
  rises to +19.9%. FUND22 (trough −23%: `hb` fails, so the promise is not claimed): alice is refused 107. FUND23 (trough
  −19.8%: inside the band; `hbook` literally false while the LP's funding gain is pending): alice exits with no deposit. See the lane RESULT.md for the measured numbers.
- **Funding (PROD-018, rows FUND20 / FUND21 on the unchanged ELF 9caf1d01).** The R9S book on a funding market (cap 10%/8h),
  each update moving the mark +0.1% with maximum adverse funding (the whole remaining maxMove budget, 0.1%, paid by shorts):
  at a K move of +19.9% (mark +9.96%, 95 updates) alice and bo both exit with no deposit; at +21.5% (mark +10.7%, 102 updates)
  alice is refused 107. The LP's settled-equity drop equals 296 × the K move (row FUND*.4b). Lean calibration
  (scratch FundWalk.lean): lands through +21.02%, first refusal at +21.24%. Funding alone (no price move) uses up the band once
  accrued funding reaches about 21.7% of the mark (the lock's MEASURED edge, not the promise): at a 1%/8h cap that is about 7
  days, at 10%/8h about 17 h. The band `hb` alone is used up earlier: at 10%/8h after 32
  half-hour updates (16 h; 33 are out, self-attack r6 A1), at 1%/8h after about 160 h (6.67 days); 400 ms slots.
  A full day of maximum funding at a 1%/8h cap uses about 3 of the 20 points (funding is charged on the current mark, so at
  most 3.6 points with the mark at +20%).
- Short side (mark rises): the edge sits just above σ. For the shipped book, R9S20 (+20%) and R9S205 (+20.5%) land and
  R9S21 (+21%) is refused 107; the model edge is ≈ 20.63%.
- Long side (mark falls): the IM falls with the mark, so the edge is wider. R9L22 (−22%) lands and R9L23 (−23%) is refused;
  the model edge is ≈ 22.8%.
- Two-way paths: OSC8 (−8%, then mallory's flip, then +8%) and OSC20 (the same at ±20%) land with no deposit. OSC8 was
  refused 107 on the v8b-1 ELF 3674f773.
- Opposite-side exits (case 3, mode 1) reduce both legs and need no LP capital. They land until the LP's settle is bankrupt
  (≈ 26.1% here). TESTED, not covered by `window_path`.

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

**Outside the risk window (no gift-free same-side exit exists in Core).** When any row of the table fails, the promise does
not hold. Examples on the ELF:
- K past σ on the side that drains the LP (R9S21, FUND21);
- K past σ on the other side, with a leg handed in down there and K back in band (FUND22);
- others' hand-offs above p0 + up (`hfees`, HF1).
A same-side hand-off may then need LP capital the LP does not have.
- By `pool_dominates`, no re-split of RC capital helps.
- Withdrawing anything from the LP needs its IM.
- Core liquidation of the LP does not free a same-side holder:
  - mode 1 is a takeover by a third party with IM (solvent LP only), and it moves the problem, not the holder;
  - mode 0 runs ADL against the OPPOSITE side and leaves the LP flat with ≈ 0 equity, so a later hand-off into it still needs IM.

What a same-side holder can do past the window, with no gift: **wait / P2P / wind-down**:
- wait for a lock check that passes (an open or uncovered fill, a Drain of case 0 / 4, a SetDials σ raise; v8e: an LpWithdraw src 0 too, which must also keep the lock at p0), which re-arms the
  band at the then-current mark and K (it lands only if the LP then covers its lock); a reversal of price or funding may let a
  hand-off land again, but after an excursion that is not promised;
- trade P2P with any willing Core counterparty;
- on a stale oracle, StartWindDown and then ClearDeadLeg (permissionless).

Core-alone baseline (ROOTCAUSE.md v8e). Without the RC, Core offers a holder on a live, fresh-oracle market no exit without a
counterparty who signs and posts margin (P2P). It proves the stale-oracle exit (`can_always_exit_stale_market_bounded`,
Percolator/Verify/Liveness.lean:5804) and the permissionless dust clear. A refused RC hand-off leaves the holder exactly at
that baseline: nothing is lost or locked.

Park (a refundable ≤ IM + fee claim) is not built (owner decision, PROD-016 follow-up). The funding-horizon lock term (option
(c) of NEEDS-KHUBAIR v8b §0) is not built; it would be an opt-in dial if long-tail funding markets show sustained capped funding.

**User doc paragraph (exits; PROD-022, minimal).** "While the pool is inside its risk window and your own position is solvent, you can close your whole position with no deposit from anyone. One exception: if your position and the pool's differ by a single atom, the close may first move a top-up, sized on-chain, from your own wallet. Outside the window, for example in extreme moves, you may have to wait, trade peer-to-peer, or use wind-down."
- "Risk window" = every row of the table in "The risk window (exact)" above. No other meaning is intended, and the text gives
  no numbers.
- "Your position" is one opened through the pool and covered by your RC record.
- PROD-022 fixed the owner text. Two route facts outside `window_path` are added so that it stays true, and "Outside the
  window, for example" replaces "In": the window can also end without an extreme move, as in HF1's earlier hand-offs (lane v8e
  product call). The two route facts:
  - "your own position is solvent": Core settles the holder's leg first, and a bankrupt settle refuses;
  - the case-5 sentence: when |q − c| = 1 effective atom and Core does not net the leg, the Split may draw a top-up from the
    holder's wallet (see "Receiver top-up").
- "Close your whole position" maps to the routes below:
  - cases 0 / 1 / 4: `window_path` (model);
  - case 3 (the LP opposite, both legs reduce, no IM check): ARGUED + TESTED, not a theorem. It lands while neither settle is
    bankrupt. Inside the risk window the LP's settled equity is ≥ IM + fee on W at p0 + up (the `hdrain` step of
    `window_path`), but no theorem maps that to Core's mode-1 bankruptcy check. Measured: lands until ≈ 26.1% here;
  - q = 0 (Core dust): Core ClearDeadLeg of her own leg, no capital (the route is `ExitV8.solo_exit_v8`);
  - stale oracle / WINDDOWN: Core StartWindDown, then ClearDeadLeg; permissionless, no capital
    (`can_always_exit_stale_market_bounded`, Liveness.lean:5804);
  - case 5: the exception.
- "Wait, trade peer-to-peer, or use wind-down" is the Core baseline, not a promise that any of them lands at a given time.
(client `EXIT_WINDOW_TEXT`, client/risk-exit.ts.)

**Receiver top-up (council r10c #3 / #4).** With the holder's 4 token accounts appended, Split (op 13) runs Core
DepositCollateral itself from the holder, sized by `rxSplitNeed` + `shortfallTo`:
- `rxSplitNeed` = IM(e + j + 1 + 4) + fee on that + fee(j);
- `shortfallTo` adds the receiver's settle DEBT (`settleNet`), so the deposit covers Core's settle first.

The RC books the deposit in `rxHeld[side]` (cfg v6, 552 B, @536/@544) and logs event 168. LpWithdraw from a receiver now needs
`IM(leg + 4) + fee + rxHeld ≤ settled equity` (`rxWdOk`, 1037), so lpAuth can never take a holder's top-up, before or after a Drain.
- Rows: TOPD.2-3c (a receiver in debt on a minMm-1 market at −20%, forced Split: the case-5 exit lands; the top-up includes the
  debt; client == event == token delta; 70 atoms, below the holder's IM on this book); TOPD.5 (lpAuth refused 1037 for the top-up after a Drain); TOPD.6 (v8d: after a
  third party adds 100 atoms, lpAuth takes exactly what is above gate + held, TOPD.6b one atom more is refused 1037, TOPD.6c the
  held top-up stays).
- `CapitalV8.split_topup_ok` proves exactly this: if the receiver's settled equity E ≥ `bookReqN(e + j + 5) + fee(j)` (what the
  top-up targets), then the Split's Core buyer check and the post-Split `rxCovers` hold. It states NO bound on the top-up's size.
- Top-up size: set on-chain (`rxSplitNeed` + `shortfallTo`); no bound is proved. The earlier claimed bound "≤ IM(j+1 atoms) +
  fee(j) + debt" was false (council r12 #2): 17 > 13 atoms at +20%, and 12 > 11 at a flat mark with a 6-atom receiver leg,
  because the receiver's IM(e + 4) can grow since its last gate.
- When the Split is needed (dust residual, stated exactly):
  - In case 5 the RC sends a plain close-all whenever Core's own netting closes the leg (`exitQty` in RiskController.lean,
    risk-plan.ts closeAllPlan); the holder then deposits 0. That is every oi = raw state checked (EC5.1, SPLIT.5, SPLITUNC.2,
    RXF.2b, PX.1).
  - A NEEDED Split was found only with a prior ADL on a side (oi < raw) and dust legs (ADL5.3b-5.6: top-up 1 atom; the r12
    veto check's grid: 756 states, e.g. LP short side oi 4 / raw 6, LP raw 3, holder long 1 atom: top-up 11 vs own IM 5
    atoms).
  - A top-up above the holder's own IM there needs minMm ≤ about 22 atoms at a $100 mark (27 at $120). At the shipped minMm
    of 1 USDC it is 1 atom against her IM of 1,000,000.
  - This is a grid search, not a theorem. InitRisk sets no minMm floor (Core needs minMm > 0, SO:89).
  - TOPD.3's 70-atom top-up is a FORCED Split (the test builds the Split directly), not a needed one.
- Residual: `rxHeld` only grows. Any later receiver loss is borne by that held amount before lpAuth's own capital in the receiver,
  so lpAuth's receiver withdrawals are over-locked. This is LP-side liveness only.

**Closed market (v8d).** (beta-accept LOW-1; not the text-only lane lean-risk-v8d below.) Core a653dcf CloseAccount
(SimpleOps.lean:314-350) lets ANY signer tombstone a RESOLVED market whose insurance, insFronted, buffer, realizedPool,
rewardAccrued, totalPosPnl, OI, raw basis and active legs are 0: the data is zeroed, the magic becomes MAGIC_CLOSED, the lamports
go to a `dest` account the signer names, and the account is deleted at the end of the transaction. On v8c (54f02ed6) LpWithdraw then failed
`checkBoundMkt`, so the LP's and the receivers' capital could not leave (rows RC2, RS1 RED).
- The rule (`boundMktClosed`; pure model `mktClosedB`). LpWithdraw (op 5, src 0 / 1 / 2) is CLOSED when the account passed as
  `mkt` is at the cfg's market key and is not the bound market: owner != cfg.percProg, or dataLen != Market.size, or magic !=
  MAGIC_MARKET, or market.dex != cfg.dex, or market.marketId != cfg.marketId. Market data is read only after owner and size.
- CLOSED branch (`lpWithdrawClosed`): no market check, no `W <= N`, no `lpCovers` / `rxWdOk`. Core Op 7 WithdrawCollateral from the
  source with NO trailing account (`cpiWithdrawFlat`); for a receiver, `rxHeld` of its side <= capital + totalLockedMm afterwards
  (1037: holder top-ups stay); event 169 `[amount, src, 0, 0]`. Every other case (a live bound market, or any account at another
  key) runs the v8c path unchanged, so a substitute is refused by `checkBoundMkt` (1020 / 1021).
- Why it cannot fire on a live market (code reading of Core a653dcf; ASSUMED for any other Core build): a market's magic, marketId
  and dex are written only by CreateMarket, on a fresh account; the magic is rewritten only by CloseAccount (RESOLVED and drained);
  no Core op reassigns or resizes a market; marketId is the dex's `nextMarketId`, which only increases, and Core has no op that
  closes or re-creates a dex. InitRisk checked the market's owner, size, magic and dex and copied its key and marketId. So while the
  bound market exists all five facts hold. PROVEN of the model only: `mktClosed_never_bound`, `mktClosed_only_if`,
  `mktClosed_needs_key` (RiskController.lean).
- Core is the backstop: Op 7 with no trailing account refuses every active non-flat leg (`stalePortfolioLeg`, VaultOps.lean:79-89,
  Kernels.lean:370-403) and still checks capital + totalLockedMm >= totalIm. ResolveMarket needs every leg flat
  (SimpleOps.lean:294-297), so a closed market leaves none.
- A market re-created at the same key (whoever holds the key can CreateMarket after the deletion) has a new marketId: CLOSED
  (row RR2). Close and withdraw in one transaction: the tombstone fails the magic: CLOSED (RS1, RS2).
- `checkBoundMkt` binds dex too (v8d), for every op that calls it: a market of another dex at the bound key is refused 1021
  (row RF.dex-crank-refused).
- Holders are not stranded by a close: a holder's Core portfolio is the holder's own (Split / exits sign with `holderOwner`), and
  Core Op 7 of a flat portfolio needs no market (VaultOps.lean:59-90). Records (op 7) hold rent only and have no close op, before
  or after a close (pre-existing). Holder top-ups (`rxHeld`) stay in the receiver as before: lpAuth cannot take them (1037), and the holder has no op to take them back
  either, before or after a close (pre-existing; "Receiver top-up", Residual; row RC3).
- Rows: e2e/v8/ltv-rcv8-close-e2e.ts RLC (live control), RSUB (substitute), RC, RS, RR, RF (RF is a `surfnet_setAccount` CHEAT).
  Mutants Rc8d* (make-variants-risk-v8.sh), each killed by a named row: ci/ltv-evidence.txt (v8d block).

**Per-case landing conditions (q = holder close cap, c = the LP's opposite cap; holder solvent; oracle fresh, ACTIVE).**
| case | steps | lands iff (no other party's signature or capital) |
|---|---|---|
| q = 0 | Core ClearDeadLeg (own leg) | the leg is Core dust (F1): permissionless, no capital |
| 0 | hand-off of q into a flat / same-side LP | LP 108: free capital ≥ fee(q at p1); LP 107: equity ≥ IM(post leg) (+ADL dust, minMm). `window_path`: Core's requirement holds when every row of the risk-window table holds (model) |
| 1 | Core ClearDeadLeg (LP dust leg), then case 0 | as case 0 with post = q ≤ W |
| 3 | mode 1 of q (both legs reduce) | neither settle bankrupt (no IM check on a pure reduce) |
| 4 | mode 4 of c + q2 (the LP closes c, takes q2 on her side) | as case 0 with post = q2 ≤ W (`route_of_case` gives ∃ q2; grids tie q2 to the runtime) |
| 5 | Split j ≤ 4 atoms into her receiver (RC top-up from her tokens), then case 3 / 0 | 1032: her record covers the atoms Core burns; 1037 after the top-up, by `split_topup_ok`; the top-up is sized on-chain, and no bound is proved (see "Receiver top-up") |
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
- ELF sha256 dddc00ba…, 97,024 B (v8f; lean-svm 24dcb46 --certify, 4 stages CERTIFIED), pinned in ci/risk-elf-hashes.txt and
  e2e/risk-elf.sha256. 9caf1d01 (v8b-v8e) is the RED of rows SD / SDC. The v8b-1 ELF 3674f773 (loss on W) is kept for the OSC RED.
- RED is the reviewed ELF 450063d1; GREEN is the ELF above. Both are listed in the lane RESULT.md.
- v8c (PROD-018): no ELF change; FUND20 / FUND21 GREEN on 9caf1d01 (e2e/v8/risk-fund-e2e.ts, lane lean-risk-v8c RESULT.md).
- v8d (PROD-020): no ELF change; the window is stated two-sided everywhere; FUND22 / FUND23 on 9caf1d01 (lane lean-risk-v8d RESULT.md).
- v8e (PROD-022): no ELF change. The user text is minimal; the risk window is defined as every `window_path` hypothesis (table
  above). New rows HF1 (not claimed) / HFC (lands) are in risk-fund-e2e.ts; lane lean-risk-v8e RESULT.md.
- v8f (council r13): the first ELF change since v8b. A SetDials σ raise is a lock check (1035); `CapitalV8.lock_lowered` covers
  a lowering. Rows SD / SDC are RED on 9caf1d01 and GREEN on dddc00ba, and three guard mutants are killed by named rows. The window
  text is synced across companions/ (lane v8f logs/grep-window.txt). lane lean-risk-v8f RESULT.md.
- v8d LOW-1 (beta-accept, "Closed market (v8d)"): ELF 02e3b533ce0362267a5a3b17487de7610007914f5ac320e983ecf2b08f4cd368 (101,104 B, CERTIFIED),
  RED 54f02ed6 (v8c, section 2.12). Runs: ci/ltv-evidence.txt (v8d block).
- v8d PROD-030 (beta-accept, "The anchor"; same RC version as LOW-1): ELF f61ecde4d26b57600f05a9066151d2f1d65d6a54601adb4f666f4c3dd7bb9861
  (102,296 B, CERTIFIED; it replaced 02e3b533). Runs: ci/ltv-evidence.txt (v8d PROD-030 block).
- v8e PROD-031 (beta-accept, "The anchor": the stored mark p0 replaces the v8d budget; same RC version): ELF
  8697c226bf09d8c1457aa6c9c55e3e1dace2e6ea2061d594c8cdbdbbb49d7035 (103,976 B, CERTIFIED), pinned in ci/risk-elf-hashes.txt and
  e2e/risk-elf.sha256 (it replaces f61ecde4). Runs: ci/ltv-evidence.txt (v8e block).
- v8f range (beta-accept, BRIEF-v8f, "v8f: the anchor RANGE"; same RC version, cfg 552 B, version byte 6): ELF
  f1b26dba8ff485be0a8c76b728c32c4232d1d80de54aa95a6aaf2f682a83ab2a (107,240 B, CERTIFIED), pinned in ci/risk-elf-hashes.txt and
  e2e/risk-elf.sha256 (it replaces 8697c226). Runs: ci/ltv-evidence.txt (v8f block).
- v8g (council r14; lane lean-risk-v8g): text only, ELF dddc00ba unchanged. This file is the SINGLE SOURCE for the risk window and
  the anchor (see "Single source" below); the hbook row now says the runtime does not ensure `hlock` at the lowered E0.

**Single source (v8g).** Each guarantee below has ONE statement, in this file. Every other text under companions/ (the
RiskController.lean header and docstrings, CapitalV8 docstrings, client/risk*.ts, the e2e headers, labels and printed strings,
CLAIMS) is a pointer to it ("spec docs/risk-spec-2.11.md ...") or says nothing about the guarantee. The one exception is the user
text `EXIT_WINDOW_TEXT` (client/risk-exit.ts), which must exist as text and is the only restatement; it is minimal by design (C2).

| guarantee | the one statement |
|---|---|
| what the risk window is, and who ensures each of its binders | "The risk window" and its table |
| where the window is anchored (which calls restart it) | "The anchor" |
| σ after the lock (SetDials) | the σ row of the table, and "The anchor" |
| what happens past the window | "Outside the risk window" |
| the formal statement (hypotheses, conclusion) | `CapitalV8.window_path` (the signature; the docstring says nothing more) |

`ci/check-single-source.sh` greps companions/ for the guarantee's key words and fails on a hit outside the pointer allow-list.

### 2.12 InitRisk authority (M4b, RiskController v8c; lane lean-integration-owner2)
**Why.** Before v8c, InitRisk checked the Core accounts and never asked WHO called it, so any wallet could bind a second RC cfg (own
`lpAuth`, `riskAuth`, dials, LP portfolio) to someone else's market and an app that listed "the" cfg of a market listed the stranger's.
Funds at risk were a trader's own deposit against a counterparty book the attacker chose (user deception / listing integrity, not a
drain of an honest LP). Core's Market has no admin field (Percolator/Layout.lean `Market`; birth-frozen keys: oracleAuth,
rewardRecipient, insuranceAuth, bufferAuth), and every key of a Launcher market is a PDA, so the authority has to be derived.

**Rule (the one statement; `initAuthOk` in RiskController.lean).** InitRisk (op 0) is accepted only if the payer (a signer) controls the
market's immutable `rewardRecipient`:
1. directly: `payer == market.rewardRecipient` (a wallet-fee market); or
2. through an optional 8th account `mrec` (read only when 1 does not hold) that vouches for it. `mrec` is owned by the program P whose
   PDA `["lspl", mrec, mrec.splitBump]` (under P = the account's owner) equals `market.rewardRecipient`; it has size 272 and magic
   "PLMR", `mrec.market == market` and `mrec.creator == payer` (the Launcher's MarketRecord: `RecOff` size 272, splitBump @4, market @40,
   creator @72; ci/check-rc-launcher-layout.sh keeps the RC constants equal to Launcher.lean and client/launcher.ts).
Otherwise `RErr.notAuthority` 1039 (no cfg, no LP portfolio, nothing written). The RC pins no Launcher id: the PDA binding to the
market's frozen recipient is the pin. A forged record needs a preimage of that PDA, so a program P' that mimics the record only
gets authority over markets whose recipient is P''s own PDA, i.e. markets P' created. The record's creator is immutable in the
Launcher (written once at LaunchMarket, never rewritten).

**What a stranger can still do.** Create their own market and their own cfg (via the Launcher or Core directly); run InitRx
(op 12, permissionless, once per side) on a cfg that exists (the receiver is a fresh Core portfolio owned by rcPda: no trust
effect); call a RETIRED RC program id that predates v8c (those ids accept strangers, hence the client rule below). They cannot create
or replace a cfg for a market whose recipient they do not control.

**Not enforced on chain.** One cfg per market: the creator can InitRisk the same market again (cfg is a fresh keypair account, rcPda is
seeded by the cfg key). Only the creator can, so the client rule is `pickCanonicalCfg` (client/risk.ts): the cfg must be owned by the
PINNED v8c RC program id and bound to the pinned Core / dex / market, and more than one such cfg for a market means "ambiguous: do not
trade". A creator who loses the key can never enable the RC; a market with a zero recipient, or a program-PDA recipient with no record,
gets no RC (1039). On-chain uniqueness (a Launcher-recorded cfg key, or a per-market cfg address) is deferred to the next Launcher
re-certification and is NOT claimed here.

**Deployment.** v8c ships as a NEW RC program id; the old devnet id is abandoned (an in-place upgrade would leave old cfgs alive, and a
cfg-version bump would strand honest LP funds because `checkCfg` requires version equality). No cfg layout change: parseRiskCfg and
the LongTailVault (reads the cfg header only) are unchanged; LTV pins `rcProg` in its root, so a vault for a v8c market needs a root
that pins the new id.

**Evidence and tests.** e2e/v8/risk-init-auth-e2e.ts (rows W*, M*, Z*, CL*: wallet markets, record-vouched markets with a record owned by a
stand-in program, forged / broken records), e2e/launcher-rc-init-e2e.ts (T1, T2, T4, T5, T7 with the genuine Launcher),
e2e/risk-initauth-client-unit.ts (client), ci/check-rc-initauth-native.lean (the handler executed natively, forged record cases) and its
mutants (RcAuthNoAuth, RcAuthNoMarketBind, RcAuthNoCreator, RcAuthNoPdaBind, RcAuthModeBSwapped, RcAuthNoPayerSigner). The payer must also SIGN
(`require isSigner payer`, handleInit): the e2e rows W7 and M14 name the right key in the payer slot without its signature, and the native cases S1 / S2 do the
same; RcAuthNoPayerSigner (that check dropped) fails all four and is the mutant that pins it. Not claimed: the Launcher's correctness
(its own certification), creator honesty, one cfg per market.

**Devnet (18 Dec 2026).** RC v8c, ELF 54f02ed6 (97,816 B), runs at program id `46pAXGyo8y5YwvREtgrdoE4bMBNfXxgu8t7cRUH8DFWn` (ProgramData
sha256 == the ELF; upgrade authority = the devnet funder). The retired v8 id `9KMkLuwtreTzCWC7ZDD4VE6Xnwop1f9TcYou66nb1kWZ` (ELF dddc00ba) still
accepts a stranger's InitRisk: clients must pin the new id and never read cfgs of the old one as canonical. The devnet LongTailVault root still pins
the OLD RC id, so an LTV vault for a v8c market needs a new LTV root.
