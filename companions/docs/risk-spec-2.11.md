### 2.10 RiskController v9: the rewritten Core (read this first)

Sections 2.11 and 2.12 below describe v8 on Core a653dcf. They stay for the reasons behind the rules. Where they speak of receivers, `Split`,
`Drain`, exit cases, the sides `rxLong` / `rxShort` or old Core line numbers, this section replaces them. Account lists and bytes: the header of
`Companions/RiskController.lean` and `client/risk.ts`.

**One order closes everything.** A Core fill (`TradeFill.fill`) closes, hands over and opens in one step, and a rest that is worth no contract
goes with the last contract. So the two receivers and everything built on them are gone: ops 9 to 14, errors 1033, 1034, 1037, 1038 (op 9 and errors 1033 and 1034 have a new meaning now, see "The open gate"). They could
not stay as they were: `Drain` traded between two portfolios of one owner, which Core now refuses.

| v8 | v9 |
|---|---|
| exit cases, Split, Drain, receivers | one Core trade; reduce-only is cut to what the position is worth |
| exit from the book at the mark | same: a covered reduction trades at exactly the mark and no rule here refuses it |
| record per portfolio, raw units, sums in the cfg | same (`TakerRec` v2, 80 bytes) |
| leverage tiers, ratchet, reports, age gate, size limit N, crowd fee | same formulas |
| spread and crowd fee on the price | same, cut to Core's own price band around the mark |
| LP lock `lpCovers` (stress band) | same kernel; its loss leg has no receiver part: L* = max(wL + rcL, wS + rcS) |
| LP withdrawal locked while records are open (1036) | same |
| bad debt seen through a Core counter | seen as a fall of the market's `buffer` between two calls |
| settled equity from old leg fields | `freshEquity`: the money after what Core's own settlement would book now; an unpaid gain counts 0 |
| cfg at a keypair | cfg = `PDA["plrk", market, creator]`: one controller per market and creator |

**InitRisk only once.** Op 8 makes the account in steps that anybody may send and nobody can spoil: lamports first (a transfer), Allocate, Assign.
The pool of a user's market is born locked ([creator-lock.md](creator-lock.md)). InitRisk then needs the creator's signature, his right to the market's reward (1039, section 2.12) and an empty cfg. A second one fails.

**What can still refuse a close.** Only Core: the holder's or the LP's loss is larger than their money, or the LP must take contracts over and
lacks the initial margin or a young price for them. The lock is sized so that the second does not happen while the mark stays inside the band.
That sentence is TESTED for v9 (`e2e/rw/risk-exits.ts`, `risk-fuzz.ts`), not proved: `CapitalV8.window_path` was proved about hand-offs in the old
Core, and there is no theorem about `TradeFill.fill` here. In a market that winds down Core ClearPosition closes any settled position without a
counterparty.

**The open gate: a check of the source before every order that gives the pool new contracts.** The mark follows its public source by limited steps.
Whoever opens at a mark that is behind takes the difference from the LP. So:
- Op 9 `FeedCheck` `[cfg(W), market, relay cfg, price account]`, sent by anybody. The market names the relay's address (`oracleAuth`), which is made from
  the relay cfg's key and its owner program; the cfg names the price account. So nobody can bring another source (else 1033). A market with Core's
  `maxMoveBps` 90 is a market of a user and must have a PushFeed source, any other a Pyth source. A PushFeed
  feed must still belong to the set of pushers that the relay was set up with (1033).
- It refuses (1034) if the relay is halted; if there is no price; if a Pyth price is more than 40 s old or less sure than the relay's `maxConfBps`, or
  a pushers' price more than 100 slots old; and if the mark is further from the price than the **band**: the pool's `spreadBps`, at most 30 bps, of the
  mark, in both directions. An account that is not a fully verified price of the right feed is refused with the reader's own code.
- Then it leaves a ticket in the cfg: this slot, whether the mark had its price of this slot already, and for a user market the feed's `capUsd`.
- `Trade` needs that ticket (else 1034). One ticket is good for one Trade; a Trade or a `Crank` uses it up. Core takes one price a slot, so a
  price between the check and the order changes the second item, and the ticket is void. In a user market the open interest of each side at
  the mark must afterwards be inside the cap.
- **A close that the holder's record covers needs no ticket and no account more**, in every state of the source. A close of contracts that were opened
  outside the pool is an opening for the pool and needs one: two own accounts could otherwise trade in Core at the late mark, and one of them close into the
  pool (measured before the gate: +432.98 at a move of 5 %).

**Why the spread.** An opening order pays at least the spread, so with a mark within the spread of the source the pool never sells below the public price
and never buys above it (`never_behind_the_source`). A fixed band of 40 bps would not do: a small order pays 30 bps to open (spread 20, Core's fee 10) and no
crowd fee, so between 30 and 40 bps he wins (rows `SMALL`). The largest band is 30 bps because a wider spread is there against people who know the
price early, and the lag must not use it up. Both directions are refused: an order the wrong way has a loss coming for certain, and what it cannot pay the
market's buffer pays.

For user markets the distance is against the pushers' price before the limit, not after it: in a crash the limited price and the mark go down together for
minutes, and an order that is let in on that would be a free bet against the pool.

**The spread dial** is at most 10,000 (1023). Before, `spread + util` could wrap, and a creator could make a pool with a spread of -1 % (row `NEG`).
In a market of a user (`maxMoveBps` 90) it is at least 100 (`userSpread`, 1023; InitRisk and SetDials; rows `SP1`, `SP2` of `usermarket.ts`): the price of such a token
comes later and jumps more. What that leaves: docs/risk-known-limits.md, 2.

**Upgrade.** No account changes. A new program refuses every opening without the check, so clients go first: they take `feedProof` = `NO_GATE` while the
old program runs and the two accounts afterwards. The old program refuses the check on a Pyth market.

**Tests.** `e2e/rw/opengate.ts` and `opengate-fuzz.ts` (the open gate; mutants `og_*`), `e2e/rw/usermarket.ts` (user markets, on the real programs of the whole stack; mutants `um_*` in `e2e/rw/mutants.py`), and `e2e/rw/` in LiteSVM on the real Core ELF: `risk-main`, `risk-exits`, `risk-attacks`, `risk-init-auth`, `risk-limits`, `risk-fuzz`.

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
- LpWithdraw: 1029;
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
| σ (parameter) | the cfg's `padBps` now, and `hlock` holds at it | the runtime (v8f): InitRisk / SetDials admit only 2000..5000 (1023); a SetDials RAISE runs `lpCovers` at the new σ (1035) and is an anchor; the same σ runs no check and moves no anchor; a lowering is refused 1036 while a record is open (v8h) and otherwise runs no check, and the lock at the old σ implies it at the new one (`CapitalV8.lock_lowered`, kernel-checked). Rows SD / SDC (RED on 9caf1d01, where a raise landed unchecked: council r13 #1) |
| `hlock` | at the lock, the LP's settled equity E0 ≥ `stressReqN` on W = w and L* = l at mark p0 and σ | the runtime (`lpCovers`, 1035 / 1029); kernel ≥ model by `Refine.stressImFee_sound`; the wrapper (getters, `up`, loss term, L*) TESTED, not proved: on v8c by R9*.3 / OSC*.3 (the chain's bisected withdrawal against the client model); on v8h those rows burn LP capital to the client model's lock instead, because the real withdrawal is refused 1036, so the chain edge is TESTED by OBW3 (the bisected WINDDOWN withdrawal edge) and LOCK1 / LOCK2c (opens past the lock) |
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

**The anchor (self-attack r5 A3-RANCH; v8f SetDials).** "The lock" is the LP's state at the last LANDED `lpCovers` check: an open or
uncovered fill (1035), LpWithdraw src 0 (1029; v8h: only while no record is open or the market is not ACTIVE, see "The LP lock while records are open"), a Drain of case 0 / 4 (1035), or (v8f) a SetDials that RAISES σ (1035; rows
SD.5 / SDC.7). A SetDials that keeps σ (row SD.4) checks nothing and does not move the anchor. A lowering is refused 1036 while a record is open (v8h; rows OBD1, SDC.8); with no record open it checks nothing, moves no anchor, and the lock at
the anchor still holds at the new σ (`CapitalV8.lock_lowered`, row OBD3). A case-3 Drain, a qty-0 Drain (both
permissionless) and a receiver LpWithdraw (src 1/2, `rxWdOk` only) do not check the lock and do not restart the window
(r5 rows RANCH.5-9: after a no-op Drain at K +18.8%, a hand-off at K +2.8% past that Drain, +21.9% past the real lock, is refused
107, as `window_path` says). The anchor is not stored on chain; emitting the lock mark, K and slot at each passing `lpCovers` is
queued for the next ELF change.

**The LP lock while records are open (v8h, option B, PROD-044; replaces "An LP can walk the anchor down").** Council lean-ltv-r6 (A2)
measured the walk on RC 54f02ed6: every LpWithdraw src 0 that lands is an anchor, and nothing stopped an LP from withdrawing while
holder records were open. Withdrawals at marks 100, 84, 70.56, 59.27, 49.79 and 41.82 took 1,369.33 of 2,006 out of the LP, and a holder
close at mark 119 was then refused 107. Four designs that kept a mark or a range of marks in the cfg (v8d budget, v8e p0, v8f range,
option A cohorts) each failed on one side: they either let a holder be stranded (A2) or locked far more than the book needs (A6).
v8h takes the simplest rule that keeps an LP withdrawal from stranding a holder: **no LP principal leaves by withdrawal while a holder record is open and the market is ACTIVE.** What this protects is stated with its premises under "What this gives" below: an anchor with no later open, uncovered fill or Drain hand-off, and a mark inside the risk window; outside the window a close can still be refused 107. The other outflows are
market losses (the lock covers them) and the Core trade fee, which the dials rule below bounds.
- Rule (`lpWdUnlocked`, a pure `Bool` of `(rcLong, rcShort, status)`): LpWithdraw src 0 and a SetDials σ lowering are refused with
  `RErr.recordsOpen` = 1036 while `rcLong ≠ 0 ∨ rcShort ≠ 0` and the market status byte is ACTIVE. It runs before Core Op 7, so a refusal
  moves nothing.
- Escapes (exactly these): (1) every record closes (a holder close, or SyncRec of a record whose position was moved away or
  liquidated; both are permissionless for the stale case); (2) the market is WINDDOWN, RESOLVED or TOMBSTONED (`status ≠ ACTIVE`). The
  old checks (`W ≤ N`, `lpCovers`, Core's own margin) still apply there, so the LP takes only what its own stress lock leaves (OBW3: chain 483.59, within 1 USDC of the model). In the council seat runs RKW1 / RKW2 (lean-rcB-r1; not a row in this repository) no holder was stranded after the edge withdrawal. The reasons visible in Core are that Core freezes the mark outside ACTIVE (UpdateOracle is ACTIVE-only, so the walk-down has no step to take) and a holder's exit does not need the LP: Core ClearDeadLeg closes a leg in WINDDOWN without the holder's signature (if the settle leaves a shortfall, the holder's other-market legs must be passed fresh) and SyncRec then clears the record. A holder's gain is not paid at that exit but at ClaimResolved (Core `realizeWinnerPnl` defers while status ≠ ACTIVE). Core enters WINDDOWN in more than one way, including StartWindDown (a653dcf SimpleOps.lean:284), a settle that leaves a shortfall with an empty buffer (Kernels.lean:812-814) and a liquidation that leaves the remaining OI below the ADL floor (TradeAndLiqOps.lean:350-366). The RC guard releases for any status other than ACTIVE (`lpWdUnlocked_iff`). The OB rows show the edge withdrawal landing (OBW3; OBW1 lands 1 atom) but do not close a holder after it; the sequence edge withdrawal, then both holders exit, exists only in those seat runs. On v8c an ACTIVE market let the walk out; B changes that, and in WINDDOWN the LP is no worse off than before. (3) the bound
  market is CLOSED (`boundMktClosed`, the v8d flat-portfolio branch, which never reaches the guard). LongTailVault v7 keeps its own
  1128 in WINDDOWN (`rcLockOk`: WINDDOWN is not final for it), so an LTV-bound LP is not released by B's WINDDOWN escape.
- Not covered by the rule, on purpose: receiver withdrawals (src 1 / 2). They are not LP principal: `lpCovers` counts only the LP's own
  equity, and a receiver withdrawal keeps its holder top-ups (`rxHeld`) and the receiver gate (`rxWdOk`, 1037) as before; they never
  moved the anchor (rows RANCH.5-9, OBS1).
- σ lowering (v8e pre-review HIGH-2): a lowering narrows the band the open holders were given (the band is σ-wide, `hb`), so it waits for
  the records to close. A raise needs no guard (it is itself a lock check at the new σ, 1035). The same σ is unchanged. Row OBD.
- Exit fee (v8f MED-1): not relevant to B. The stress requirement already carries the buyer fee on W at the stressed mark
  (`stressReq`: IM + fee + loss); B has no per-range charge to add it to. The `hfees` binder gap of `window_path` is unchanged and stays
  disclosed above.
- Trade fees (pre-review F1, row OBF; a v8c issue too, found while reviewing B): Core charges the LP the buyer fee `tradeFeeBps` on every open (mode 0 charges both
  sides) and on every hand-off into it, and 100% of it goes to the market's `rewardRecipient`, which for a self-created or launcher market is the creator. The
  exec spread is what the LP earns back. With spread < fee a creator could run open/close loops through sybil takers and move LP principal to itself, each
  open re-anchoring the lock at the new mark, with no withdrawal. `dialsOk` therefore also requires `2 * tradeFeeBps <= spread` (InitRisk and SetDials,
  RErr.badParams 1023; theorem `dialsOk_spread_fee`; `tradeFeeBps` is written only by Core CreateMarket, so the check holds for the life of the
  market). Cases (a reducing order of a covered leg trades at exactly mark, no spread): an open costs the LP `fee` and earns `spread`; a close
  into the LP's own opposite leg (Core mode 1) costs nothing and earns nothing; a close or a Drain (case 0 / 4, permissionless) that hands the leg to the LP
  (Core mode 2 / 3, the LP is the buyer) costs one more `fee` at mark. The worst cycle is an open plus one hand-off: `spread - 2 fee >= 0` at `2 fee <= spread`
  (a hedged pair of opens and one hand-off nets `2 spread - 3 fee`, also >= 0). These are exact-arithmetic bounds: per-fill rounding is not part of the claim. Shipped config (fee 10, spread 20 bps) satisfies it with equality.
  The largest fee a market can now have is `floor((im - mm - util - 1) / 2)` bps, from `spread + util < im - mm`. Spread is stored at InitRisk and never changes,
  so a cfg with spread < 2 fee cannot be SetDials-ed any more (it refuses 1023, so riskAuth also loses the σ raise there) and keeps its old behaviour otherwise, including the fee pump above. A cfg with spread < 2 fee cannot be created by v8h (InitRisk refuses it, 1023); any such cfg comes from an earlier program. Which program id v8h runs under is a deployment fact and is not stated here. Premise of the bound: it is argued in bps of the mark. `quotePx` clamps the exec offset to `floor(mark * (im - mm) / 1e4)` (RiskController.lean:2212-2219), which is 0 while `mark * (im - mm) < 1e4`: at im - mm = 250 bps that is every raw mark from 1 to 39 (price atoms, 1e-6 USD). At such a mark the clamped exec offset is 0, so `2 * fee <= spread` does not bound what the fees take from it. Core requires `0 < price <= MAX_PRICE` for UpdateOracle (a653dcf SimpleOps.lean:197), so no mark floor rules those marks out; this case is not tested. Row OBF1 (fee 50 / spread 0 refused at InitRisk), OBF2 (spread 2x fee: loops take nothing), OBF3 (info: what the refused config pumps).
- What this gives (PROVEN, `CapitalV8.window_path_B`, with `LpLock.run_ge`): the guard discharges the "the LP withdrew nothing" part of
  `hbook`. For the lock of an anchor A1 with no later open, uncovered fill or Drain hand-off (a σ raise is fine) the risk window theorem applies
  with that anchor's (p0, E0, s0), because nothing left the LP by withdrawal in between: the walk-down has no step to take. A later open or hand-off is itself a new lock
  (the latest-anchor definition above): it can leave a holder who is still inside A1's band outside the latest band, and that is not claimed (pre-review F2). What is not proved: that the
  handler calls the guard at the src 0 withdrawal site and the σ-lowering site (TESTED: rows OB*; mutants Rc8hNoLock, Rc8hNoSigma and Rc8hRxLocked, killed by OBA1 / OBD1 / OBS1, and the guard-definition mutants Rc8hAnyStatus / Rc8hLongOnly / Rc8hShortOnly / Rc8hAnd, killed in the kernel), that `rcLong` / `rcShort` equal the sum of the open records (an RC
  invariant from v3; stale records wait for SyncRec), and the ledger-to-chain step (the rounding atoms of `hbook`). Inside the risk window only:
  outside it (K left the band) a close can still be refused 107, as before; that is not claimed. Row OBHC1 runs the r9 HTD4C shape without a withdrawal (info row): the closes landed there.
- THE COST (A6, measured; rows OBA2, OBE): while ANY record is open, 100% of the LP's principal is locked, with no time limit, whatever the
  size of the record. One atom is enough (OBE1: LP 2,000 USDC, eve holds 1 atom long; the v8c lock would admit 1,998.99 = 99.94% by the client model, B admits 0). On the
  standard hedged book (alice long / bob short 20 u, LP 20,006 USDC) the v8c live lock held 1,522.40 (7.6%) and, by the client model (`stOf` equity minus the stress lock), would let 18,483.59 (92.39%) out; B
  holds all 20,006 until the pair closes (OBA2: extra locked by B 18,483.59). One landed confirmation on the v8c ELF: row OBMT1 on 02e3b533 withdrew 15,438.79 of the same book at mark 300. What a lock costs the attacker (row OBE2, mark 100000000): opening and closing 1 atom cost 2 USDC atoms, and her SOL balance went 20,000,000 -> 18,552,320 lamports; the 80 B record account holds 1,447,680 lamports. The RC has no instruction that closes a record account (the op table, RiskController.lean:2855-2865). The record is a canonical PDA per (cfg, portfolio) (RiskController.lean:1505) and InitRec leaves an existing record as it is (:2597-2603), so that rent is paid once per holder portfolio, not once per lock. The lock lasts as long as she keeps the atom open and ends when she closes it (if no other record is open). A plain RC LP's own escapes are: close
  or wait for the holders, SyncRec a stale record (anyone), or wind the whole market down (stale oracle, StartWindDown). Liveness the earlier
  designs tried to give (peak OI, realized gains, drift, a free 1-atom open and close) is given up by design (the PRG / PKO / XGR rows of v8d are
  not claimed). Every RC LP is affected, not only the LTV creator.
- Trade-off recorded: this is the A2-first choice. It moves the risk from holders (A2) to LPs (A6) and states the price plainly. A holder's
  1-atom record in a live market is an LP lock; LP depositors (LTV seniors) are not locked by B itself (their redemption is the LTV's: it
  already refuses 1128 while records are open).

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
    records open is refused 1036 on v8h (SDC.8 / SDC.8b; on v8c it landed and the lock held, an instance of `lock_lowered`, now exercised only after the records close, OBD3).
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
- wait for a lock check that passes (an open or uncovered fill, an LpWithdraw src 0, a Drain of case 0 / 4, a SetDials σ raise), which re-arms the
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
go to the signer, and the account is deleted at the end of the transaction. On v8c (54f02ed6) LpWithdraw then failed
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
  or after a close (pre-existing). Holder top-ups (`rxHeld`) stay in the receiver as before ("Receiver top-up", Residual; row RC3).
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
  R9S*.3 / R9L*.3 / OSC*.3 bound the chain's binary-searched withdrawal to within 1 USDC above the client model's lock on v8c (on v8h they burn to the model's lock and OBW3 does the chain bisection in WINDDOWN), and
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
  pinned in ci/risk-elf-hashes.txt and e2e/risk-elf.sha256; RED 54f02ed6 (v8c, section 2.12). Runs: ci/ltv-evidence.txt (v8d block).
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
