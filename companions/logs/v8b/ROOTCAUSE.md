# ROOTCAUSE: the exit window is path-dependent (self-attack r3 OSC; same class as r8#3 / r9#3 / r9 veto)

**Stop rule (5a item 15).** This is the third finding in the "exit window" class:
- r8#3 / r9#3: the window is not the worst case;
- the r9 veto: record shaping;
- now r3 OSC: an oscillating path.

I stopped patching rows and did root-cause work. The fix below comes from a general bound with a kernel proof. It is not a tuned
constant. It goes in only because it closes the class by proof, and the kernel, not a row, is the judge. If another self-attack
BROKE lands in this class, the lane stops and goes to Khubair.

## What broke (row OSC, ELF 3674f773; seat file e2e/v8/sa3-attack-e2e.ts, self-attack r3)
1. The outsider leaves the LP long 105 with short records of 205 (alice 5, mallory 200). W = max(wL 105, wS 100) = 105.
2. The LP withdraws to the stress lock on W: $2,742.60.
3. The mark falls 8%; the LP loses $840. Mallory's covered short exit, which is ungated, flips the LP to short 95.
4. The mark rises to +8% of the lock mark; the LP loses 95 × 16 = $1,520.
5. Alice's hand-off needs $540.54, but the LP has $373.87. Core refuses 107.

The total MTM loss is $2,360, while the lock's loss term σ·W·p0 was $2,100. The mark never left ±8%.

## Root cause
v8 / v8b bounded the LP's drain between gated actions by `move × W`. That assumes the LP's leg is fixed while the price moves.
It is not: covered exits are never gated (by design), and they move the LP leg s inside [s0 − aS, s0 + aL], where
aL = rcL + rxL and aS = rcS + rxS. The MTM loss of a moving leg is −∫ s dδ, with δ = mark − p0. Integration by parts gives

  loss_t = −s_t·δ_t + ∫ δ ds,  so  |loss_t| ≤ max|δ| · (|s_t| + TV(s)[0,t]).

With U ≤ aL (up-moves) and D ≤ aS (down-moves) of s:

  |s_t| + U + D ≤ max(s0 + 2aL, −s0 + 2aS) ≤ max(wL + aL, wS + aS) =: L*.

So the drain is bounded by `max|δ| × L*`, not `move × W`. W is right for the IM part (post leg ≤ W); L* is right for the loss part.
For the common book (all holders on one side, LP the mirror), aS = 0 and s0 = −aL, so L* = aL = W and the fix costs nothing. L*
exceeds W only when records on the side opposite to the LP's net leg can flip it, which is exactly the outsider's shaping.

## Fix
- Runtime: `lpCovers` passes L* = max(wL + aL, wS + aS) as the loss leg: `stressReq mData W L* σ`, loss term ⌈L*·up/1e6⌉.
- Lean:
  - `CapitalV8.path_drain`: a discrete path of price steps and leg steps, with |δ| ≤ up throughout. Invariant
    loss + s·δ = X with |X| ≤ up·T. Conclusion: 1e6·loss ≤ up·(|s| + T).
  - `CapitalV8.tv_le_lstar`: |s0 + U − D| + U + D ≤ L*.
  - `window_handoff` takes the loss leg l and its drain hypothesis is now discharged by these two for MTM.
  - Funding and the per-settle rounding atom stay a stated residual (A3, unchanged since r1).
- The window statement becomes exact: **while the mark stays within ±σ of the lock mark since the last gated action, on any path
  and in any exit order, every same-side exit lands with no deposit.** A one-way 20% adverse move is the special case the
  user story uses.
- Rows:
  - OSC: alice lands at +8% after the −8% / +8% path. It is RED on 3674f773 (107).
  - OSC20: the same book with the full ±20% band; alice lands.
  - The R9S / R9L edges move by the small record term L* − W = 4 (re-measured).

---

# A3-FUND (self-attack r4): second BROKE in the window class, so the lane STOPS here (stop rule, checklist item 15)

## What broke
- The window statement above, and the PAD_MIN / stressReq docstrings (RiskController.lean:136-141 and ~:1483), say the 20% band
  covers funding. It does not.
- Core UpdateOracle moves the K index by the price step **plus** fundE6 (SO:235-249). The LP pays both at its next settle.
- `stressReq` sizes only the price move: ⌈L*·up/1e6⌉ with up = ⌈mark·σ/1e4⌉.
- InitRisk accepts a market with fundingCfg ≠ 0 (row FUND.0, r4).

## Measured (r4, ELF 9caf1d01, ~/leanmig/selfattack-rcv8/r4)
- On the ELF: R9S shape, then 40 updates of +0.1% price with 0.1% funding to the longs. The LP's settled equity fell by 2,414.76,
  which is 296 × (4.079 price + 4.079 funding): twice the price-only loss. The Lean walk (SA4Fund.lean) matches to the atom.
- Continuing the walk on Core's integer rules:
  - With funding, alice's hand-off is refused 107 at a mark of +10.62%.
  - Without funding, the same path is first refused at +20.67%. That agrees with the R9S rows.
- With funding alone (no price move), the refusal comes once accrued funding reaches about 21.7% of the mark.

## Root cause (same as OSC)
In both OSC and FUND, the lock bounds one drain term while the LP is drained by a larger quantity that Core actually charges:
- OSC: total variation of the leg, not |W|;
- FUND: K variation, which is price plus funding, not price alone.

`window_path` is exact for its model (Path.Ev has price and leg events only). The model omitted a Core charge.

## Not fixed (stop rule)
Options for Khubair are in NEEDS-KHUBAIR.md §0:
- (a) InitRisk refuses fundingCfg ≠ 0;
- (b) state the window over K (price plus funding) and add a funding event to Path.Ev;
- (c) a funding-horizon term in the lock.

The only changes made after r4 are wording: the docs and docstrings now state that funding is **not** covered.

## Core-alone baseline (Toly a653dcf, no companion)
Same scenario, a holder whose only counterparty is a capital-limited LP: Core alone guarantees no window at all (0%), with or
without funding (lanes/lean-risk-v8/ROOTCAUSE.md). So the RC is a strict improvement on funding markets too. The improvement is
only smaller than stated: 20% of price plus adverse funding, not 20% of price.

## Can any design work?
- **Not for a pure price band on a funding market.** Funding accrues every update with no gated action, so over unbounded time
  it is unbounded. No finite lock can cover it, and the LP cannot be forced to add capital.
- So the options are:
  - (a) exclude funding;
  - (b) a band over K: price plus funding is the quantity Core actually drains. Funding shares the per-update maxMoveBps
    budget (SO:217-247), so K is the natural index, and path_drain carries over with δ = ΔK;
  - (c) a finite funding horizon H in the lock, which is a time-limited promise.
- (b) is exact and costs nothing; (c) can be added on top as a dial.
