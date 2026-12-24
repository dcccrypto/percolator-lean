# EarnDirect: Earn without the vault's withdraw queue

Program `Companions/EarnDirect.lean`, whole-number model `Companions/EarnDirectModel.lean`, link between the two `Companions/EarnDirectVerify.lean`,
client `client/earn-direct.ts`, tests `tools/scenario-harness/tests/earn_direct_{attacks,core}.rs`. A new program with its own id: tranches made by
EarnTranche stay with that program.

## Why a new design

EarnTranche v6 to v11 sent all leavers through one shared request in the vault's withdraw queue. Anybody can end a matured request (`PercolatorVault`
Op 9, upstream #388 is the planned change), so every version needed rules for a request that somebody else had ended: batches, claims, sweeps, waits. Council
rounds r5, r6 and r7 each found a way to freeze or lower an exit in those rules. In every one of these attacks a direct holder of the same vault was paid by
`WithdrawVault` (Op 3) at once and in full.

So EarnDirect only uses Op 3. The other candidates:

| candidate | why not |
|---|---|
| own Core portfolio as LP | the same margin lock as the vault, and it needs its own matcher, quoting and liquidation care |
| LongTailVault | creator-only by decision (PROD-017), with record gates that can hold an exit |
| one vault receipt per ticket | the vault cannot move shares between receipts |
| wait for the upstream vault port (#388) | not in our hands |

## How it works

- A tranche is one receipt at one vault. The vault must have **no withdraw delay** (1116) and **at most 2 markets** (1118); neither can change later.
- `value = receipt shares * paid capital / all vault shares`. Seniors own up to their claim, juniors the rest. A gain above the high-water mark raises the
  claim by `seniorTargetBps` of the seniors' pro-rata part of it. Profit the vault has not been paid is counted for nobody and blocks nothing.
- `RequestExit` hands shares in for a ticket. The shares stay in the class with its gains and losses. After `withdrawDelay` slots the **owner** sends `Exit`: the
  value now, the vault shares worth that much, `WithdrawVault` straight into the owner's account, in one transaction, with the owner's minimum.
  A ticket can be used in parts, and `CancelExit` gives the shares back at any time.
- A junior exit must leave the seniors their cover (`juniorMinBps` of the claim) until `juniorNotice` slots after the request. After that it needs no cover.
- Deposits only in the first `depositWindow` slots of every `depositEvery`, because a deposit restarts the vault's lockup for the whole receipt. A senior
  deposit needs cover from juniors who have **not** asked to leave.
- Limits checked when a tranche is made: `lockup < withdrawDelay <= 7 days`, `2 * (depositWindow + lockup) <= depositEvery <= 7 days`,
  `2 * (withdrawDelay + depositEvery) <= juniorNotice <= 30 days`. Nothing can be changed afterwards and there is no admin.

## How long an exit can take

| | longest wait in the tranche | then |
|---|---|---|
| senior | `withdrawDelay`, then at most `depositWindow + lockup` slots if the ticket ripens in a deposit window | the vault's rules, as for a direct holder |
| junior, cover left | the same | the same |
| junior, cover short | `juniorNotice`, then at most `depositWindow + lockup` slots | the same |

**The vault's own rules** bind a ticket exactly as they bind a direct holder who takes out as much in the same slot (`direct_same`): initial margin at most 20% of
the equity left (510), Core's margin (107), fresh prices. The vault's AMM opens positions only up to 10% of its equity, so right after an opening and at the same
price half of the capital can leave (`half_can_leave`). Whoever leaves first uses that room, tranche or not. **So a stranger can hold exits back here**: with
as much money as the vault they deposit, open a position up to the limit, and withdraw again; then 510 refuses everybody until positions are closed, for as long as
they pay for that position. Nobody loses money by it and no bound can be given for it. This is the vault's rule, it hits every holder of the vault, and EarnDirect
neither removes it nor adds to it (accepted for devnet, decision of 23 Dec; before mainnet it needs a change in the vault or an answer from upstream).

## Every attack of r5 to r7

Each row is one story in `earn_direct_attacks.rs`, run on the refused build (the named checks fail there) and on EarnDirect (all hold).

| attack | fails on | why it cannot happen here |
|---|---|---|
| r5-1 unpaid profit (bad debt) stops every launch, 1114; the junior cannot cancel, 1108 | v9 | no launch and no check of unpaid profit; cancel has no condition |
| r5-2 dust tickets paid twice when a group is split | v9 | no groups; a ticket is priced by itself, once |
| r5-3 a stranger ends the request, donates half, closes the ticket for half | v9 | no request at the vault, no cash account, only the owner signs |
| r6-1 leaver discounted twice while a solvent trader has not paid | v10 | price and burn use the same paid capital (`exit_paid`) |
| r6-2 the same with bad debt made on purpose, for profit | v10 | the same |
| r6-3 a stale mark lets a leaver keep vault shares priced too low | v10 | no vault shares are set aside; the price is made at the payment |
| r7-1a r6-2 on a tranche with a queue; a stranger finishes the ticket | v11 | no such tranches (1116); the owner signs |
| r7-1b the junior makes the unpaid profit with two one-slot pulses | v11 | no timer on unpaid profit |
| r7-2 three open markets need 18 accounts, all exits 1018 | v11 | at most 2 markets, 16 accounts (1118) |
| r7-3 a waiting junior is blocked by later senior money, 1007 | v11 | `juniorNotice` ends the wait (`notice_over`) |
| lows: abandoned ticket, zero-value ticket, no minimum, mark not lowered, shares burned outside | | `lows_tickets_do_not_touch_each_other` |

**r6-4 is kept, on purpose** (v10: the only junior asks to leave, stays, and new senior deposits stop with 1007). A junior may leave after the notice, so
their cover is not offered to new senior money from the moment they ask: asking has the effect of leaving, and no more. No exit is touched, a stranger's
parked shares take away no cover (`stranger_keeps_firm`), and any junior deposit opens it again. v11 counted such juniors, and that became r7-3.

## Found by the builder, before any deployment

Two more ways in, both through accounts whose key the tranche's maker holds. Both landed on the first certified build of this program (`dfe1cf48`).

| attack | loss on `dfe1cf48` | closed by |
|---|---|---|
| s1 a config without lamports (upstream #392): in one transaction a tranche over a vault of a worthless token, a deposit of it and a ticket. The runtime drops the config, the ticket stays. The same config address then makes a tranche of real money, and the old ticket is good for it | 899.999999 of a senior's 1,000 USDC to somebody who paid nothing | `requireFunded`: config, receipt and ticket hold lamports when they are written. The dex, the vault and its portfolio are refused by Core and the vault program |
| s2 a deposit of the maker's own with the receipt's key before anybody is in, `Sync`, out again: the high-water mark stays | the seniors' whole part of every gain until the tranche is worth more than that deposit (30 of 30 USDC) | `Sync` only takes a receipt whose owner is the tranche's PDA (1003); a deposit and an exit are refused by the vault in that case |

## Evidence

**PROVEN** (Lean, standard axioms only)
- `run_mono`: over any sequence of deposits, requests, cancels, exits, syncs and vault actions by anybody, no senior and no junior share's value falls.
  Only the vault's trading result can lower it. `ticket_keeps_value`: so a ticket's value does not fall while its owner waits.
- `juniors_first`, `split_conserves`: who bears a loss. `exit_paid`: a payment is the value, less at most the price of one vault share and one atom.
- `senior_exit_checks`, `junior_exit_checks` with `reach_inv`: in every state that can be reached, losses included, none of the program's subtractions or NAV checks
  stops an exit. `senior_exitPlan`, `junior_exitPlan`: the program's `UInt64` arithmetic returns exactly those numbers and does not fail.
- `direct_same`, `half_can_leave`, `lock_over`, `open_soon`, `notice_over`, `seniors_first`, `firm_stays`, `init_bounds`: the waits.
- The ELF is certified by lean-svm against the Lean source.

**TESTED** (certified ELFs of the devnet track, LiteSVM)
- `earn_direct_attacks.rs` (26): the tables above. On v9, v10 and v11 the named checks and no others fail; on EarnDirect all hold.
- `earn_direct_guards.rs` (5): one account, flag or number wrong at a time, the right error each time. `ci/earndirect-mutants.py` deletes every guard and changes
  nine rules: 212 of 245 mutants are noticed by a named test; the other 33 cannot show, each with its reason (`ci/earndirect-mutants.tsv`).
- `earn_direct_core.rs` (11): the limits; the split of gains and losses by hand; the same amounts asked by a ticket and by a direct holder, with
  positions up to the vault's limit and prices moved; a vault with a lockup and a stranger who deposits in the last slot of every window; the
  stranger who fills the market maker.
- 1,100 random runs of 300 steps by everybody (100 of them with trades and price moves), with a second tranche on the same vault, direct holders,
  and in a third of the runs a vault with a lockup. About 134,000 actions landed; after each step the books equal the model to the atom, a refused exit is refused
  for a direct holder too (or is held by the lockup), and at the end everybody is out. CI runs 132 of them.
- The largest exit (2 markets open, 20 accounts) takes 13,400 compute units.
- Not covered: a live cluster.

**ASSUMED**
- The certificate says the ELF does what the Lean source says. lean-svm's separate read-bounds check finds no certificate for it (nor for BetaGate); account
  lengths are checked in the handlers, or follow from the program that made the account (the vault's portfolio, the quote mint).
- Loads, stores, account checks and CPIs in the handlers are linked to the model by reading and by the tests, not by a theorem.
- The vault and Core do what their own certified code says; the vault's formulas in the model were read from its source.
- Whoever offers tranches picks the vault. Making vaults and tranches is open to anybody, and a vault with a bad matcher loses money for all its holders.

**Known limits**
- A leaver gives up their part of profit the vault has not been paid yet; it stays with those who stay. A direct holder does the same.
- Shares of a ticket still earn and lose. An owner may keep a ripe ticket and use it later. So a junior who keeps a ticket older than `juniorNotice` can take their
  cover out in any later slot; `pendJ` shows on chain how much cover that is, and no new senior deposit counts on it. A ticket that expires would not help (a
  junior can hold staggered tickets) and would give the program a way to end an exit.
- When the juniors' value is 0 no junior can deposit and the seniors carry further losses until a gain; a new tranche is the way on.
- A tranche with more than half of its vault's capital can meet 510 by itself; the app should show how much can leave now (`edExitQuote` and a simulation).
