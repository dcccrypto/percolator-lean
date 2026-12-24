# EarnDirect: Earn without the vault's withdraw queue

Program `Companions/EarnDirect.lean`, whole-number model `Companions/EarnDirectModel.lean`, link between the two `Companions/EarnDirectVerify.lean`,
client `client/earn-direct.ts`, tests `tools/scenario-harness/tests/earn_direct_{attacks,core,guards}.rs`. A new program with its own id: tranches made by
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

- A tranche is one receipt at one vault. The vault must have **no withdraw delay** (1116), **at most 2 markets** (1118) and a **bound matcher** (1120);
  none of these can change later.
- `value = receipt shares * paid capital / all vault shares`. Seniors own up to their claim, juniors the rest. A gain above the high-water mark raises the
  claim by `seniorTargetBps` of the seniors' pro-rata part of it, each time somebody acts (see "What the seniors earn"). Profit the vault has not been paid is counted for nobody and blocks nothing.
- **The mark is a price**: the vault's paid capital over its shares at the last high. No deposit and no exit moves it past a gain that was not shared out, so who came or left before a gain,
  and with what loss, makes no difference to it (`gain_by_price`, `mark_never_falls`). While the price is below the mark, a gain first restores the juniors
  (who bore the loss, or bought in after it) and the seniors earn nothing. The mark never falls, also when every senior leaves; it rises only while
  somebody is a senior. So a senior deposit names the largest gap it accepts (`maxBelowMark`, 1119; the client's default is 0.1%).
- **A deposit is two steps**: the vault mints whole shares and keeps the rest of the money, which can lift its price; the tranche shares that rise out like any other gain, and then
  the depositor gets what the new vault shares are worth at the new price (`mint_price`, `credit_le_paid`). With ordinary shares (about an atom each) the first step is nothing.
  On a vault with few, dear shares a depositor loses up to one of them to the others there; `edDepositQuote` shows it before.
- `RequestExit` hands shares in for a ticket. The shares stay in the class with its gains and losses. After `withdrawDelay` slots the **owner** sends `Exit`: the
  value now, the vault shares worth that much, `WithdrawVault` straight into the owner's account, in one transaction, with the owner's minimum.
  A ticket can be used in parts, and `CancelExit` gives the shares back at any time.
- A junior exit must leave the seniors their cover (`juniorMinBps` of the claim) until `juniorNotice` slots after the request. After that it needs no cover.
- Deposits only in the first `depositWindow` slots of every `depositEvery`, because a deposit restarts the vault's lockup for the whole receipt. A senior
  deposit needs cover from juniors who have **not** asked to leave.
- Limits checked when a tranche is made: `lockup < withdrawDelay <= 7 days`, `2 * (depositWindow + lockup) <= depositEvery <= 7 days`,
  `2 * (withdrawDelay + depositEvery) <= juniorNotice <= 30 days`. Nothing can be changed afterwards and there is no admin.

## What the seniors earn

**The rule: at least `(price / mark) ^ target` on their claim, whoever acts and however often; at most `target` of the rise.** With a target of 30% and a vault that rises 10%,
that is between 2.90% and 3.00%.

Every deposit, exit and `Sync` shares out the gain since the last one and lifts the mark, so the seniors' part compounds from there. The more often somebody acts during a rise, the
closer it comes to the floor, and the juniors get the difference. Anybody can send `Sync` for a transaction fee, so a senior should count on the floor (`gain_floor`; `split_le`: two
steps never give more than one). It is yield only: no principal, and nothing at a target of 0% or 100%.

| the vault rises (target 30%, 1,000 senior, 1,000 junior) | nobody acts | somebody acts at every step | floor |
|---|---|---|---|
| 10% in 10 steps | 30.00 | 29.10 | 29.01 |
| 30% in 30 steps | 90.00 | 82.15 | 81.89 |
| 100% in 100 steps | 300.00 | 231.79 | 231.14 |

Why this rule: terms that are the same for a senior who comes on day 1 and one who comes on day 100, and the same however a rise is cut into pieces, can only be that power. The program
gets there by plain compounding; to compute the power on chain would add code to the money path and take away only the little that seniors get on top when nobody acts.

- **Rounding**: each action can cost the seniors up to three atoms of that moment. An atom lost early would have earned like any other, so after a long rise it counts as more: a thousand
  `Sync`s three atoms apart cost 500 atoms, and 49,958 (0.05 USDC) after a hundredfold rise that followed. A `Sync` after every seven atoms of gain takes all of those atoms from them (209 of 209 in 200 transactions); after every
  1,000 atoms less than 1%.
- **A high counts when somebody acts during it**, and once. The juniors pay the seniors' part of it and bear the whole fall after it. The senior can be the one who trades and who sends the
  `Sync`: the vault's price up by a market move of 5% and back moved 24.80 of a junior's 200 USDC to a senior with 1,000; the same high again costs nothing. It needs the market to make the high.
- **The mark a newcomer finds** can come from a very small senior: 0.002 USDC held through a rise of 20% and back, and the next senior is told of a gap of 2,000 bps (1119) or earns nothing of the
  next 20%. In a small vault its maker can lift the mark by 1% with trades of their own for next to nothing. A gap costs a senior about `gap * target` of the deposit: 0.03% at the client's
  default; at a gap of 1%, 3,008 USDC on 1,000,000 once the vault had risen by 2%. The app shows the gap (`edBelowMarkBps`) and asks before it sends more than the default.

## How long an exit can take

| | longest wait in the tranche | then |
|---|---|---|
| senior | `withdrawDelay`, then at most `depositWindow + lockup` slots if the ticket ripens in a deposit window | the vault's rules, as for a direct holder |
| junior, cover left | the same | the same |
| junior, cover short | `juniorNotice`, then at most `depositWindow + lockup` slots | the same |

Whether the cover is left counts when the exit is sent, not when it is asked for: other juniors who leave first, a loss, or a high of the vault that somebody shares out with `Sync`
can use it up meanwhile. So a junior should count on the last row.

**The vault's own rules** bind a ticket exactly as they bind a direct holder who takes out as much in the same slot (`direct_same`): initial margin at most 20% of
the equity left (510), Core's margin (107), fresh prices. The vault's AMM opens positions only up to 10% of its equity, so right after an opening and at the same
price half of the capital can leave (`half_can_leave`). Whoever leaves first uses that room, tranche or not. **So a stranger can hold exits back here**: with
as much money as the vault they deposit, open a position up to the limit, and withdraw again; then 510 refuses everybody until positions are closed, for as long as
they pay for that position. Nobody loses money by it and no bound can be given for it. This is the vault's rule, it hits every holder of the vault, and EarnDirect
neither removes it nor adds to it (accepted for devnet, decision of 23 Dec; before mainnet it needs a change in the vault or an answer from upstream).

## Every attack of r5 to r7

Each row is one story in `earn_direct_attacks.rs`, run on the refused build (the named checks fail there) and on EarnDirect (all hold). r6-4 is kept on purpose and runs on
EarnDirect only. Of the lows, the abandoned ticket (r5) runs on v9 too; the others were found by reading, moved no money, and are about code EarnDirect does not have.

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
| low of r5: a ticket launched and never collected stops all later deposits, 1100 | v9 | no batch; a ticket holds nobody up (`lows_abandoned_ticket_new`) |
| other lows: zero-value ticket, no minimum, mark not lowered, shares burned outside | | `lows_tickets_do_not_touch_each_other` |

**r6-4 is kept, on purpose** (v10: the only junior asks to leave, stays, and new senior deposits stop with 1007). A junior may leave after the notice, so
their cover is not offered to new senior money from the moment they ask: asking has the effect of leaving, and no more. No exit is touched, a stranger's
parked shares take away no cover (`stranger_keeps_firm`), and any junior deposit opens it again. v11 counted such juniors, and that became r7-3.

## Found by the builder, before any deployment

Two more ways in, both through accounts whose key the tranche's maker holds. Both landed on the first certified build of this program (`dfe1cf48`,
kept as test data in `elfs/earn_direct_b1.so`).

| attack | loss on `dfe1cf48` | closed by |
|---|---|---|
| s1 a config without lamports (upstream #392): in one transaction a tranche over a vault of a worthless token, a deposit of it and a ticket. The runtime drops the config, the ticket stays. The same config address then makes a tranche of real money, and the old ticket is good for it | 899.999999 of a senior's 1,000 USDC to somebody who paid nothing | `requireFunded`: config, receipt and ticket hold lamports when they are written. The dex, the vault, its portfolio and the market maker's context are refused by Core, the vault program and the matcher |
| s2 a deposit of the maker's own with the receipt's key before anybody is in, `Sync`, out again: the high-water mark stays | the seniors' whole part of every gain until the tranche is worth more than that deposit (30 of 30 USDC) | `Sync` only takes a receipt whose owner is the tranche's PDA (1003); a deposit and an exit are refused by the vault in that case |

## Found by the council (earn-direct-1224-r1), before any deployment

The build before this one (`50ac20d7`, kept as test data in `elfs/earn_direct_b2.so`) stored the mark as an amount of money. Deposits added to it, and a junior's
exit took off what the junior was paid. So a junior who left after a loss left that loss in the mark, and the seniors got nothing of later gains
until the rest of the tranche had earned it back. No exit was stopped and no principal was lost.

| story | on `50ac20d7` | now |
|---|---|---|
| m1 a large junior leaves after a loss made by real trades; then the vault earns 9% (attacker) | Sam 0 | Sam 21.33 USDC, the same as if the junior had stayed or never come |
| m2 two tranches on one vault, same deposits, same gain; one has a past (risk) | its senior earns 0, the other's 30.10 USDC | 30.10 USDC both |
| m3 the maker loses to their own trader as the only junior and leaves (convener) | Sam 0 of 30 | Sam 30 USDC |

`m4_a_senior_knows_the_mark` checks the deposit's limit, `m5_sync_after_every_atom` that a `Sync` rounds away at most three atoms. The random runs now also carry a
second bookkeeping that knows only the vault's price at each action: after every step the claim of a senior share has to be what those prices give.

Other forms of the mark were turned down. An amount scaled down at exits only: a deposit and an exit together would lower the mark at the juniors' expense. No mark: a
price that goes up and down would pay the seniors again on every way up. A price per junior share: one large junior deposit after a loss would move it.

A cheap read before round 2 found three more points, all on a build that was never merged (`988751b6`):

| point | on `988751b6` | now |
|---|---|---|
| m6 the only senior leaves after a loss, paid in full because the juniors bear it, comes back at the low price and starts with a new mark | took 25 USDC of the juniors' recovery | the mark stays: 0. The random runs have times when all seniors leave, and find it too |
| the vault's key can still bind the matcher (once) after people have paid in | possible | a tranche needs a vault whose matcher is bound (1120) |
| an exit worth one atom when a vault share is worth less: the vault burns a share and pays 0 without an error | refused (1016), but by a check the mutant table called unnecessary | `an_exit_that_would_be_paid_nothing` |

## Found by the council (earn-direct-1224-r2), no loss and no late exit

All three seats' stories of round 1 hold. Two seats showed that the seniors' part of one and the same rise depends on how often somebody acts during it, which nobody had said; the first
build did the same. It is now the stated rule with a proven floor ("What the seniors earn"), tested with four kinds of visitors (`m7_nobody_gets_the_seniors_below_the_floor`) and in every step of the
random runs. The amounts of the other limits are in the doc and in `m8`, `m9`; `m5` could not fail and now can. The client's default gap went from 1% to 0.1%, and it has a quote for deposits
(`edDepositQuote`). The program did not change.

## Found by the council (earn-direct-1224-r3), before any deployment

The build before this one (`000b1c3c`, kept as test data in `elfs/earn_direct_b3.so`) gave a depositor the whole rise of the tranche's value, also the part that the vault's rounding had given
to the shares the tranche already had, and then moved the mark without sharing anything out. With ordinary vault shares that is less than an atom. Anybody can make the shares of a new, empty
vault dear, though (`dear` in the tests), and then deposits of just under two vault shares moved it. No exit was stopped and nobody could take principal.

| story | on `000b1c3c` | now |
|---|---|---|
| n1 200 junior deposits at a share of 1 USDC lift the vault's price by 4%; twin tranches, one of them without the deposits | Sam 999.87 USDC, the twin 1,011.85 | Sam 1,011.54, the twin 1,011.80 (more actions, closer to the floor) |
| n2 the vault has lost 10%; Mal closes the gap to the mark with such deposits, leaves, and the vault earns the loss back (share 0.20 USDC) | Jane 964.82 of 1,000, Sam 1,032.99; it cost Mal 20.11 | Jane 1,157.61, Sam 1,030.14; it costs Mal 208.16 |

Now the rounding is a gain like any other: below the mark the juniors get it first, above it the seniors get their part, and the depositor pays for it. A third of the random runs start on a vault
with shares of 0.001 to 1 USDC. The quote for deposits counts the vault's rounding too (`n3`).

## Evidence

**PROVEN** (Lean, standard axioms only)
- `run_mono`: over any sequence of deposits, requests, cancels, exits, syncs and vault actions by anybody, no senior and no junior share's value falls.
  Only the vault's trading result can lower it. `ticket_keeps_value`: so a ticket's value does not fall while its owner waits.
- `gain_by_price`: one action after a gain of the vault lifts the seniors' claim by at least `seniorTargetBps` of `claim * (price / mark - 1)`, less three atoms, whatever the
  tranche's size. `gain_floor`: so by at least the factor `(price / mark) ^ target`, less three atoms; these factors multiply, so the floor is the same for any number of actions but for
  the atoms. That last step, from one action to many, is argument and tests, not a theorem. Both hold while the claim is not above the tranche's value at the mark; the random runs check that after every step, up to two atoms
  for each action so far. `bump_le_target`: no action gives the seniors more than `seniorTargetBps` of their pro-rata part of the gain. `mark_never_falls`: after any action the mark is the old one, or the vault's price
  before or after the action if that is higher. `exit_price`: an exit changes that price by no more than one atom of rounding over the vault.
- `mint_price`, `credit_le_paid`: a deposit does not lower the vault's price, and the depositor is credited no more than they paid.
- `juniors_first`, `split_conserves`: who bears a loss. `exit_paid`: a payment is the value, less at most the price of one vault share and one atom.
- `senior_exit_checks`, `junior_exit_checks` with `reach_inv`: in every state that can be reached, losses included, none of the program's subtractions or NAV checks
  stops an exit. `sync_ok`, `senior_exitPlan`, `junior_exitPlan`: the program's `UInt64` arithmetic returns exactly those numbers and does not fail
  (`sync_ok` for any price and any mark: the gain and the mark are cut off at the largest `UInt64` instead of failing).
- `direct_same`, `half_can_leave`, `lock_over`, `open_soon`, `notice_over`, `seniors_first`, `firm_stays`, `init_bounds`: the waits.
- The ELF is certified by lean-svm against the Lean source.

**TESTED** (certified ELFs of the devnet track, LiteSVM)
- `earn_direct_attacks.rs` (48): the tables above. On v9, v10, v11 and the three refused builds of this program the named checks and no others fail; on EarnDirect all hold.
- `earn_direct_guards.rs` (6): one account, flag or number wrong at a time, the right error each time. `ci/earndirect-mutants.py` deletes every guard and changes
  eighteen rules: 224 of 256 mutants are noticed by a named test; the other 32 cannot show, each with its reason (`ci/earndirect-mutants.tsv`).
  That run was made by hand on this source. CI does not repeat it: it checks that the table belongs to the current source and that every test it names exists, and runs the tests.
- `earn_direct_core.rs` (11): the limits; the split of gains and losses by hand; the same amounts asked by a ticket and by a direct holder, with
  positions up to the vault's limit and prices moved; a vault with a lockup and a stranger who deposits in the last slot of every window; the
  stranger who fills the market maker.
- 1,100 random runs of 300 steps by everybody (100 of them with trades and price moves), with a second tranche on the same vault, direct holders,
  and in a third of the runs a vault with a lockup. About 115,000 actions landed, about 1,000 times the last senior left; after each step the books equal the model to the atom, a senior share's claim is what the
  vault's prices at each action give and lies between the floor and the target, no exit is refused except by the lockup, and at the end everybody is out. CI runs 132 of them.
- The largest exit (2 markets open, 20 accounts) takes 13,600 compute units.
- An exit the vault refuses (510) is refused for a direct holder with the same code: 16 cases in `same_gate_as_a_direct_holder`, and `a_full_market_maker_holds_everybody_alike`.
- Not covered: a live cluster; Core's margin refusal (107), which no test met: the vault's own limit (510) came first every time.

**ASSUMED**
- The certificate says the ELF does what the Lean source says. lean-svm's separate read-bounds check finds no certificate for it (nor for BetaGate); account
  lengths are checked in the handlers, or follow from the program that made the account (the vault's portfolio, the quote mint).
- Loads, stores, account checks and CPIs in the handlers are linked to the model by reading and by the tests, not by a theorem.
- The vault and Core do what their own certified code says; the vault's formulas in the model were read from its source.
- Whoever offers tranches picks the vault. We offer one only on a vault we have made and paid into first ourselves: its shares then cost about an atom, which nobody can change cheaply afterwards.
  The program does not check this. Making vaults and tranches is open to anybody, and a vault with a bad matcher (or one whose program its maker can change)
  loses money for all its holders; it can also open positions in more than two markets, and then no exit of a tranche fits (1018), while a direct holder's still does. The vault program takes
  any matcher program its maker names. 1120 makes sure the matcher is known before the first deposit; whether it is a good one is for the app's list.

**Known limits**
- A leaver gives up their part of profit the vault has not been paid yet; it stays with those who stay. A direct holder does the same.
- Shares of a ticket still earn and lose. An owner may keep a ripe ticket and use it later. So a junior who keeps a ticket older than `juniorNotice` can take their
  cover out in any later slot; `pendJ` shows on chain how much cover that is, and no new senior deposit counts on it. A ticket that expires would not help (a
  junior can hold staggered tickets) and would give the program a way to end an exit.
- When the juniors' value is 0 no junior can deposit and the seniors carry further losses until a gain; a new tranche is the way on. When it is nearly 0
  new junior deposits can stop too, because the number of new shares has to fit: with 1 atom left for 100,000 USDC of junior shares, a stranger's 184.47 USDC fills it up, then every junior deposit
  is refused, and senior ones too once the stranger asks to leave. Every exit works, and a new tranche is the way on here too.
- After a loss the seniors earn again only above the old price, those who come later too (they are told, 1119). If the vault never gets there, the way on is a new
  tranche on the same vault.
- The juniors' part of a gain needs a junior. While only the locked minimum shares are left in the junior class (`juniorMinBps` 0 and nobody came, or all have
  left after their notice) that part falls to the locked shares and nobody can take it out; the seniors still get their own part, and no exit is touched.
  The app should show such a tranche as having no juniors. The locked shares get dear by it, and a new junior gets whole shares only: with one share at 7 USDC, 6 USDC is refused,
  13.90 USDC buys 7.00 and 100 buys 98. `edDepositQuote` shows it before.
- `Exit` with more shares than the ticket has takes all of it, as 0 does; `minOut` still holds.
- `new_inv` speaks of a vault that has shares, so the very first depositor of a new vault is covered by the tests, not by the model. `direct_same` counts a
  withdrawal of 0 vault shares as payable; the vault refuses it, and an exit worth so little ends in 1016 or at the vault.
- A tranche with more than half of its vault's capital can meet 510 by itself; the app should show how much can leave now (`edExitQuote` and a simulation).
