# BufferTranche: known limits, for stakers and creators

Read this before you deposit or create a tranche. It lists what BufferTranche does not do. Each line points to the section of
`docs/btranche-design.md` that states the rule exactly (the design record is the source; this page repeats nothing it does not say). The
client states limits 1 to 11 in the staker disclosure (`trancheDisclosure`) before it builds a deposit, without the section numbers, the
test rows and the InitTranche note of limit 8; items 12 to 14 describe what the evidence covers and are not client lines. Each sentence of
limits 1 to 11 and of the disclosure is listed in `ci/btranche-sentences.tsv` with what stands behind it: a property that is enumerated, a
code read, or a note that it is a printed number, a pointer or a list of test rows.

## Your money

1. **It is not insurance.** The ledger takes a loss that Core charges to the market's buffer from the creator's junior first.
   That is an accounting order. A loss larger than the junior is shared by the senior shares, yours included, and you can lose value.
   (Section 6.3; client disclosure.)
2. **Exits are not instant, and you are exposed while you wait.** A staker requests an exit, waits `exitDelay` slots, then has
   `exitWindow` slots to complete it. A loss charged between request and completion comes out of the junior first, and the senior shares,
   yours included, share the part the junior does not cover. A staker whose exit completes before such a charge escapes at most their
   pro-rata share of that part plus 1 atom, both taken as if they had stayed (and before the payout rounding). The bound and a worked
   example are in section 6.3. **If you miss the window** the ticket expires (1080) and you keep the shares: you make a new request, which
   sets a new cap, and wait a full `exitDelay` again (section 8.3, R6-4). **Your exit is capped**: it pays the smaller of two amounts,
   each rounded down to the atom, less the payout rounding of limit 10. The first is `x * sv / seniorShares` after the settle when the
   exit lands; the second, the cap, is `x * claim / seniorShares` after the settle of your request. `x` is the shares in your ticket, `sv`
   the recorded senior value, `claim` the recorded senior claim, and `seniorShares` includes the 1000 dead shares. The program stores the
   cap in your receipt (`capVal`) and `claim` in the tranche account: read them there, do not work them out from past losses and gains.
   (Section 6.3, `senior_exit_capped`.)
3. **A loss that Core has not charged yet is not in the price you pay.** A deposit that is not a re-seed is priced at the value Core has
   charged (the recorded senior value divided by the senior shares, after the settle). If a loss is already visible but not charged, you
   share it with the stakers already in; the junior takes it first, and anything above the junior is spread over all senior shares, yours
   included. The junior and senior values the client prints are the values the tranche has stored: they predate a loss that Core has
   charged and no operation has settled yet (for example junior 40 shown, 15 once a charged loss of 25 is settled), the deposit is checked
   against the settled junior (1085), and the client adds a line with the settled values when the stored books differ from the buffer. A
   deposit, an exit request, an exit completion, a junior withdrawal and a sync settle the books when they land. (Section 8.1, "Deposit
   pricing".)
4. **The deposit price rule can refuse you; a refusal moves no value.** A deposit that is not a re-seed is refused (1090) when its shares would be
   worth more than 1 bp (0.01%) less than the amount credited, and when it would mint 0 shares (1074). A donation to the buffer
   can raise the share price, so small deposits can be refused while the price stays high. Up to 1 bp of the credit (plus 1 atom)
   stays in the senior value and is shared pro rata. (Section 8.1, D1.) A re-seed costs the 1000 atoms of the dead shares.
5. **Some states refuse staker deposits.** 1075: real stakers hold shares (`seniorShares` is above the 1000 dead shares) and the recorded
   senior value (`sv`) is 0 after the settle. The senior value is 0 after a loss that leaves the tranche's receipt with a live value of 0,
   that is while the receipt's shares times the buffer are below the pool's shares: an empty buffer, a buffer of 1 atom, and a larger
   buffer when the receipt is a small part of the pool. 1081: real stakers hold shares and the recorded senior value, after the settle, is
   above 0 and below the recorded senior claim (`claim`). 1069: the junior that stays is below `juniorMinBps` of the senior value after
   your deposit. 1085: the junior that stays is below the `minJunior` you were shown. 1086: an announced junior release is usable. A
   market that Core has wound down refuses deposits with 101 and cannot be re-opened. If more than one rule applies, the code is that of
   the rule checked first. A refusal moves no value. (Section 8.1, Re-seed, Re-opening, Wiped class, Last exit; section 7.1.)
6. **The creator's junior can stay locked.** While real stakers are in, a single open position (anyone's, any size) plus a fresh
   oracle can keep the junior locked for the market's life. A release needs a notice and is limited as section 6.2 and the
   JUNIOR-RELEASE rule in section 7.1 say; on a final market the creator can release at once.

## What can stop or reduce an exit (section 8.1, X1-X11)

7. **Exit refusals that move no value:** the amount of limit 2 is at least 1 atom but worth less than one pool share, or pays 0 after the
   payout rounding (1077; anyone can raise that floor with a donation), the ticket is early (1071) or expired (1080), the pool or Core refuse the withdraw, the token
   program refuses the transfer, or a settle gain would wrap past 2^64 - 1. Your shares and the books stay as they were.
   **An amount of 0 is not refused:** a completion that lands with an amount of 0 burns the shares in the ticket and pays 0. The amount is
   0 when one of the two amounts of limit 2 rounds down to 0, for example when the buffer is empty. An amount of at least 1
   atom that pays 0 after the payout rounding is refused (1077) and you keep the shares. The burned shares take no part in what the buffer receives later. A completion
   sets no minimum payout, so a loss that is charged first can make the amount 0. The app client (`client/btranche.ts`) works out the
   payout of a completion from the chain state it has just read, the payout rounding included, and refuses to build a completion that
   would pay 0; a junior withdrawal gets the same check. The check does not see a loss or another change that lands after that read, and
   another client may not make it. If the payout would be 0, cancel the request or let the ticket expire, and you keep the shares.
   On chain: btranche-rw-e2e L10c.model and L10d.dust-below-par (1 atom that would pay 0: refused, 1077) and
   tools/live-svm/tests/btranche_reaped.rs `closed_market_complete_exit_then_close_receipt` (0, closed market); refusals:
   btranche-findings11 Y4.dust-exit (1077, on the creator's withdrawal, which pays through the same `exitIm`), Y3.complete-over-shares and
   Y3.complete-over-ss (class limits), Y4.settle-wrap (the `claim` wrap, in a sync), each on account data the test wrote; the others are a
   code read (section 8.1, X1-X10).
8. **Issuer powers on a dex created with `allowFreeze == 1`** (USDC is one such mint): the token issuer can freeze the dex vault, your
   token account or the tranche's staging account, which blocks exits that pay more than 0, and a Token-2022 issuer or its permanent
   delegate can move or burn tokens outside this program. InitTranche does not check `allowFreeze`; check the dex and the mint yourself.
9. **Upgrade authorities are a trust dependency.** BufferTranche is upgradeable, and the tranche PDA owns the tranche's single
   InsuranceModule receipt, so whoever holds BufferTranche's upgrade authority can deploy code that takes the stakers' value and the
   junior together. The InsuranceModule and Core upgrade authorities are a trust dependency too, if they are upgradeable. The client's
   `verifyTranche` does not check them.
10. **Payout rounding.** A payout can be less than the ledger debits by less than one InsuranceModule share's value plus 1 atom
    (strictly below `buffer / total shares + 1`); the difference stays in the buffer. Example: buffer 5, pool shares 3, a debit of 3
    burns 1 share and pays 1, so it is short by 2 against 5/3 = 1.667. The same rounding applies to the credit on a deposit.
    (Section 8.1, X11.)
11. **The market can be re-created on another dex.** Core closes a market only with buffer 0, so stakers' value is 0 at that point;
    a re-created market on another dex can make later payouts revert while its buffer is nonzero. (X3.)
16. **Fee income can be taken by a stranger.** A tranche needs a buffer pool without waiting times, and anybody may deposit in that pool and call
    the Launcher's `Distribute`. So a stranger can, in one transaction, put money in the pool, have the market's fees handed out, and leave with
    most of the buffer's share of them. Measured with $500 in the tranche and $80 of fees for the buffer: a stranger with $5,000 gets $72.73, the
    seniors $5.82 instead of $64.00; with $100,000 the stranger gets $79.60. What you deposited is not touched, and neither are fees handed out
    before. Do not count on fee income. A pool with waiting times refuses this (505), but a tranche cannot use one. The three buffer pools of the
    devnet stack of 24 Dec 2026 have no waiting times. (Launcher limit 8; row X12.fee-share-in-one-transaction of e2e/litesvm/btranche-receipt.ts.)

## What the evidence covers (so you know what is checked)

12. The suites are builder runs on a local simnet (surfpool 1.10.0, the live mainnet feature set); CI re-builds and certifies the
    ELF and checks the committed results, and does not run the on-chain suites itself. (Section 8.3, R6-3.)
13. The 64-bit deposit price guard is tested (a model check and on-chain rows), not proven. No on-chain row drives its 128-bit
    branches. The client quote does not model the u64 overflow refusals; the program refuses those and no value moves.
14. The refusal 1075 has an on-chain row on books the test wrote (btranche-findings11 Y4.wiped-out); a real wipe of an ACTIVE market with
    a nonzero buffer is covered by the client mirror (u26), not by an on-chain row. The last-exit cases have on-chain rows:
    btranche-findings13 W10.dead-share-deficit and W10.newcomer-after-deficit-exits (real path: each staker leaves while the recorded
    claim is above the senior value, then a newcomer's deposit lands) and W7.reseed-dead-shares-at-0 (a re-seed at senior value 0, on
    books the test wrote); the client mirror is u27. X1-X11 are a code read, except the rows named in section 8.1 and above
    (btranche-findings11: 1077, class limits, the `claim` wrap; btranche-rw-e2e L10d: the payout rounding).

## Upgrading from the older program file

15. **Upgrading the program file does not repair a tranche whose books are already polluted.** Before the first deposit the creator holds the key
    of the tranche's InsuranceModule receipt. The older file booked whatever it found at that key, so a creator could put his own deposit there,
    sync, take the money out and close the receipt. The sync after that takes `jv` back down, but `jclaim` (the junior's restore target) stays.
    The new file counts the account only if it is the tranche's own receipt (owned by the InsuranceModule, right size and marker, this pool, owner
    = the tranche PDA), but it does not rewrite stored books. A later gain then first "restores" the junior up to `jclaim`, before the senior gets
    a share (`settle`). Measured: $400 put in and taken out, then $100 junior, $50 senior and $30 of fees: after the upgrade `jclaim` is still $400
    with `jv` $100, and the senior's exit pays 49.998999 instead of 72.498549.
    **Check every tranche before an upgrade.** In the tranche account compare `jclaim` (offset 464) with `jv` (offset 416); before the first
    deposit `sv`, `claim`, `jv` and `jclaim` must all be 0. After the first deposit, check that the account at the receipt key is the tranche's own
    receipt; before it the tranche names no receipt yet. `jclaim` above
    `jv` can also come from a real loss that the junior took, so then compare `jclaim` with the tranche's history of junior deposits and losses.
    Until a devnet tranche runs the new file, its creator can still pollute it this way.
