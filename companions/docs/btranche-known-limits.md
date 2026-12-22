# BufferTranche: known limits, for stakers and creators

Read this before you deposit or create a tranche. It lists what BufferTranche does not do. Each line points to the section of
`docs/btranche-design.md` that states the rule exactly (the design record is the source; this page repeats nothing it does not
say). The client shows limits 1 to 11 as lines of the staker disclosure (`trancheDisclosure`) before it builds a deposit; items 12 to 14
describe what the evidence covers and are not client lines.

## Your money

1. **It is not insurance.** The ledger takes a loss that Core charges to the market's buffer from the creator's junior first.
   That is an accounting order. A loss larger than the junior is shared by the senior shares, yours included, and you can lose value.
   (Section 6.3; client disclosure.)
2. **Exits are not instant, and you are exposed while you wait.** A staker requests an exit, waits `exitDelay` slots, then has
   `exitWindow` slots to complete it. Losses charged between request and completion are shared after the junior is gone. A staker
   who exits before a charge lands escapes part of it, and that part falls on the stayers. The bound and a worked example are in
   section 6.3. If you miss the window you request again and wait a full `exitDelay` again (section 8.3, R6-4). **Your exit is
   capped**: it pays the smaller of the value of your shares when it completes and your claim share at the time you requested it, so
   a gain that lands after your request does not raise the payout (the part above the cap stays in the senior value for the shares
   still in) and a loss charged before it lands lowers it (section 6.3, `senior_exit_capped`).
3. **A loss that Core has not charged yet is not in the price you pay.** A deposit is priced at the value Core has charged. If a
   loss is already visible but not charged, you share it with the stakers already in; the junior takes it first, and anything above
   the junior is spread over all senior shares, yours included. The junior and senior values the client prints are the values the
   tranche has stored: they predate a loss that Core has charged and no operation has settled yet (for example junior 40 shown,
   15 once a charged loss of 25 is settled), the deposit is checked against the settled junior (1085), and the client adds a line
   with the settled values when the stored books differ from the buffer. (Section 8.1, "Deposit pricing".)
4. **The deposit price rule can refuse you, and refusing costs nothing.** A deposit is refused (1090) when its shares would be
   worth more than 1 bp (0.01%) less than the amount credited, and when it would mint 0 shares (1074). A donation to the buffer
   raises the share price, so small deposits can be refused while the price stays high. Up to 1 bp of the credit (plus 1 atom)
   stays in the senior value and is shared pro rata. (Section 8.1, D1.) A re-seed costs the 1000 atoms of the dead shares.
5. **Some states refuse every deposit.** 1075 (senior value is 0 while stakers still hold shares; the receipt's live value is 0 for an empty buffer and also for a buffer
   of a few atoms, so the market can stay ACTIVE), 1081 (part of a senior loss is
   not yet restored), 1069 (the junior that stays is below `juniorMinBps` of the senior value after your deposit), 1085 (the junior
   dropped below the `minJunior` you were shown), 1086 (an announced junior release is usable). A market that Core has wound down
   refuses deposits with 101 and cannot be re-opened. A refusal moves no value. (Section 8.1, Re-seed, Re-opening, Wiped class,
   Last exit; section 7.1.)
6. **The creator's junior can stay locked.** While real stakers are in, a single open position (anyone's, any size) plus a fresh
   oracle can keep the junior locked for the market's life. A release needs a notice and is limited as section 6.2 and the
   JUNIOR-RELEASE rule in section 7.1 say; on a final market the creator can release at once.

## What can stop or reduce an exit (section 8.1, X1-X11)

7. **Exit refusals that move no value:** the payout is below one pool share (1077; anyone can raise that floor with a donation),
   the ticket is early (1071) or expired (1080), the pool or Core refuse the withdraw, the token program refuses the transfer,
   or a settle gain would wrap past 2^64 - 1 (client line: "Exit refusals that move no value"). Your shares and the books stay as
   they were. On chain: btranche-findings11 Y4.dust-exit (1077), Y3.complete-over-shares and Y3.complete-over-ss (class limits),
   Y4.settle-wrap (the `claim` wrap), on forged books; the others are a code read (section 8.1, X1-X10).
8. **Issuer powers on a dex created with `allowFreeze == 1`** (USDC is one such mint): the token issuer can freeze the dex vault,
   your token account or the tranche's staging account, which blocks exits, and a Token-2022 issuer or its permanent delegate can
   move or burn tokens outside this program. InitTranche does not check `allowFreeze`; check the dex and the mint yourself.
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

## What the evidence covers (so you know what is checked)

12. The suites are builder runs on a local simnet (surfpool 1.10.0, the live mainnet feature set); CI re-builds and certifies the
    ELF and checks the committed results, and does not run the on-chain suites itself. (Section 8.3, R6-3.)
13. The 64-bit deposit price guard is tested (a model check and on-chain rows), not proven. No on-chain row drives its 128-bit
    branches. The client quote does not model the u64 overflow refusals; the program refuses those and no value moves.
14. The refusal 1075 has an on-chain row on forged books (btranche-findings11 Y4.wiped-out); a real wipe of an ACTIVE market with a
    nonzero buffer, and the last-exit cases, are covered by the client mirror (u26, u27), not by an on-chain row. X1-X11 are a code
    read, except the rows named in section 8.1 and above (btranche-findings11: 1077, class limits, the `claim` wrap).
