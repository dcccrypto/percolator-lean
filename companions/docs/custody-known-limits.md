# PositionCustody: known limits, for holders, sellers and buyers

Checklist item 6 (add-on product-safety checklist, approved 21 Dec 2026): the limits below are written for the people who use the add-on.
The technical statement of each, with the rows that measured it, is in `nft-custody-spec.md` (section names in brackets). This page adds no claim of
its own. If the two differ, the spec is right and this page is a bug.

Status: beta add-on. The program is on devnet only; nothing here has been deployed to mainnet.

## If you hold a position NFT
- PositionCustody does not work in a closed dex. There Core opens a portfolio only with the signature of the dex's own key, and RiskController uses that key to let in only its own pools and seats (`closed-dex.md`).
- The NFT is the key. Whoever holds it can withdraw, trade and close the position. There is no recovery if you lose access to the wallet that holds it. [Purpose, Instructions]
- Move the NFT only with custody's own Transfer. A plain token transfer, burn or approve on the NFT account is refused because the account is frozen. [Claims: Frozen NFT]
- Other people can still act on your portfolio in the ways Core allows without the owner: they can deposit into it, a keeper can refresh it and a liquidator can liquidate it. A deposit of one unit before you close makes your Close fail until you read the new capital and retry. Each such attempt costs the other person the unit, which you receive, but they can repeat it before every retry and so delay your Close and the rent refund for as long as they keep doing it. If you send a griefed attempt without preflight you pay the base fee for it (three attempts cost 15000 lamports in the test). Read the capital again and retry in the same moment you sign. [Claims: Outside calls, Close]
- Withdraw, Trade and TradeWithMatcher accept up to 8 trailing accounts. A matcher that needs a ninth is refused by custody, although Core alone would take it. [Claims: Trailing accounts, Exit limit]
- The add-on's program is upgradeable. On devnet today its upgrade authority is one ordinary wallet key: no multisig and no delay, so that key can change how custody behaves at any time. The devnet Core program that custody calls (ELSn3t5b...) has the same upgrade authority, so the same key can also change Core. A Squads timelock is intended for beta; it is not in place. Whether to freeze the program is the owner's decision and not made yet. Until then your exit (Withdraw, Close) depends on the upgrade authority not shipping a harmful upgrade. [K-dependencies: K4]
- Closing returns the rent of the custody record to you. The NFT mint's rent (about 0.00146 SOL) stays in the mint; classic SPL mints cannot be closed. [Disclosed residuals]

## If you sell a position
- A priced sale can fail. If anything writes to the portfolio between the snapshot and the landing (a deposit, a refresh), the sale is refused and you keep the NFT. A market whose price or status moves past the committed bounds also refuses it. [Claims: Priced sale, Sale commitment checks]
- You choose `maxValueDrop` and `maxMarkMove`. One `maxMarkMove` applies to every leg, so size it for your most volatile leg. [Disclosed residuals: R-3]
- A gift (no payment) uses the zero snapshot and unbounded bounds, and the program accepts it only in exactly that form. [Claims: Gift]

## If you buy a position
- The price you pay is not enforced by the program. Custody checks the portfolio bytes, the deadline and the market bounds. The payment is a separate instruction in the same transaction. Run the client's `checkSaleTransaction` on the exact transaction you will sign, and `verifyPosition` on the position, and do not sign if either returns a problem. [Claims: Client sale check, Sale value check]
- The fee check covers the base fee, the priority fee and the precompile signatures as the validator computes them (Agave 4.4.2 rules). A transaction that carries a program the client does not know is flagged and its fee is not given as a figure. [Claims: Client sale check]
- If you are the fee payer and the seller sends a sale that then fails, you can still be charged the transaction fee. The client holds that fee to `maxFeeLamports` (default 5000 lamports per signer you expect). [Claims: Priced sale]
- The sale commitment does not cover everything about the position. Not covered: a profit claim that is not yet in capital (Core may pay it below its face value, or later), the backing of that claim by the pool, insurance and buffer authorities, margin health beyond the mark, the ADL side scale, `lastOracleSlot`, and anything that happens after the sale. [Claims: Pending claims, Claim payout; Disclosed residuals: R-4, R-6]
- The oracle authority of a leg's market can move its price after the sale. Prefer legs on markets whose oracle authority you trust, and run `verifyPosition` with `trustedOracleAuths`. [Disclosed residuals: R-7]
- The client does not revoke delegations you granted earlier on your other token accounts. [Disclosed residuals: R5-3]
- `checkSaleTransaction` reads one transaction. It cannot see a payment made outside it for a gift. For a paid deal use a priced sale. [Disclosed residuals: R-5]

## What this add-on relies on
- Core (the percolator engine) at the pinned build `d8dee78`, unmodified. A defect in Core is outside this add-on. [Pins]
- The add-on's own on-chain program is the build with sha256 `df831cf62c188196f151625285c703ae3e6f569bd102ee50ca2ba0e9a222ba01`; CI rebuilds it from source and compares. [Evidence ids]
