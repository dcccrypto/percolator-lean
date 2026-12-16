updated: 2026-12-16 (v7.3, lane lean-custody-fix9 after council lean-custody-r9 FAIL 7.8 on claim-check reach; ELF 071321fc unchanged since v7)
# Spec: PositionCustody (`Companions/PositionCustody.lean`): position NFTs over Core portfolios

This is the current spec. The per-version notes of v1-v7.1 are in `~/leanmig/lanes/lean-custody-fix8/spec-nft-custody-before-fix8.md`
and in the council RESULT files; the changelog below lists them. Claim rule (v7.3): a sentence that states a limit, a bound or an
absolute cites a theorem or a GREEN row (`suite:ID`, see "Evidence ids"), or says "code read".
Every prose line of this spec, the Lean source, Verify and the client is registered (code read: `ci/custody_claims.py`): claim
lines in `ci/custody-claims.tsv` (with their evidence), other lines in
`ci/custody-prose.tsv` (these may not use a word of the list in `ci/custody_claims.py`; code read). `ci/check-custody-claims.sh` fails CI on an
unregistered or changed line, an evidence id that is not a GREEN catalogue row, or a tag the line does not support.
A copy of this file is committed as `companions/docs/nft-custody-spec.md`.

## Purpose
- Make a trading account transferable as an NFT. Core's portfolio `owner` is set at Op 5 InitPortfolio (SimpleOps.lean:261), and
  Core has no op that changes it (code read). So custody owns the portfolio from creation (row main:O1a: owner = custody PDA).
- The holder of the position NFT controls the portfolio through this program.

## Accounts / PDAs
- `CustodyRec` (144 B, client pre-created, signs Open, magic "PCUS"): `percProg`, `dex`, `portfolio`, `nftMint`, `bump`, `createdSlot`.
- `custodyPda = PDA(custody, ["pcus", rec.key, bump])`: the Core portfolio owner and the NFT freeze authority.
- `cfg = PDA(custody, ["pccf"])` at the canonical bump (80 B, magic "PCCF"): pins Core + Dex (main:CF1). InitConfig by a signer that
  is not the custody upgrade authority is refused 992 (main:CF0a, CF0b); a second InitConfig is refused (main:CF2); a non-canonical bump or a
  lookalike cfg is refused 991 (find2:C0-C4, C6-C8).
- NFT: classic SPL mint, decimals 0, supply 1, mint authority removed at Open, freeze authority = custodyPda (main:O1b, O2a-O2c). The NFT
  token account is frozen at Open and after each Op 7 (main:O1b, X0h).

## Instructions (1-byte opcode; Core ops by CPI with `custodyPda` signing as owner)
Ops 1-5 and 7 share the prefix `[crec, holder(S), holderTok, percProg, custPda]` and pass the holder gate N1.
| op | name | accounts after the prefix | Core CPI |
|---|---|---|---|
| 0 | Open | `[crec(W,S), opener(S), percProg, custPda, dex(W), portfolio(W), nftMint(W), openerTok(W), tokProg, cfg]`, data `[0, bump]` | Op 5 + SPL MintTo 1 + Freeze + SetAuthority(MintTokens -> None) |
| 1 | Withdraw | `dex, pfl, destTok, mint, vaultPda, tokProg, +<=8 markets` (find8:TR3, find9:TR4, TR5), data `[1, amount:u64]` | Op 7 |
| 2 | Trade | `dex, mkt, custPfl, otherPfl, otherOwner(S), +<=8 markets` (find8:TR1, find9:TR4, TR5), data `[2, side, <Op 11 data>]` | Op 11 |
| 3 | TradeWithMatcher | `dex, custPfl, lpPfl, matcherProg, matcherCtx, +<=8 markets/extra` (find8:TR2, find9:TR4, TR5), data `[3, <Op 23 data>]` | Op 23 |
| 4 | SetMatcher | `pfl [, matcherCtx]`, data `[4]` | Op 22 |
| 5 | Close | `pfl, nftMint, tokProg`, data `[5]` | Op 19 + SPL Thaw + Burn + CloseAccount(holderTok) + close crec (rent to the holder: main:K6) |
| 6 | InitConfig | `[cfg(W), authority(S,W), selfProg, programData, percProg, dex, sysProg]`, data `[6, bump]` | - |
| 7 | Transfer | `pfl(W), nftMint, destTok(W), tokProg, destOwner(S), ixSysvar, +legMarkets`, data `[7, snapshot:32, deadlineSlot:u64, maxValueDrop:u64, maxMarkMove:u64]` + n x `(kSide:u64, status:u8, markPrice:u64)` (57 + 17n B, n = active legs) | Op 22 clear + SPL Thaw + TransferChecked 1 + Freeze |
- Trailing accounts on Withdraw, Trade and TradeWithMatcher: 9 are refused 987 (find8:TR1-TR3), 16 are refused 987 (find9:TR4),
  and 17 fail the account-count check first with the builtin InvalidInstructionData (find9:TR5). With 9 trailing accounts a plain
  Core Trade (Op 11) lands (find8:TR1c) and a plain Core TradeWithMatcher (Op 23) against Toly's OracleAmm lands (find9:TR2c): the
  cap is custody's.
- Deposit (Op 6), refresh (Op 10), liquidation (Op 12/13) and resolved claims (Op 17) have no owner check in Core and need no proxy
  (VaultOps.lean:36-57; code read).

## Invariants
- N1 (holder gate): ops 1-5 and 7 succeed only when `holderTok` is a frozen classic SPL token account of `rec.nftMint`, owned by the
  signer, amount 1. Theorems `withdraw_requires_holder`, `trade_requires_holder`, `twm_requires_holder`, `matcher_requires_holder`,
  `close_requires_holder`, `transfer_requires_holder`, `holderGate_iff`, `n1_gate_blocks`; rows main:T3a-T3g, X1a, X1b, K1, S0,
  X0f.
- N2 (single holder): while the supply is 1, at most one token account passes the gate (`n1_single_holder`; supply rows main:O2a-O2c).
- N3 (fixed supply): after Open, MintTo and a reset of the mint authority are refused by SPL (main:O2a, O2b).
- N4 (Close): Core CloseAccount refuses a portfolio with an open leg (main:K0) or capital (find7:AT1a).
- Sale binding: Op 7 clears the Core matcher binding before the NFT moves (`transfer_clears_binding`, `requireMatcherCleared_zero`;
  main:X0i, find:F1b). After a sale the old holder's Withdraw, Trade, rebind and Op 23 drain are refused
  (main:X1a, X1b, X1c, X0j, find:F1c, F1e, F1f).

## Claims (v7.3; same text as the CLAIMS block of `PositionCustody.lean`)
- **Exit, Withdraw.** Custody's gate is the holder gate plus the trailing-account cap: 9 and 16 trailing accounts are refused 987
  (find8:TR3, find9:TR4), 17 fail the account-count check with InvalidInstructionData (find9:TR5).
  Custody reads no snapshot and no market status on Withdraw (code read; find6:E1).
  A Withdraw landed after an outsider's 1-unit deposit (find6:E1, find7:AT1d).
- **Exit, Trade / TradeWithMatcher.** Custody's gate is the holder gate plus the same cap (find8:TR1, TR2, find9:TR4, TR5). It
  matters where Core needs 9 trailing accounts, for example a TradeWithMatcher on a full 8-leg portfolio whose matcher needs an
  extra account (code read, no row).
- **Exit, Close.** An outsider's 1-unit Core Deposit landing before the holder's [Withdraw(capital), Close] makes Close fail 119 and
  the transaction reverts (find7:AT1a). Each reverted attempt costs the holder its fee (base fee 5000 lamports per signature, plus its priority fee if set; 3 griefs = 15000
  lamports, find8:ATK8a). Core Withdraw has no withdraw-all amount (2^64-1 -> 108, 0 -> 103; find8:ATK8b), so a griefer who
  front-runs every retry can delay Close and the refund of the crec + portfolio + NFT-account rent on every retry, for one fee + 1 unit
  per grief. A retry with the exact capital that is not front-run lands, and the holder receives the griefer's units (find7:AT1b,
  find8:ATK8a). A plain Core portfolio behaves the same (find7:AT1c).
- **Gift.** A gift or a move to one's own other key (Op 7 in gift mode: 57 B, zero snapshot, both bounds 2^64-1) reads no portfolio
  byte and no market. It landed after an outsider's deposit (find6:G1) and after an outsider's refresh of a leg (find6:G1b). Deadline
  994 (find6:G6) and last-top-level 995 (find6:G7) still apply. Not a gift: a zero snapshot with a bound below 2^64-1 or with leg
  commitments, or a real snapshot with both bounds 2^64-1 (find6:G3a, G3b, G4, G5).
- **Priced sale (disclosed liveness cost R-1).** Not guaranteed to land. A write to the portfolio between the snapshot and the landing
  fails it 993 (find2:G1, G5a, G5b, find3:E4, V1, V2, find6:G2), as do a K-drop cost above `maxValueDrop`, a mark further than
  `maxMarkMove` from the committed one and a market status change (997; find6:Ku1, Kd1, find4:M5, find8:RS1-RS5). Refresh and Deposit
  are permissionless, so a griefer can fail each attempt for one transaction fee. A failed sale reverts as one transaction: the NFT
  stays with the seller (find2:G1b) and the attempt costs its fee payer the fee. Committing value instead of bytes was rejected: it
  re-opens the field-list bypasses v4 closed (council lean-custody-r3 veto class).
- **Sale commitment checks.** Op 7 is refused unless it is the last top-level instruction and is itself that instruction (995;
  find3:W4, find4:W5, W5b), the slot is <= the deadline (994; find3:E1), the portfolio hashes to the snapshot (993; see Priced sale),
  the commitment count equals the active legs (987; find4:M4) and each leg market is the leg's own (996; find4:M3). The buyer received
  the committed bytes, matcherCtx aside (find3:E3).
- **Sale value check.** Kernel-checked for ONE leg (`checkLegValue_checks`, `checkMarkBound_ok`, `checkMarkBound_refuses`,
  `markWithin_iff`). No theorem covers the loop over the legs or the summed K-drop cost. Rows: on a 2-leg position, each leg's
  K-drop cost under `maxValueDrop` with their sum over it (find8:RS1), maxValueDrop = sum - 1 (find8:RS2), a K-drop, mark up, mark
  down or status flip on the second leg only (find8:RS3, RS4, RS4d, RS5), a K rise on one leg not offsetting a drop on the other
  (find8:RS7), controls that land (find8:RS6, RS6d); on an 8-leg position (slots 0-7), slot 7 alone (find9:LG1, LG2, LG3), slot 1
  mark -1001 (find9:LG4), maxValueDrop = the 8-leg sum - 1 (find9:LG5), 7 commitments for 8 legs (987, find9:LG6), a control that
  lands (find9:LG7); with slot 1 freed between two legs, the leg after the gap (find9:GP1, GP2; control GP3). One-leg rows:
  find6:Ku1, Ku2, Kd1, Kd2. A K-neutral oracle step (price move offset by funding) is caught by the mark bound (find5:K1a, K1b).
- **Saturation.** A leg cost or a running K-drop sum past 2^64-1 counts as 2^64-1. With maxValueDrop = 2^64-2 such a sale is
  refused 997 although the sum mod 2^64 is below 2^64-2 (find9:W1 two legs, W3 one leg); with 2^64-1 it lands (find9:W2, find6:O2,
  O4); with 0 it is refused 997 (find6:O1, O3). A wrapping add lands W1 (mutant CustWrapAdd). `tests/CustodyArithSim.lean` compares
  the arithmetic with exact Nat math (CI).
- **Pending claims.** A leg's PnL claim that is not in capital is not bound by the commitment. A claim Core would pay at the snapshot
  can be left pending by the buyer's first refresh while the sale still lands. Rows for the known causes: another winner's refresh
  with a fresh lazy gain (find8:PT3), a K rise on the bought leg (find8:PT1b; control PT1a), and on a fronting-on market the
  insurance authority's WithdrawInsurance (find8:PT2b; control PT2a; residual R-4). Other causes are not ruled out. `verifyPosition`
  flags a claim not in capital whether Core would pay it now ("not in capital yet", unit6:C11) or not ("would not pay", unit6:C10),
  and is quiet when nothing is outside capital (unit6:C15). Remedy: the seller refreshes the leg before the snapshot, so the payout is
  in capital, which the commitment binds (find6:R1).
- **Client coverage mirror.** `marketBacking` / `legRefreshOutcome` mirror Core `settleAndRefreshLeg` + `realizeWinnerPnl`: 300,000
  states vs an independent Kernels.lean mirror, 0 disagreements (`logs/custody-coverage-diff-head.log`); rows find6:P1, P2,
  unit6:C1-C14.
- **Client sale check.** `checkSaleTransaction` is a whitelist of what a sale transaction may contain: signers (find6:S1,
  unit6:S1-S5), fee payer and fee cap (find5:F1a-F1g, unit5:U1-U8, U20), ComputeBudget (unit5:U7-U9, unit6:W1, W2a, W2b), one
  custody Op 7 last with the buyer's commitment (find3:W1-W3, find2:G0, find5:K1c, unit5:U19), the agreed payment, the buyer's own NFT
  ATA create (find5:F2a-F2e, unit5:U10-U15, unit6:W3), other instructions naming buyer accounts (find5:F3a, unit5:U16, unit6:W4); a
  gift-mode Op 7 in a transaction that pays or runs other instructions is flagged (unit6:N2-N4, find6:G9). It does not revoke
  delegations the buyer granted earlier on other accounts (residual R5-3).

## Disclosed residuals (unchanged in v7.3)
- R-1 priced-sale griefing (above). R-3: one absolute `maxMarkMove` applies to each leg; size it for the most volatile leg.
- R-4: the realised-pool / insurance / buffer backing of posPnl is not bound by the commitment; an authority can withdraw it after the
  buyer's check (find8:PT2b). `verifyPosition` flags a seller or untrusted authority (find5:B1).
- R-5: a payment made outside the transaction for a gift is not seen by `checkSaleTransaction` (code read: it reads one
  transaction); a paid deal uses `saleCommit`.
- R5-3: earlier delegations on the buyer's other token accounts. R6-N1: upstream #192 (affects the pin; unchanged).
- Not bounded by the commitment: margin health beyond the mark, the ADL side scale, `lastOracleSlot`, the backing above, and anything
  after the sale. The NFT mint's rent (~0.00146 SOL) is not reclaimable (classic SPL mints cannot be closed; code read).
- Accepted exception R4-6: the 989 matcher read-back has no mutant of its own; covered by `requireMatcherCleared_zero`.

## Evidence ids
- `suite:ID` is one row of a suite, GREEN in each committed run listed in `companions/ci/custody-evidence.txt` (two runs per suite:
  g13 and g14 in v7.3): main = `e2e/custody-e2e.ts`, find = `custody-findings-e2e.ts`, find2..find9 = `custody-findingsN-e2e.ts`,
  unit5 / unit6 = `custody-client5-unit.ts` / `custody-client6-unit.ts`. Ids are unique within a suite (v7.3 renamed main's repeated
  group ids C0, CF0, O0, O1, O2, T3, X0, X1 to C0a, C0b, ...); the same id can name different rows in two suites, so the suite is
  required. `suite:A-B` cites the rows A to B of the suite's catalogue (the rows its source file defines).
- Each run's `custody-elf.sha256` binds the ELF, the suite file and the client source; CI checks the three hashes
  (`ci/check-custody-elf.sh`), that every catalogue row is ok once in each run (code read: `ci/custody_claims.py`), and that each cited row resolves
  (`ci/check-custody-claims.sh`; negative tests `ci/test-custody-claims.sh`).

## K-dependencies
- K4: custody companions are upgradeable under a Squads timelock in beta (reversible). PRODUCT §2 recommends freezing custody
  programs; Khubair decides. Exit is as stated in Claims: custody reads no snapshot and no market status on Withdraw (code read;
  find6:E1), and Close can be delayed by a griefer as described.

## Changelog
- v1 (14 Dec): Open / Withdraw / Trade / TWM / SetMatcher / Close behind the holder gate. Council r1 FAIL: a seller's matcher binding
  survived a plain SPL transfer.
- v2: frozen NFT account, Op 7 Transfer clears the binding, InitConfig pin. v3: destOwner must sign (find2:D2); canonical cfg.
- v4: required byte-exact snapshot, deadline, Op 7 last (replaced the v3 guard). v5: Op 7 top-level itself; value commitment (K,
  status, maxValueDrop). v6: mark commitment and maxMarkMove; client fee / signer / ATA whitelist.
- v7: gift mode; saturating K-drop cost; mark-bound theorems; client coverage mirror. v7.1: exit, pending-claim trigger and mark-bound
  text restated; evidence bound to the client hash.
- v7.2 (this): claim rule; rows find8 (RS1-RS7, RS4d, RS6d, ATK8a/b, PT1-PT3, TR1-TR3, TR1c); CLAIMS.tsv + CI claim check; row ids
  suite-qualified. No program or wire change.
- v7.3: claim check v2 (prose lock, row catalogue, tag and topic checks, negative tests); rows find9 (LG0-LG7, GP0-GP3, W1-W3,
  TR2c, TR4, TR5); main row ids made unique; trailing-cap and saturation text made exact. No program or wire change.
