updated: 2026-12-21 (v7.13, checklist lane; v7.12 was after council lean-custody-r19; ELF df831cf6 = the pin in ci/custody-elf-hashes.txt, built at the compiler pin a653dcf)
# Spec: PositionCustody (`Companions/PositionCustody.lean`): position NFTs over Core portfolios

Rewritten Core (24 Dec 2026, branch rw/addons-c). The rules below still hold; the Core line cites, sizes, ELF hashes and evidence rows named below are those of the
Core before the rewrite. New: the portfolio is 904 bytes and signs Open; a trade names each traded or held market in one list; the System program as matcher
clears the binding (Op 4, and the first step of a sale); Close returns the portfolio's rent through custPda. Formats: the header of `Companions/PositionCustody.lean`.
Rows on the rewritten Core: `e2e/custody-rw-e2e.ts`.

This is the current spec. Notes for v1-v7.1 are in `~/leanmig/lanes/lean-custody-fix8/spec-nft-custody-before-fix8.md` and in the
council RESULT files. Claim rule (v7.4): a sentence about a limit or a bound names a theorem with its statement, or GREEN rows as
`suite:ID` (see "Evidence ids"). Other sentences describe the code and are not claims.

Single source (v7.6). This file is the one place that states a custody claim, limit or disclosed residual, once each, in the
sections of "Claims" and "Disclosed residuals". Each other copy (comments in `PositionCustody.lean`, `PositionCustodyVerify.lean`
and `client/custody.ts`, client reason and advisory strings, e2e headers, row labels and printed details, `ci/custody-claims.tsv`,
other docs) is a pointer of the form `spec: <Section>` or a theorem or row name, or it states just what one row measured. The
Lean files keep theorem statements (the kernel checks them) and descriptions of the code. `ci/check-custody-single-source.sh`
greps the custody text outside this file for the key phrases of five sections (Claim payout, Close, Exit limit, Priced sale,
Pending claims), of the phrase class Reachability (reachable, hand-built) and of the residual lists (R-4, R-7), checks the `spec:` pointers, and refuses
two known overstatements (a sale-check authority claim, a failed-sale cite) and two stale Core cites. The other sections are kept single-source by
review.

Pins (v7.8). Two pins appear and each fact names which one it is checked against. Behaviour of Core that the e2e rows and the committed
evidence measure is Core d8dee78 as built into the evidence runs (the Core ELF the simnet runs). The Core line cites in this text are
checked against the Core sources, and `ci/custody_single_source.py` checks the cites it lists against a653dcf (the compiler pin; its Core
sources equal d8dee78's in the files those cites name; the `Core/Kernels.lean` cites in this text are d8dee78 line numbers and are not in the CI list).
`ci/check-custody-claims.sh` is an advisory lint: it pins each prose line and checks that the cited rows exist and are GREEN. It does
not judge whether a sentence is true. A copy of this file is committed as `companions/docs/nft-custody-spec.md`.

## Purpose
- Make a trading account transferable as an NFT. Core's portfolio `owner` is set at Op 5 InitPortfolio (Core/SimpleOps.lean:260-269; `PortfolioHeader.copy_owner`
  at :269), the one writer in Core's handlers (a grep for `copy_owner`; `set_owner` has no hits). So custody sets the owner at creation (main:O1a: owner = custody PDA), and after a
  sale it was still the PDA (main:X0h).
- The holder of the position NFT acts on the portfolio through this program.

## Accounts / PDAs
- `CustodyRec` (144 B, client pre-created, signs Open, magic "PCUS"): `percProg`, `dex`, `portfolio`, `nftMint`, `bump`, `createdSlot`.
- `custodyPda = PDA(custody, ["pcus", rec.key, bump])`: the Core portfolio owner and the NFT freeze authority.
- `cfg = PDA(custody, ["pccf"])` at the canonical bump (80 B, magic "PCCF"): pins Core + Dex (main:CF1). InitConfig by a signer that
  is not the custody upgrade authority was refused 992 (main:CF0a); with Core's programdata account passed in place of custody's
  it was refused 992 (main:CF0b); a second InitConfig was refused (main:CF2); a
  non-canonical bump or a lookalike cfg was refused 991 (find2:C0-C4, find2:C6-C8).
- NFT: classic SPL mint, decimals 0, supply 1, mint authority removed at Open, freeze authority = custodyPda (main:O1b,
  main:O2a-O2c). The NFT token account is frozen at Open and after each Op 7 (main:O1b, main:X0h).

## Instructions (1-byte opcode; Core ops by CPI with `custodyPda` signing as owner)
Ops 1-5 and 7 share the prefix `[crec, holder(S), holderTok, percProg, custPda]` and check the holder (N1 below).
| op | name | accounts after the prefix | Core CPI |
|---|---|---|---|
| 0 | Open | `[crec(W,S), opener(S), percProg, custPda, dex(W), portfolio(W), nftMint(W), openerTok(W), tokProg, cfg]`, data `[0, bump]` | Op 5 + SPL MintTo 1 + Freeze + SetAuthority(MintTokens -> None) |
| 1 | Withdraw | `dex, pfl, destTok, mint, vaultPda, tokProg, +markets`, data `[1, amount:u64]` | Op 7 |
| 2 | Trade | `dex, mkt, custPfl, otherPfl, otherOwner(S), +markets`, data `[2, side, <Op 11 data>]` | Op 11 |
| 3 | TradeWithMatcher | `dex, custPfl, lpPfl, matcherProg, matcherCtx, +markets/extra`, data `[3, <Op 23 data>]` | Op 23 |
| 4 | SetMatcher | `pfl [, matcherCtx]`, data `[4]` | Op 22 |
| 5 | Close | `pfl, nftMint, tokProg`, data `[5]` | Op 19 + SPL Thaw + Burn + CloseAccount(holderTok) + close crec (rent to the holder: main:K6) |
| 6 | InitConfig | `[cfg(W), authority(S,W), selfProg, programData, percProg, dex, sysProg]`, data `[6, bump]` | - |
| 7 | Transfer | `pfl(W), nftMint, destTok(W), tokProg, destOwner(S), ixSysvar, +legMarkets`, data `[7, snapshot:32, deadlineSlot:u64, maxValueDrop:u64, maxMarkMove:u64]` + n x `(kSide:u64, status:u8, markPrice:u64)` (57 + 17n B, n = active legs) | Op 22 clear + SPL Thaw + TransferChecked 1 + Freeze |
- Trailing-account limits, the exit limit and the calls Core takes without an owner signature: see Claims (Trailing accounts,
  Exit limit, Outside calls).

## Invariants (theorems)
- N1 (holder gate). `withdraw_requires_holder : N1 handleWithdraw`, and the same for `handleTrade`, `handleTradeWithMatcher`,
  `handleSetMatcher`, `handleClose`, `handleTransfer` (PositionCustodyVerify). `N1 h` says: a run of `h` that returns `.ok () t`
  from `s` parsed the input, its accounts 1 and 2 are `holder` and `holderTok`, `crec` passed `checkRec`, and in `s` the holder
  signed, `holderTok` has mint `crec.nftMint`, token owner `holder`, amount 1, state Frozen, owner the classic SPL Token program
  and size 165. Rows: main:T3a-T3g, main:X1a, main:X1b, main:K1, main:S0, main:X0f (refused 982 / 984 / 985).
- `holderGate_iff : holderGate m o a s = true ↔ (m = true ∧ o = true ∧ a = 1 ∧ s = 2)`;
  `n1_gate_blocks : a ≠ 1 → holderGate m o a s = false`.
- N2 (single holder). `n1_single_holder : (xs.map (fun t => t.amount.toNat)).sum ≤ 1 → (xs.filter TokView.passes).length ≤ 1`,
  for `xs` the token accounts of the NFT mint. Supply rows: main:O2a-O2c.
- N3 (fixed supply). After Open, MintTo and SetAuthority(MintTokens) were refused 5 (main:O2a, main:O2b).
- N4 (Close). Core CloseAccount refused 119 a portfolio with capital and an open leg (main:K0). See Claims (Close).
- Sale binding. `transfer_clears_binding` (statement in PositionCustodyVerify): a successful Op 7 ran the checks, then the Core
  Op 22 clear and the read-back `matcherCtx = 0` (`requireMatcherCleared_zero`), then the thaw, the NFT move and the freeze, in that
  order. Rows: main:X0i, find:F1b. After a sale the old holder's Withdraw, Trade, rebind and Op 23 drain were refused (main:X1a,
  main:X1b, main:X1c, main:X0j, find:F1c, find:F1e, find:F1f).

## Claims (v7.6; one statement of each claim)
- **Trailing accounts.** On Withdraw, Trade and TradeWithMatcher, 9 trailing accounts were refused 987 (find8:TR1, find8:TR2,
  find8:TR3), 16 were refused 987 (find9:TR4), and 17 gave the builtin InvalidInstructionData (find9:TR5). With 9 trailing
  accounts a plain Core Trade (Op 11) landed (find8:TR1c), and so did a plain Core TradeWithMatcher (Op 23) against Toly's
  OracleAmm (find9:TR2c): the 9-account refusal is custody's.
- **Exit limit.** A TradeWithMatcher on a portfolio with 8 legs whose matcher needs one extra account has 9 trailing accounts, so
  custody refuses it with 987 (the 8-account cap in `cpiTwm`, as in find8:TR2) where Core alone accepted 9 trailing accounts on
  Op 23 (find9:TR2c). No row runs this 8-leg case (code read).
- **Open checks.** Open was refused 980 for another Core (main:O0i, find:F2b) and 981 for a foreign Dex (main:O0h, find:F2a); 984
  for a custody PDA derived from another record (main:O0f) and for one that is a wallet that signs (main:O0g); 983 for a mint
  with another mint authority, another or no freeze authority, or 6 decimals (main:O0a-O0d). Open on a portfolio another key had
  already initialised was refused by Core's InitPortfolio (main:O0j).
- **Frozen NFT.** After Open the mint authority was null and the supply 1 (main:O1b, main:O2a-O2c). Plain SPL Transfer, Burn,
  Approve and SetAuthority on the frozen NFT account were refused 17 (main:X0a-X0d, find2:S1-S3).
- **Op 7 destination and data.** `destOwner` signed and owned `destTok` (find2:D2, find2:D3); a `destTok` owned by the custody
  PDA or by a program id was refused (find2:D0, find2:D1); a `destTok` with a delegate or a close authority was
  refused (find2:D4, find2:D5; Open's openerTok with a delegate: find2:D6). Data lengths refused 987: 5 B (find2:G4), 1 B (find2:G2b), the v4 41 B form (find4:M4b),
  the v5 58 B form (find5:K1d).
- **Outside calls.** Deposit (Op 6), refresh (Op 10), liquidation (Op 12/13) and resolved claims (Op 17) take no signature of the
  portfolio owner in Core (a Deposit is signed by the depositor's token authority) (Core/VaultOps.lean:36-57; Percolator/TypedAccounts.lean:70-82 Op 6, :120-127 Op 10, :143-164 Op 12/13, :178-185 Op 17), and custody does not proxy them. An outsider's Deposit landed on a
  custody portfolio (find6:E1, find7:AT1a), and so did a keeper refresh (find6:G1b).
- **Withdraw.** Trailing accounts: see Trailing accounts. A holder's Withdraw landed after an outsider's 1-unit deposit
  (find6:E1, find7:AT1d).
- **Close.** An outsider's 1-unit Core Deposit before the holder's [Withdraw(capital), Close] made Close fail 119 four times, and
  each transaction was refused at preflight and not submitted (find7:AT1a). Three griefed attempts sent with skipPreflight (one signature, no priority fee) cost the holder 15000 lamports in base fees (find8:ATK8a).
  Withdraw(2^64-1) was refused 108 and Withdraw(0) refused 103 (find8:ATK8b). A retry with the re-read capital landed, and the holder
  received the griefer's units (find7:AT1b, find8:ATK8a). A plain Core portfolio gave the same 119 (find7:AT1c). A griefer who
  deposits 1 unit before each retry can delay Close and the rent refund for as long as they keep doing it (find7:AT1a: 4 in a
  row; find8:ATK8b: no withdraw-all amount). Each grief costs the griefer the deposited unit, which the holder receives at Close
  (find7:AT1b, find8:ATK8a: 3 griefs, 3 units); the griefer's own transaction fees are not measured.
- **Gift.** Op 7 in gift mode (57 B, zero snapshot, both bounds 2^64-1) landed after an outsider's deposit (find6:G1) and after an
  outsider's refresh of a leg (find6:G1b). The deadline 994 (find6:G6) and last-instruction 995 (find6:G7) checks applied. Refused 993
  as not a gift: a zero snapshot with maxMarkMove 0 (find6:G3a) or maxValueDrop 0 (find6:G3b), with a leg commitment (find6:G5), and a real
  snapshot with both bounds 2^64-1 after an outsider's deposit changed the bytes (find6:G4).
- **Priced sale (disclosed liveness cost R-1).** It can be made to fail. A write to the portfolio between the snapshot and the
  landing gave 993 (find2:G1, find2:G5a, find2:G5b, find3:V1, find3:V2, find6:G2); a mark 1001 from the committed one
  with maxMarkMove 1000 gave 997 (find6:Ku1, find6:Kd1); a status change 997 (find4:M5, find8:RS5). An outsider's
  1-unit Deposit (find6:G2) failed a sale (see Outside calls). A keeper refresh changed the bytes (find6:G1b); find3:E4 asserts 993 when it changed them and a landed sale when not, so it does not show a refresh failing a sale. Both rows send with preflight on,
  so the refused transaction was not submitted and no fee is claimed. No row on this route measures the fee of a failed sale (find8:ATK8a
  measures the holder's fee on the Close route, sent with skipPreflight). If the buyer is the fee payer and the seller sends the co-signed sale
  with skipPreflight after the bytes changed, the failed transaction still charges the buyer its fee, which the fee flag holds to `maxFeeLamports`
  (default: 5000 lamports per expected signer; spec: Client sale check). No row measures the griefer's cost on this route. The seller can also build a
  sale the client returns [] for that fails at landing with the bytes unchanged: a SetComputeUnitLimit of 0, or a loaded-accounts limit of 1 byte (unit6:Q4
  passes such a loaded-accounts limit, unit6:K5 a limit of 0). Agave can still charge the fee for it, and the same bound holds: the fee flag holds it to `maxFeeLamports`. No simnet row sends it. After a failed sale the seller still held the NFT
  (find2:G1b). Committing value instead of bytes was rejected: it re-opens the field-list bypasses v4 closed (council
  lean-custody-r3 veto class).
- **Sale commitment checks.** Refused 995: an instruction after Op 7 (find3:W4), a wrapper that CPIs Op 7 (find4:W5, find4:W5b), a
  fake Instructions sysvar (find3:E2). Refused 994: past the deadline (find3:E1). Refused 993: bytes changed (above). Refused 987:
  fewer commitments than active legs (find4:M4, find9:LG6). Refused 996: a market that is not the leg's (find4:M3). The
  buyer received the committed bytes, matcherCtx aside (find3:E3).
- **Sale value check.** Theorems cover single steps: `markWithin_iff : markWithin n c b = true ↔ (n.toNat ≤ c.toNat + b.toNat ∧
  c.toNat ≤ n.toNat + b.toNat)`; `checkMarkBound_ok`, `checkMarkBound_refuses`; `checkLegValue_checks` (on success: j < n, the
  market key is the leg's market, its owner is percProg, its status equals the committed one, and `markWithin` holds; it has no
  K-drop conjunct). No theorem covers the loop over the legs or the summed K-drop cost compared with maxValueDrop. K-drop rows
  cover it. In find6:O1-O4, find8 and find9 the K-drop comes from a committed K set above the market's K (the market K does
  not move). In find4:M1 and find4:M2 a real oracle move drops K. In find4:M2b and find6:L1 a real oracle move raises it (cost 0):
  - one leg: find4:M1 (refused 997), find4:M2 (inside the bound, landed), find4:M2b (a favourable price step with maxValueDrop 0,
    landed),
    find6:L1, find6:O1, find6:O2, find9:W3;
  - two legs: find8:RS1, find8:RS2, find8:RS3, find8:RS6, find8:RS6d, find8:RS7, find6:O3, find6:O4, find9:W1, find9:W2.
    find8:RS1: maxValueDrop = the larger leg cost, so neither leg alone is over it; the sum is over it; refused 997. find8:RS7: a
    K rise on one leg did not offset a drop on the other;
  - eight legs: find9:LG1, find9:LG5, find9:LG7. find9:LG5: maxValueDrop = the 8-leg sum - 1, refused 997;
  - a gap at slot 1: find9:GP1, find9:GP3.
  - Mark-bound rows (maxValueDrop 2^62 in find6): find6:Ku1, find6:Ku2, find6:Kd1, find6:Kd2. In find8:RS4, find9:LG2 and
    find9:GP2 the committed mark is the market mark + 1001; in find8:RS4d and find9:LG4 it is the market mark - 1001; each was
    refused 997 with maxMarkMove 1000, and the market mark does not move in these rows. Status rows: find8:RS5, find9:LG3. Count
    row: find9:LG6 (7 commitments for 8 legs, refused 987).
  - A K-neutral oracle step (mark moved 5000, K unchanged) was refused with maxMarkMove 1000 (find5:K1a) and landed with
    maxMarkMove 5000 (find5:K1b).
- **Saturation.** In find9:W1 (two legs) and find9:W3 (one leg) the cost is above 2^64-1 and its value mod 2^64 is below 2^64-2;
  with maxValueDrop = 2^64-2 the sale was refused 997. With maxValueDrop = 2^64-1 it landed (find9:W2, find6:O2, find6:O4); with 0 it
  was refused 997 (find6:O1, find6:O3). The mutant CustWrapAdd (wrapping add) landed find9:W1
  (`e2e/out/custody-v7-find9-red-wrapadd`). `tests/CustodyArithSim.lean`
  compares the arithmetic with exact Nat math (CI).
- **Pending claims.** The commitment does not cover a leg's PnL claim that is not yet in capital. Rows where a claim covered at the
  snapshot was left pending after the buyer's first refresh while the sale landed: another winner's refresh with a fresh lazy gain
  (find8:PT3), a K rise on the bought leg (find8:PT1b; control find8:PT1a), WithdrawInsurance on a fronting-on market (find8:PT2b;
  control find8:PT2a; residual R-4). We have not ruled out other causes. `verifyPosition` flagged a claim not in capital that Core
  would pay ("not in capital yet", unit6:C11) and one it would not pay ("would not pay", unit6:C10), and returned an empty list
  when no claim was outside capital (unit6:C15). Remedy for the "not in capital yet" flag: the seller refreshes the leg before the snapshot (find6:R1). A refresh does not fix the "would not pay" flag (Core/Kernels.lean:654-687 at Core d8dee78).
- **Claim payout (Core d8dee78, not custody).** `positionValue` counts a PnL claim at face, and `unbackedClaims` counts the ones
  that are not covered; Core may pay a claim below face. While the market is ACTIVE a refresh pays the leg's whole posPnl when
  P+_m does not exceed R_m, or when R_m plus the insurance Core may front (maxFrontBps cap) covers P+_m, and otherwise leaves it
  pending (Core/Kernels.lean:625-628, :654-687); if R_m plus that insurance passes 2^64-1, Core's checkedAdd64 (Core/Kernels.lean:627) makes the
  refresh fail (`verifyPosition` names this case, unit6:C16); a later loss on the open leg burns its posPnl first (Core/Kernels.lean:760-764).
  In WINDDOWN a refresh pays 0 (Core/Kernels.lean:660-661). ResolveMarket sets resolvedNum = min(R_m, P+_m) and
  resolvedDen = P+_m (Core/SimpleOps.lean:299-303); ClaimResolved pays floor(posPnl * resolvedNum / resolvedDen) and zeroes
  the rest (Core/TradeAndLiqOps.lean:448-460). Row: find10:RZ1, a claim that unbackedClaims counted at face was paid below that
  face at resolution. With R_m = 0 the formula pays 0 (floor(posPnl * 0 / P+_m) when P+_m is not 0); that follows from the two Core lines just
  cited, and no row runs it. Core's theorem `uncovered_settlement_counterexample_proRata_bridge`
  (Percolator/Verify/TypedPnlSolvent.lean:664) covers one hand-built witness state, `witnessPre` (TypedPnlSolvent.lean:362-378; it
  leaves kShort at 0 where InitMarket sets 2^62, SimpleOps.lean:134, Layout.lean:25): after `settleAndRefreshLeg` on it the market is WINDDOWN with
  R_m = 0 and P+_m = 1, and Core's resolved-market payout model, applied to that market with its open interest set to 0, pays each
  claim 0. It does not say that such a state can be reached on a deployed market, and custody does not rely on it.
- **Client coverage mirror.** `marketBacking` / `legRefreshOutcome` were compared with an independent Kernels.lean mirror on 300,000
  states: 0 disagreements (`logs/custody-coverage-diff-head.log`). Rows: find6:P1, find6:P2, unit6:C1-C14.
- **Client sale check.** `checkSaleTransaction` returns a list of problems. Rows by topic: signers (find6:S1, unit6:S1-S5), fee
  payer and fee cap (find5:F1a-F1m, unit5:U1-U6, unit5:U20, unit6:F1-F8), ComputeBudget (unit5:U7-U9, unit6:W1, unit6:W2a, unit6:W2b, unit6:Q1-Q4b, find5:F1n), the custody
  Op 7 and the buyer's commitment (find3:W1-W3, find2:G0, find5:K1c, unit5:U19), the buyer's own NFT ATA create (find5:F2a-F2e,
  unit5:U10-U15, unit6:W3), other instructions naming buyer accounts (find5:F3a, unit5:U16, unit6:W4), a gift-mode Op 7 with a
  payment or other instructions (unit6:N2-N4, find6:G9). An ed25519, secp256k1, secp256r1, BPF-loader or Vote instruction is flagged as an
  unknown program, so for such a transaction the fee work sets the number in a list that is already not empty. It does not revoke delegations the buyer granted earlier on other
  accounts (residual R5-3).

## Disclosed residuals (v7.6)
- R-1 priced-sale griefing: see Priced sale. R-3: one `maxMarkMove` applies to each leg; size it for the most volatile leg.
- R-4: the realised-pool / insurance / buffer backing of posPnl is not in the commitment (see Pending claims; an insurance
  authority withdrew its part after the buyer's check in find8:PT2b). `verifyPosition` flags a seller authority (find5:B1), and, when the caller passes `trustedOracleAuths`, an authority not in that list (unit6:T1); `checkSaleTransaction` does not check authorities.
- R-7: an oracle authority of a leg's market can move its price. During the sale window the commitment's mark and K-drop bounds
  apply (find4:M1); after the sale the same authority can still move the price, so a buyer should prefer legs on markets whose
  oracle authority they trust. `verifyPosition` flags a leg market whose oracle authority is the seller (find4:M0) or, when `trustedOracleAuths` is given, not in that list (unit6:T1); `checkSaleTransaction` does not check oracle authorities. Run `verifyPosition` with both.
- R-5: `checkSaleTransaction` reads one transaction, so it does not see a payment made outside it for a gift; a paid deal uses
  `saleCommit`.
- R-6: payout of a PnL claim that is not in capital: see Claim payout (row find10:RZ1).
- R5-3: earlier delegations on the buyer's other token accounts. R6-N1: upstream #192 (affects the pin; unchanged).
- Not in the commitment: margin health beyond the mark, the ADL side scale, `lastOracleSlot`, the backing above, and events after
  the sale. The NFT mint's rent (~0.00146 SOL) stays in the mint (classic SPL mints have no close instruction).
- Accepted exception R4-6: the 989 matcher read-back has no mutant of its own; `requireMatcherCleared_zero` states it.

## Evidence ids
- `suite:ID` is one row of a suite, GREEN in each committed run listed in `companions/ci/custody-evidence.txt` (two runs per suite:
  g15 and g16 in v7.4): main = `e2e/custody-e2e.ts`, find = `custody-findings-e2e.ts`, find2..find9 = `custody-findingsN-e2e.ts`,
  unit5 / unit6 = `custody-client5-unit.ts` / `custody-client6-unit.ts`. Ids are unique within a suite; the same id can name
  different rows in two suites, so the suite prefix is part of the cite. `suite:A-B` cites the rows A to B of the suite's
  catalogue (the rows its source file defines).
- Each run's `custody-elf.sha256` names the ELF, the suite file and the client source, and each unit log names the client, the
  unit suites and the ELF of its GREEN run; `ci/check-custody-elf.sh` compares them with the head files.

## K-dependencies
- K4: custody companions are upgradeable. On devnet the upgrade authority is one wallet key (no multisig, no delay); a Squads timelock is intended for beta and is not in place. PRODUCT §2 recommends freezing custody
  programs; Khubair decides. Exit: see Withdraw and Close in Claims.

## Changelog
- v1 (14 Dec): Open / Withdraw / Trade / TWM / SetMatcher / Close behind the holder gate. Council r1 FAIL: a seller's matcher binding
  stayed bound after a plain SPL transfer.
- v2: frozen NFT account, Op 7 Transfer clears the binding, InitConfig pin. v3: destOwner signs (find2:D2); canonical cfg.
- v4: required byte-exact snapshot, deadline, Op 7 last (replaced the v3 guard). v5: Op 7 top-level itself; value commitment (K,
  status, maxValueDrop). v6: mark commitment and maxMarkMove; client fee / signer / ATA whitelist.
- v7: gift mode; saturating K-drop cost; mark-bound theorems; client coverage mirror. v7.1: exit, pending-claim and mark-bound text
  restated; evidence names the client hash.
- v7.2: claim rule; rows find8; claim registry and CI claim lint; row ids suite-qualified. No program or wire change.
- v7.3: claim lint v2; rows find9:LG0-LG7, find9:GP0-GP3, find9:W1-W3, find9:TR2c, find9:TR4, find9:TR5; main row ids made unique. No program or wire change.
- v7.4: claims cut to theorems with statements and suite-qualified rows; the sale value check text agrees on the client,
  Lean and spec; the claim lint is advisory; mark-direction wording of find8/find9 rows; unit logs name the ELF. No program or wire
  change.
- v7.5 (fix11): Claim payout with Core's resolution rule; row find10:RZ1; exit-limit and Close-grief disclosures restored.
- v7.6 (fix12): single source. Trailing accounts, Exit limit and Outside calls moved into Claims; R-1, R-4, R-6 and N4
  point to their Claims; the Core theorem `uncovered_settlement_counterexample_proRata_bridge` is described as covering one
  hand-built witness state; Close-grief cost matches find8:ATK8a; the Priced-sale text says no fee is claimed for the preflight rows
  (find3:E4, find6:G2). No program or wire change.
- v7.7 (r14): the default compute-unit limit of the buyer fee bound follows Agave's: with no SetComputeUnitLimit the limit counts 3000 CU per builtin instruction
  (ComputeBudget included) and 200000 per other instruction (agave v4.4.2; rows unit6:F1-F8, find5:F1h-F1j); a Vote-program instruction
  without a limit is flagged. Face-value qualifier on the `verifyPosition` docstring; the Remedy sentence scoped to the flag a
  refresh fixes; the `trustedOracleAuths` cites point at unit6:T1; the header names the ELF df831cf6, which differs from
  071321fc because the compiler pin moved to a653dcf (commit 934478cc, source unchanged). No program or wire change.
- v7.8 (r15): `agaveFee` adds the precompile signatures (ed25519, secp256k1, secp256r1: data[0] of each such instruction, as Agave
  counts them; fee/src/lib.rs:42-54) to the signature fee, and returns null (flagged) for such an instruction when the data is not
  supplied; the total saturates at u64. Rows unit6:G1-G9 (precompile fee, saturation), unit6:H1-H3 (Token-2022 counts as a non-builtin, 200000 CU),
  unit6:J1-J4 (round-up with an explicit limit). The pins paragraph above names d8dee78 (evidence) and a653dcf (cite checks). No program or wire change.
  Rows that fail on the 44c061c8 client (the client before v7.8; the head unit6, measured by ci/check-custody-red-list.sh against e2e/legacy/custody-44c061c8.ts and the committed log ci/custody-red-44c061c8-unit6.log):
  unit6:G1 unit6:G2 unit6:G3 unit6:G4 unit6:G5 unit6:G7 unit6:G8 unit6:G9 unit6:G10 unit6:G11 unit6:G12 unit6:G17 unit6:G17b unit6:G19 unit6:K6 unit6:K7
  unit6:Q1 unit6:Q1b unit6:Q1c unit6:Q1d unit6:Q3 unit6:Q3b unit6:Q3c unit6:Q3d unit6:Q3e unit6:Q3f unit6:Q3g unit6:Q3h unit6:Q3i unit6:Q3j unit6:Q3k unit6:C16 (the Q rows and unit6:C16 since v7.11).
  The other unit6 rows pass on it.
- v7.9 (r16): the rows unit6:G10-G19 pin the builtin set (secp256r1 is not a builtin; secp256k1, ed25519 and the loaders are), the one-byte precompile
  count and the u64 saturation of the priority part; unit6:T1e-T1g cover the buffer-authority half of the `trustedOracleAuths` check (unit6:T1a-T1d cover the oracle and
  insurance halves); unit6:V1 shows that a v1 message is refused. The fee flag names the transaction signatures and the precompile signatures separately. `agaveFee`
  holds for legacy and v0 messages (a v1 message takes its priority fee from the message config; `checkSaleTransaction` refuses v1 bytes) and takes lamports_per_signature
  as 5000 (Agave v4.4.2). Seven client mutants are added to make-client-mutants-custody.sh and each fails a named unit6 row. No program or wire change.
- v7.10 (r18): the fee code is held by a differential fuzz against an independent Agave v4.4.2 reference (e2e/custody-fee-fuzz.ts, e2e/custody-agave-ref.ts;
  ci/check-custody-fee-fuzz.sh: 100000 mixes per level on a fixed seed and on a printed random seed) and the client mutants of make-client-mutants-custody.sh run against unit5, unit6 and the fuzz
  (ci/check-custody-mutants.sh): a mutant that survives them fails CI. Rows unit6:K1-K8 name the r17 mutants xSIGNLIM, xSIGNPRICE, xCAPSLACK, xFIRSTBYTE and xLIM0 (and xPRE7BIT, x1B, nogift) and
  unit6:Q1-Q3 pinned the ComputeBudget behaviour of that client (replaced in v7.11); unit5 now reads CUSTODY_CLIENT (before, a mutant run of unit5 tested the head client).
  The list of rows that fail on 44c061c8 is measured (ci/check-custody-red-list.sh). No program or wire change.
- v7.11 (lane addon-custody-pass; council r17 notes 4-6): `checkSaleTransaction` reads ComputeBudget values as Agave reads them (borsh, trailing bytes allowed;
  compute_budget_instruction_details.rs:60-98). A form it flags (with accounts, or longer than its fixed size) still counts, and the fee figure of the fee flag counts
  it as Agave does (unit6:Q1-Q1d; find5:F1m on the simnet; the fuzz compares the figure with the reference in such mixes). Until v7.11 such a flagged instruction was left out of the figure. ComputeBudget data that
  Agave rejects before it charges a fee (an unknown, empty, short or duplicate instruction; a heap size outside 32 KiB..256 KiB or not a multiple of 1024; a
  SetLoadedAccountsDataSizeLimit of 0: compute_budget_instruction_details.rs:105-145) is flagged as a transaction Agave does not land, with no fee figure (unit6:Q3-Q3k;
  unit6:Q4 and unit6:Q4b: the accepted edges are not flagged; find5:F1n: the simnet does not land it and the buyer's SOL balance does not change). The fuzz now checks the figure in mixes
  with a flagged form and requires that flag in each mix the reference rejects. unit6:V1 refuses a well-formed v0 message whose version byte is set to 1, and unit6:V1b judges the
  same bytes as v0. find5:F1k and find5:F1l compare the client's figure with the fee the simnet charged for ed25519 and secp256k1 precompile instructions (two signatures
  in one ed25519 instruction in find5:F1l); no simnet row sends a secp256r1 instruction (its feature srremy31J5Y25FrAApwVb9kZcfXbusYMMsvTK9aWv5q is active on mainnet), so its count rests on the Agave source (signature_details.rs:112-122) and
  the fuzz. `verifyPosition`'s "would not pay" flag names the case where R_m plus the insurance Core may front passes 2^64-1 (Core's refresh then
  fails; unit6:C16). Wording made exact (independent wording audit): the fee flag shows its arithmetic (lamports per signature x signatures +
  priority, priority = ceil(price x limit / 1e6)); the rent of the buyer's NFT ATA is paid by that instruction's funder; the commitment fields
  flagged; what `verifyPosition` checks of `sellerTok`; the `positionValue` estimate; the Close-grief fee figure; the failed-sale fee for a buyer
  fee payer (Priced sale); the cites of find6:G4, unit5 and the coverage-mirror log (re-run on the head client). The Lean edits are comments.
  No program or wire change.
- v7.12 (lane addon-custody-pass; councils r18, r19): the fuzz gains level C, a fixed enumeration of ComputeBudget inputs compared with the
  reference: each data length of each known instruction from 1 B to LMAX (v7.13: 1232 B for the sale shapes),
  each length to LMAX for the unknown discriminants 0, 5 and 255 and each discriminant 0-255 at chosen lengths; each heap value within
  1100 B of 32 KiB and of 256 KiB and each multiple of 256 to 512 KiB; loaded limits at each power of two +-1; limit, price and duplicate
  edges; each rejected form next to a long form and an account. Per input, landed or not, it checks the rejected flag, the fee figure and
  that the flag set is exact. Limit: level C covers the ComputeBudget rule; the signer, payment and ATA rules are outside it and rest on unit rows and the
  pool-based fuzz levels A and B. The mutation gate adds the r18 and r19 council mutants and generated operator mutants of the
  ComputeBudget code (cbop*; three equivalent edits are listed in make-client-mutants-custody.sh), and requires the fuzz itself to kill the
  council mutants and cbop19. The coverage-mirror log is checked in CI against the head client. Priced sale names the seller-built sale that
  fails at landing. No client, program or wire change.
- v7.13 (lane checklist-custody; add-on checklist of 21 Dec 2026, items 4 and 6): fuzz level C sweeps the ComputeBudget data lengths 1 to
  LMAX = 1232 B, the packet limit, a constant of the protocol and not a number derived from a sale shape (v7.12 took 496 B from one shape; the
  shapes with a SOL payment, no payment or a non-signing holder fit 526, 575 and 639 B). The priced sweep and the unknown discriminants use the same
  bound, and a rejected ComputeBudget instruction that carries an account is in the sets. The client mutants are generated from the source:
  `ci/gen-custody-opmutants.mjs` (the branch conditions, relational, logical and arithmetic operators, literals and `!` of the client's
  money-path functions) next to the cbop family, and `ci/gen-custody-guard-mutants.py` (the guards of the program). Plain-words known limits for users:
  `docs/custody-known-limits.md`. No client, program or wire change.
