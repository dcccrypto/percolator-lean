# Operations

What the deployed programs run, one line per operation. The test programs are left out.

<!-- totals -->
**78 of 78 operations are done.**
0 more are declared from the input on, but in an older handler form.
0 more run a declared handler that still gets its accounts from code by hand.
<!-- end -->

## What a human has to read

Lines, with comments. **Code** is all that the deployed programs of a source folder import from this repository,
**Promises** its Audit folder. The last line counts a shared file once. A folder that still has unfinished operations
holds old and new code side by side, so it gets no number.

<!-- lines -->
| Programs | Done | Code | Promises |
|---|---:|---:|---:|
| Core | 24 of 24 | 4,201 | 4,408 |
| BufferPools | 9 of 9 | 999 | 1,199 |
| Governance | 10 of 10 | 828 | 723 |
| Incentives | 14 of 14 | 1,753 | 1,371 |
| Reward | 6 of 6 | 1,190 | 1,332 |
| OracleAdapter, EwmaOracle | 5 of 5 | 2,030 | 1,295 |
| PropAmm, LimitBook | 10 of 10 | 2,043 | 1,229 |
| **All finished** | | **11,017** | **11,557** |

For comparison, their proofs, which nobody has to read: 192,982 lines.
<!-- end lines -->

## The operations

An operation is **done** when all of this holds:

- the deployed program runs one declared handler from the input on, accounts included;
- that handler is a lean-svm `Handler`, not one of the older types that lean-svm#210 removes. The entries of `Handler`
  that add a call or create an account take a `VerifiedHandlerN`; that counts too;
- no second handler for the operation is in the program sources;
- the full build and the tests were green with it.

Columns:

- **Declared**: `yes`; `yes, loop of calls` (one declared `OfferCall`, a loop of calls with the same parts); `yes, older form` (one declared handler, but of an older type);
  `accounts by hand` (one declared handler, but code in front of it unpacks the accounts); or `no`.
- **New handler, not deployed**: where it is. `in main` means that it is in the sources beside the deployed one; any
  other entry is a branch.
- **Green**: the commit of the first green full round with the declared handler, or `not yet`.
- **Promises**: what the Audit folder of the program says about the deployed handler. `all` means: who may call it and
  when (OnlyIf), that every allowed call works (Works), and what changes (Effect). `no Works` means that the other two
  are there. This column is judged by reading. It does not say whether a sentence is strong enough.

`python3 scripts/ops_table.py` checks the list of operations, both `yes` forms in Declared and the totals against
the code; `--write` corrects them. The lines to read, here and in `AUDIT.md`, are counted again with `--lines` after each
green round and may be a little old in between. The other entries are kept by hand after each green round.

Vault (10 operations) and OracleAmm (4) come back after the port (percolator-lean#409); their sources are on the branch
`vault-oracleamm-archive`.

| Op | Name | Declared | New handler, not deployed | Green | Promises |
|---|---|---|---|---|---|
| Core 0 | InitDex | yes | - | 058f2d7b | all |
| Core 2 | CreateMarket | yes | - | 058f2d7b | all |
| Core 4 | UpdateOracle | yes | - | 058f2d7b | all |
| Core 5 | InitPortfolio | yes | - | 058f2d7b | all |
| Core 6 | DepositCollateral | yes | - | 058f2d7b | all |
| Core 7 | WithdrawCollateral | yes | - | 058f2d7b | all |
| Core 8 | DepositCrossMarginBuffer | yes | - | 058f2d7b | all |
| Core 9 | WithdrawCrossMarginBuffer | yes | - | 058f2d7b | all |
| Core 10 | RefreshLeg | yes | - | 058f2d7b | all; Works in the states of `OneOfThemWorks` |
| Core 11 | Trade | yes, loop of calls | - | 058f2d7b | all; Works for a trade that the traders can afford (`CanTrade`) |
| Core 12 | Liquidate | yes | - | 058f2d7b | all; Works in the states of `OneOfThemWorks` |
| Core 13 | ClearDeadLeg | yes | - | 058f2d7b | all |
| Core 14 | StartWindDown | yes | - | 058f2d7b | all |
| Core 15 | Takeover | yes, loop of calls | - | 058f2d7b | all |
| Core 16 | ResolveMarket | yes | - | 058f2d7b | all |
| Core 17 | ClaimResolved | yes | - | 058f2d7b | all |
| Core 19 | CloseAccount | yes | - | 058f2d7b | all |
| Core 21 | ClaimReward | yes | - | 058f2d7b | all |
| Core 22 | SetPortfolioMatcher | yes | - | 058f2d7b | all |
| Core 23 | TradeWithMatcher | yes, loop of calls | - | 058f2d7b | all; Works if the matcher answers well (`AnsweredTradesWork`) |
| Core 24 | DepositBankruptcyBuffer | yes | - | 058f2d7b | all |
| Core 25 | WithdrawBankruptcyBuffer | yes | - | 058f2d7b | all |
| Core 26 | CloseMarket | yes | - | 058f2d7b | all |
| Core 27 | CloseEmptied | yes | - | eaf0f58f | all |
| BufferPools 0 | InitPool | yes | - | 058f2d7b | all |
| BufferPools 1 | Deposit | yes | - | 058f2d7b | all |
| BufferPools 2 | Withdraw | yes | - | 058f2d7b | all |
| BufferPools 3 | CloseReceipt | yes | - | 3e858059 | all |
| BufferPools 4 | RequestWithdraw | yes | - | 058f2d7b | all |
| BufferPools 5 | CancelWithdraw | yes | - | 058f2d7b | all |
| BufferPools 6 | Forfeit | yes | - | 058f2d7b | all |
| BufferPools 7 | InitBankruptcyBufferPool | yes | - | 058f2d7b | all |
| BufferPools 8 | WithdrawBankruptcyBuffer | yes | - | 058f2d7b | all |
| Governance 0 | InitGovRealm | yes | - | 6a6eb3ff | all |
| Governance 1 | LockVoteCoins | yes | - | 56ffa7fc | all |
| Governance 2 | UnlockVoteCoins | yes | - | 56ffa7fc | all |
| Governance 3 | CreateProposal | yes | - | 56ffa7fc | all |
| Governance 4 | CastVote | yes | - | 058f2d7b | all |
| Governance 5 | FinalizeProposal | yes | - | 6a6eb3ff | all |
| Governance 6 | CloseVoteEscrow | yes | - | 6a6eb3ff | all |
| Governance 7 | CloseVoteRecord | yes | - | 058f2d7b | all |
| Governance 8 | CloseProposal | yes | - | 6a6eb3ff | all |
| Governance 9 | VetoProposal | yes | - | 6a6eb3ff | all |
| Incentives 0 | Init | yes | - | 3e858059 | all |
| Incentives 1 | OpenPool | yes | - | 3e858059 | all |
| Incentives 2 | Submit | yes | - | 3e858059 | all |
| Incentives 3 | Claim | yes | - | 3e858059 | all |
| Incentives 4 | ApplyRate | yes | - | 3e858059 | all |
| Incentives 5 | AddFirst | yes | - | 3e858059 | all |
| Incentives 6 | CloseCheckpoint | yes | - | 3e858059 | all |
| Incentives 7 | CloseApplied | yes | - | 3e858059 | all |
| Incentives 8 | VetoRate | yes | - | 3e858059 | all |
| Incentives 9 | AddTarget | yes | - | 3e858059 | all |
| Incentives 10 | VetoWeight | yes | - | 3e858059 | all |
| Incentives 11 | VetoAdd | yes | - | 3e858059 | all |
| Incentives 12 | ApplyWeight | yes | - | 3e858059 | all |
| Incentives 13 | OpenCheckpoint | yes | - | 3e858059 | all |
| Reward 0 | InitReward | yes | - | 058f2d7b | all |
| Reward 1 | StartEpoch | yes | - | 058f2d7b | all |
| Reward 2 | SubmitBid | yes | - | 058f2d7b | all |
| Reward 3 | SettleEpoch | yes | - | 058f2d7b | all |
| Reward 4 | ClaimQuote | yes | - | 058f2d7b | all |
| Reward 5 | Collect | yes | - | - | all; Works if Core accepts the call |
| OracleAdapter 0 | InitAdapter | yes | - | 058f2d7b | all |
| OracleAdapter 1 | Crank | yes | - | 058f2d7b | all; Works if Core accepts the call |
| OracleAdapter 2 | Record | yes | - | 058f2d7b | all |
| EwmaOracle 0 | Init | yes | - | 058f2d7b | all |
| EwmaOracle 1 | Crank | yes | - | 6a6eb3ff | all; Works if Core accepts the call |
| PropAmm 0 | Init | yes | - | 56ffa7fc | all |
| PropAmm 1 | Update | yes | - | 058f2d7b | all |
| PropAmm 2 | Quote | yes | - | 058f2d7b | all |
| PropAmm 3 | Note | yes | - | 208e1925 | all |
| LimitBook 0 | InitBook | yes | - | 058f2d7b | all |
| LimitBook 1 | PlaceOrder | yes | - | 058f2d7b | all |
| LimitBook 2 | Quote | yes | - | 058f2d7b | all; Works only for a book that the program made |
| LimitBook 3 | CancelOrder | yes | - | 058f2d7b | all |
| LimitBook 4 | CancelAll | yes | - | 058f2d7b | all |
| LimitBook 5 | CrankTrailing | yes | - | 058f2d7b | all |
