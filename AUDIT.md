# Auditing Percolator

Start with the three pages of part 2, then take one program or operation: its promises, then its code. Everything else
is proofs, which a reader does not have to read.

The code to read is in the folders `Impl`: which accounts an operation takes, what it reads, computes, writes and pays.
The file of the program itself holds its entries and the choice by the first data byte. Steps written for the compiler
are in files of their own (`Core/Compiled`, `Oracle/Compiled`, `QuoteStep`), with a theorem that they do what `Impl`
says. Each build checks with `#impl_check` ([`Verify/ImplCheck`](Percolator/Verify/ImplCheck)) that `Impl` contains no
step that does not show there, and that every other file of a program is one of these.

## 1. The programs

| Program | Code | Its promises |
|---|---|---|
| Core: markets, portfolios, trades | [Impl/](Percolator/Core/Impl), [entries](Percolator/Core/Program.lean) | parts 2 and 3 below |
| Matcher PropAMM | [Handlers](Percolator/PropAmm/Impl/Handlers.lean) | [PropAmm](Percolator/Matchers/Audit/PropAmm.lean); [what it can cost a maker in Core](Percolator/Matchers/Audit/PropAmmWithCore.lean); [that a trade goes through](Percolator/Matchers/Audit/PropAmmTrade.lean) |
| Matcher limit order book | [Handlers](Percolator/LimitBook/Impl/Handlers.lean) | [LimitBook](Percolator/Matchers/Audit/LimitBook.lean); [that a trade goes through](Percolator/Matchers/Audit/LimitBookTrade.lean) |
| BufferPools: pools for both buffers, cross-margin and bankruptcy | [Impl/](Percolator/BufferPools/Impl), [entries](Percolator/BufferPoolsModule.lean) | [all of them](Percolator/BufferPools/Audit/BufferPoolsAll.lean) |
| Reward auction | [Impl/](Percolator/Reward/Impl), [entries](Percolator/RewardModule.lean) | [each instruction](Percolator/Reward/Audit/InitReward.lean) and its neighbours, [History](Percolator/Reward/Audit/History.lean), [EveryBidderPaid](Percolator/Reward/Audit/EveryBidderPaid.lean), [Program](Percolator/Reward/Audit/Program.lean) |
| Governance | [Impl/](Percolator/Governance/Impl), [entries](Percolator/GovernanceModule.lean) | [the list](Percolator/Governance/Audit/Governance.lean) |
| Incentives | [Impl/](Percolator/Incentives/Impl), [entries](Percolator/IncentivesModule.lean) | [Audit/](Percolator/Incentives/Audit), one file per operation, [History](Percolator/Incentives/Audit/History.lean) |
| Oracle adapter | [Init](Percolator/Oracle/Impl/AdapterInit.lean), [Record](Percolator/Oracle/Impl/AdapterRecord.lean), [Crank](Percolator/Oracle/Impl/AdapterCrank.lean), [entries](Percolator/OracleAdapter.lean) | [Init](Percolator/Oracles/Audit/AdapterInit.lean), [Record](Percolator/Oracles/Audit/AdapterRecord.lean), [Crank](Percolator/Oracles/Audit/AdapterCrank.lean), [History](Percolator/Oracles/Audit/AdapterHistory.lean), [Price from the feed](Percolator/Oracles/Audit/PriceFromTheFeed.lean) |
| EWMA oracle | [Init](Percolator/Oracle/Impl/EwmaInit.lean), [Crank](Percolator/Oracle/Impl/Ewma.lean), [entries](Percolator/EwmaOracle.lean) | [Init](Percolator/Oracles/Audit/EwmaInit.lean), [Crank](Percolator/Oracles/Audit/EwmaCrank.lean), [History](Percolator/Oracles/Audit/EwmaOracle.lean) |

For all of them but the two test programs: no instruction's checks read past the end of an account
([ChecksInside](Percolator/Audit/ChecksInside.lean)).

**Can a keeper cheat me?** A keeper is anybody who sends a call that you do not sign:
[Keepers](Percolator/Audit/Keepers.lean) says what such a caller can and cannot choose.

A matcher is a program that a portfolio's owner may name. `TestMatcher` and `noop` are for tests and promise nothing.

## 2. What Core promises

**Open positions keep their money.** While a position is open, nobody can withdraw the money it needs: not its owner, not another trader, and not
whoever funded one of the two buffers. That money can only go through price moves, trades and fees, or when a market
ends. Not covered: the part above the maintenance margin, which price moves in another market can take, and what the
bankruptcy buffer holds beyond the share that the market's creator set, which may be 0
([NoRug](Percolator/Core/Audit/NoRug.lean)).

Each market has two buffers, and outside money can fund both:

| Buffer | What it is for |
|---|---|
| **Cross-margin buffer** | Pays gains before the losers have paid, so that a winner can use them at once, also as margin in other markets. |
| **Bankruptcy buffer** | Pays the part of a loss that a broke trader cannot pay. |

* [Headline](Percolator/Core/Audit/Headline.lean): what holds for capital, isolation, new markets and the pools.
* [Never](Percolator/Core/Audit/Never.lean): what never happens.
* [Exit](Percolator/Core/Audit/Exit.lean): nobody's money gets stuck, and everybody can take theirs out at the same time, also out of a dead market and out of a DEX whose markets are all over.
* [ClosedDex](Percolator/Core/Audit/ClosedDex.lean): who can be in a closed DEX. Op 0 makes a DEX open or closed.

## 3. Core, one operation at a time

The table of operations is [`Core/Program.lean`](Percolator/Core/Program.lean): the first data byte picks a row, any other
byte is refused. For each row read the promises, then the code.

How to read `Allowed`: it lists everything that a call must meet. Every successful call meets it. A call that meets it
succeeds; where tokens move, the token program must also accept the payment (`TokensReady`). After that, a page says
what the call does. A refused call changes nothing: the runtime ensures it, because Solana takes back everything that a
failed transaction did, apart from the fee.

<!-- guide -->
| Operation | Promises, lines | Code, lines |
|---|---|---|
| 0 set up a DEX and its vault | [InitDex](Percolator/Core/Audit/InitDex.lean) 115 | [InitDex](Percolator/Core/Impl/InitDex.lean) 80 |
| 2 create a market | [CreateMarket](Percolator/Core/Audit/CreateMarket.lean) 145 | [CreateMarket](Percolator/Core/Impl/CreateMarket.lean) 113 |
| 4 give a market its price | [Cranks](Percolator/Core/Audit/Cranks.lean) 196 | [NewPrice](Percolator/Core/Impl/NewPrice.lean) 121 |
| 5 open a portfolio | [Cranks](Percolator/Core/Audit/Cranks.lean) 196 | [NewPortfolio](Percolator/Core/Impl/NewPortfolio.lean) 54 |
| 6, 8, 24 pay in: collateral, cross-margin buffer, bankruptcy buffer | [PayIn](Percolator/Core/Audit/PayIn.lean) 127 | [Deposit](Percolator/Core/Impl/Deposit.lean) 89 |
| 7 withdraw collateral | [WithdrawCollateral](Percolator/Core/Audit/WithdrawCollateral.lean) 142 | [WithdrawCollateral](Percolator/Core/Impl/WithdrawCollateral.lean) 77 |
| 9, 25, 21 take out cross-margin buffer, bankruptcy buffer or reward | [PotPayout](Percolator/Core/Audit/PotPayout.lean) 163 | [PotPayout](Percolator/Core/Impl/PotPayout.lean) 147, [ClaimReward](Percolator/Core/Impl/ClaimReward.lean) 44 |
| 10, 12 refresh a portfolio, close broke positions | [Portfolio](Percolator/Core/Audit/Portfolio.lean) 323 | [PortfolioWalk](Percolator/Core/Impl/PortfolioWalk.lean) 211 |
| 11, 23 trade: two signers, or a matcher | [TradeOp11](Percolator/Core/Audit/TradeOp11.lean) 110, [TradeOp23](Percolator/Core/Audit/TradeOp23.lean) 200 | [Trade](Percolator/Core/Impl/Trade.lean) 139, [TradeWithMatcher](Percolator/Core/Impl/TradeWithMatcher.lean) 218 |
| 15 take a position over | [Takeover](Percolator/Core/Audit/Takeover.lean) 220 | [TakeoverProgram](Percolator/Core/Impl/TakeoverProgram.lean) 195 |
| 13 clear a dead position | [ClearPosition](Percolator/Core/Audit/ClearPosition.lean) 96 | [ClearPosition](Percolator/Core/Impl/ClearPosition.lean) 119 |
| 14 start a market's wind-down | [Cranks](Percolator/Core/Audit/Cranks.lean) 196 | [StartWindDown](Percolator/Core/Impl/StartWindDown.lean) 37 |
| 16, 17 resolve a market, claim from it | [Resolve](Percolator/Core/Audit/Resolve.lean) 118 | [Resolve](Percolator/Core/Impl/Resolve.lean) 54, [Claim](Percolator/Core/Impl/Claim.lean) 70 |
| 19 close a portfolio | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 68 | [ClosePortfolio](Percolator/Core/Impl/ClosePortfolio.lean) 70 |
| 22 name a matcher | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 68 | [SetMatcher](Percolator/Core/Impl/SetMatcher.lean) 31 |
| 26 close a market | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 68 | [CloseMarket](Percolator/Core/Impl/CloseMarket.lean) 42 |
| 27 close a portfolio that a bankruptcy emptied | [CloseThin](Percolator/Core/Audit/CloseThin.lean) 95 | [ClosePortfolio](Percolator/Core/Impl/ClosePortfolio.lean) 70 |

The three pages of part 1: [Exit](Percolator/Core/Audit/Exit.lean) 356, [Headline](Percolator/Core/Audit/Headline.lean) 524, [Never](Percolator/Core/Audit/Never.lean) 190.

Shared code: [Places](Percolator/Core/Compiled/Places.lean) 64, [Portfolio](Percolator/Core/Compiled/Portfolio.lean) 31, [Takeover](Percolator/Core/Compiled/Takeover.lean) 100, [Trade](Percolator/Core/Compiled/Trade.lean) 281, [Funding](Percolator/Core/Impl/Funding.lean) 51, [HandOn](Percolator/Core/Impl/HandOn.lean) 40, [Keys](Percolator/Core/Impl/Keys.lean) 33, [Portfolio](Percolator/Core/Impl/Portfolio.lean) 132, [Position](Percolator/Core/Impl/Position.lean) 80, [Settle](Percolator/Core/Impl/Settle.lean) 149, [Takeover](Percolator/Core/Impl/Takeover.lean) 113, [TradeBook](Percolator/Core/Impl/TradeBook.lean) 40, [TradeFill](Percolator/Core/Impl/TradeFill.lean) 174, [TradeMoney](Percolator/Core/Impl/TradeMoney.lean) 56, [TradeRecords](Percolator/Core/Impl/TradeRecords.lean) 280, [TradeSides](Percolator/Core/Impl/TradeSides.lean) 25, [TradeStep](Percolator/Core/Impl/TradeStep.lean) 34, [Program](Percolator/Core/Program.lean) 124, [Layout](Percolator/Layout.lean) 117, [MatcherRequest](Percolator/MatcherRequest.lean) 252, [Records](Percolator/Records.lean) 114.

Shared words of the promises: [Accounts](Percolator/Core/Audit/Accounts.lean) 109, [ExactCounts](Percolator/Core/Audit/ExactCounts.lean) 31, [Funding](Percolator/Core/Audit/Funding.lean) 63, [Payment](Percolator/Core/Audit/Payment.lean) 48, [Plain](Percolator/Core/Audit/Plain.lean) 35, [Positions](Percolator/Core/Audit/Positions.lean) 180, [TakeoverWords](Percolator/Core/Audit/TakeoverWords.lean) 67, [Trade](Percolator/Core/Audit/Trade.lean) 254, [TradeWords](Percolator/Core/Audit/TradeWords.lean) 190.

**In all: promises 4,165 lines, code 4,201 lines, each file counted once.**
<!-- end guide -->

## 4. What is assumed about Solana

* Lean's kernel, with the axioms `propext`, `Classical.choice`, `Quot.sound` and no others.
* [lean-svm](https://github.com/aeyakovenko/lean-svm) at the commit in `lakefile.toml`, as a model of the runtime
  ([what it does not reach](https://github.com/aeyakovenko/lean-svm/issues/197)):
  account serialization, what a transaction may commit, calls between programs, program addresses, the Clock sysvar,
  SPL Token and the System program.
* A transaction and its accounts are within Agave's limits. No account is larger than Solana allows. A vault holds fewer
  than 2^64 - 1 tokens. No program here is itself SPL Token or Token-2022, and nobody can upgrade a deployed program.
* Only the program can sign for an address that it derives: nobody has a private key for it, and no other program
  passes it on as a signer ([`OnlyItSigns`](Percolator/OnlyItSigns.lean), used by the pages of Core and Governance;
  the pages of the other programs say what they ask).
* No two rewards on the chain have the same authority address, and no reward's authority address is another one's claim
  address (either would be a SHA-256 collision). The promises about the money of one reward
  ([History](Percolator/Reward/Audit/History.lean), `OwnAuthority`) assume it.
* The address of a reward authority is not the System program's or the incinerator's, and no multisig stands at it
  (same page, `AuthorityAlone`): only its own signature could put one there.
* No two oracle adapters sign with the same address (that would be a SHA-256 collision). The promises that a market's
  price comes from its adapter only ([PriceFromTheFeed](Percolator/Oracles/Audit/PriceFromTheFeed.lean), `own`) assume it.
* A call into Percolator Core that would succeed does succeed (`CoreAnswers`). The sentences that a call works with the
  real Core assume this: a pool's withdrawal ([BufferPoolsWithdraw](Percolator/BufferPools/Audit/BufferPoolsWithdraw.lean)),
  the reward's `Collect` ([ClaimArrives](Percolator/Reward/Audit/ClaimArrives.lean)) and the cranks of both oracles
  ([adapter](Percolator/Oracles/Audit/AdapterCrank.lean), [EWMA](Percolator/Oracles/Audit/EwmaCrank.lean)).
* Only the owner of an account changes its data or takes lamports from it. So the promises of each program over a
  history assume that every other program leaves its accounts alone, also the other programs here: that BufferPools,
  Reward, Governance, Incentives, the oracles and the matchers change no account of Core is Solana's rule, not proved
  from their code. When one of them calls Core, Core's own promises say what Core does.
* The promises about a reward whose bids are in wrapped SOL assume the rent: its escrow held the rent minimum of a
  token account when the reward was set up, and that minimum did not rise above it at any later instruction
  ([History](Percolator/Reward/Audit/History.lean), `SolRent`). Else the token program counts part of the bids as rent.
* Nobody holds the key of the incinerator: it is no bidder of a reward and no receipt
  ([EveryBidderPaid](Percolator/Reward/Audit/EveryBidderPaid.lean)).
* The token program does what p-token@v1.0.0 does: it has `UnwrapLamports`, and it ignores bytes after a `Burn`'s
  amount.
* The deployed bytes are the compiled Lean program. The promises are proved about the Lean programs. The compiler
  runs its checks on each compile (`--certify`), as native code, and Lean's kernel checks nothing about that one
  program. The sizes and hashes in [programs.json](programs.json) are reproducible. There is at the moment no theorem
  here that ties a promise to the bytes: that is
  [lean-svm#173](https://github.com/aeyakovenko/lean-svm/issues/173) ([more](README.md#programs-and-bytes)). For the
  programs named under [How to check](#6-how-to-check), Lean's kernel can check that the `.so` does what its Lean entry
  does. The theorem that carries the promises over to such a `.so`, `elf_carries`, is in lean-svm and is the same for
  every program ([what it does not carry](#5-what-is-not-covered)).
* A failed transaction changes no account, except the fee that Solana takes. This is how Solana works, and the model
  defines it so (`committed`), so no program has a theorem for it. No code controls which transactions reach a block.

## 5. What is not covered

* **Reading past the end of data** (the model gives 0, Solana fails). Proved: no instruction's checks do
  ([ChecksInside](Percolator/Audit/ChecksInside.lean)). Not: address checks, loops after the checks, matcher quotes,
  calls, compiled code ([lean-svm#136](https://github.com/aeyakovenko/lean-svm/issues/136)); `TestMatcher` alone has a
  compiled certificate, for a call with at least one account and none passed twice.
* **What a certificate of the bytes does not carry.** `elf_carries` of lean-svm turns the theorem about a `.so`
  (`certify --kernel-proof`) into the same words about the bytes: calls, histories, steps, called programs. 27 sentences
  of the pages are in no such word. The nine of [ChecksInside](Percolator/Audit/ChecksInside.lean) are about the
  program's text and are not carried. 18 sentences on the pages of the oracles
  ([record](Percolator/Oracles/Audit/AdapterRecord.lean), [reading a feed](Percolator/Oracles/Audit/AdapterRead.lean),
  the cranks of the [adapter](Percolator/Oracles/Audit/AdapterCrank.lean) and the
  [EWMA](Percolator/Oracles/Audit/EwmaCrank.lean)) speak of the functions and formulas that the sentences about the entry
  name. Read them after those; the sentence about the entry is what carries to the bytes.
* **Writes to accounts of others.** Solana fails an instruction whose program changes the data of an account it does not
  own, takes lamports from one, or changes an account passed read-only. The model checks only the rules for owners and
  lengths, so there such a run can succeed ([lean-svm#267](https://github.com/aeyakovenko/lean-svm/issues/267)).
  Percolator's programs do none of this: they change owner, length and data only in accounts they have checked to own or
  have just created, and the one write to another account is the lamport credit of a close, which Solana allows. This
  was checked by reading the programs; it is not a theorem.
* **Frozen token accounts.** WARNING: whoever holds the freeze authority of the mint (Circle, for USDC) can stop all
  payments for as long as it wants. The promises that money arrives assume that the vault is not frozen now; that the
  vault covers what is owed needs no such premise. A DEX says at setup whether it takes such a mint
  ([`allowFreeze`](Percolator/Core/Audit/InitDex.lean)). A realm's vault in Governance and the escrow of a reward's bids
  are never frozen: their setup refuses a mint with a freeze authority.
* **Other tokens.** Core, BufferPools, Reward and Governance refuse Token-2022. Core also refuses wrapped SOL.
* **Honest outsiders.** Nothing promises that a price feed or a matcher's quote is good, that somebody will trade
  with you, or what a token is worth. Who sends prices to an oracle chooses which publications count ([record](Percolator/Oracles/Audit/AdapterRecord.lean), [EWMA](Percolator/Oracles/Audit/EwmaInit.lean)).
* **Which Core.** A buffer pool ([`InitPool`](Percolator/BufferPools/Audit/BufferPoolsInitPool.lean)) and a reward accept
  any program as their Core: read it in the account before you deposit or bid.
  The pool's pages take Core's acceptance of a deposit or payout as a condition. What a share is worth over time
  ([ShareValue](Percolator/BufferPools/Audit/ShareValue.lean)) is proved for pools whose Core is the real one.
* **Trades with other matchers.** That a trade goes through is not proved for another matcher than our two. For the
  book it is proved only for a call that is its own top-level instruction, and assumes that the instructions account
  says which instruction runs ([LimitBookTrade](Percolator/Matchers/Audit/LimitBookTrade.lean); our PropAMM:
  [PropAmmTrade](Percolator/Matchers/Audit/PropAmmTrade.lean)). What a successful trade does is proved for any matcher
  ([TradeOp23](Percolator/Core/Audit/TradeOp23.lean)).
* **Compute units.** The model does not count them.

## 6. How to check

From the repository root, with the toolchain in [`lean-toolchain`](lean-toolchain) and Cargo:

```bash
# every program, promise and proof, with the axiom audit
lake build --wfail Percolator
# every sentence of the pages has a proof, on the three axioms
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean
# a second, fresh kernel on the Core theorems
./scripts/check-kernel.sh
# no file left out, the lean-svm pin, the links, the list of operations in OPS.md
python3 -B scripts/check_orphans.py && python3 -B scripts/check_certified_artifacts.py --no-build-dir
python3 -B scripts/check_docs.py && python3 -B scripts/ops_table.py
# compile the programs with --certify and run the stories on LiteSVM
./scripts/build-and-test.sh
python3 -B scripts/check_certified_artifacts.py --check-build-dir build
```

The kernel check of the compiled bytes takes long and is run apart. With `./scripts/certify-programs.sh`, Lean's kernel
checks that a program's `.so` does what its Lean entry does: where the `.so` succeeds, the entry succeeds with the same
account memory and calls, and where the entry succeeds, so does the `.so`, given enough compute units (they are not
counted), on lean-svm's model of the runtime and of the programs it calls. No program has passed it on its present
bytes: PropAMM, Governance, Incentives, BufferPools, Reward, both oracles and the limit order book had passed it, but
their bytes changed with #456, #458, #459, #464, #467, #478, #485, #486, #492, #494, #497, #499 and #501; the run on the
new bytes follows. Core is open work ([lean-svm#173](https://github.com/aeyakovenko/lean-svm/issues/173)). It takes 10
to 45 minutes a program on a 64-core machine, and up to 14 GB a process.

## 7. Warnings

**A trader** should read:

* [a stranger can choose the moment a refresh or a takeover happens](Percolator/Core/Audit/Portfolio.lean) (`OnlyTheStateDecides`)
* [a market may not be able to pay its winners in full](Percolator/Core/Audit/Headline.lean) (point 4, SAFE POOLS)
* [a refresh of somebody else can end it](Percolator/Core/Audit/Portfolio.lean) (`UpToDateMeansNothingToDo`)
* [older markets are paid from your free money first, and a hedge can lose one side while your worth is positive](Percolator/Core/Audit/Portfolio.lean) (`ClosesExactlyTheBroke`)
* [a gain elsewhere protects a position only down to three fifths of its own margin](Percolator/Core/Audit/Takeover.lean) (`CanBeTaken`)
* [how old a "young" price can be](Percolator/Core/Audit/Portfolio.lean) (`ClosedAtAYoungPrice`)
* [a stranger may choose when a dead position ends](Percolator/Core/Audit/ClearPosition.lean) (`OnlyDeadOrWindingDown`)
* [credit for unpaid gains is an estimate, not a reservation](Percolator/Core/Audit/TradeWords.lean) (`credit`)
* [a second market with an old price can hold up your exit](Percolator/Core/Audit/Exit.lean) (`OthersAreYoung`)
* [what is left of cross margin](Percolator/Core/Audit/Headline.lean) ("WHAT IS LEFT" at the top)
* [a market on a token under $0.01 can be wound down, and your position then ends at $0.01](Percolator/Oracles/Audit/EwmaCrank.lean)
  (`UnderAPenny`)

**A pool investor** (cross-margin buffer or bankruptcy buffer) should read the trader's list and:

* [the price key decides the price](Percolator/Core/Audit/Cranks.lean) (`Price.new`)
* [when the cross-margin buffer is lent and when it is lost](Percolator/Core/Audit/Headline.lean) (point 4, SAFE POOLS)
* [what a market needs of its cross-margin buffer for the gains it owes cannot leave](Percolator/Core/Audit/PotPayout.lean),
  also not out of a pool, and neither can the bankruptcy buffer's share for the open positions
* [when a share loses value, and why you can be paid less than it is worth](Percolator/BufferPools/Audit/ShareValue.lean): a deposit does not stay whole

**A market creator** should read:

* [what your price key can do, and when the index runs out](Percolator/Core/Audit/Cranks.lean) (`Price.new`)
* [the program does not judge your settings](Percolator/Core/Audit/Headline.lean) ("NOT OURS"), and they never change
* [a market on a token near $0.01 is a bad idea](Percolator/Oracles/Audit/EwmaInit.lean)

**A bidder** of a reward should read [the risk of a bidder](Percolator/Reward/Audit/InitReward.lean): which Core the
reward trusts is the choice of whoever set it up, the target token's issuer can print more, and a mint that can be
frozen can stop all claims. A bid cannot be taken back, later bids lower what it gets, and a small bid can get
nothing. **A voter:** the tally of a proposal is exactly the coins of the votes cast on it, and a proposal that
failed has no stored result; it looks like one that is still open
([History](Percolator/Governance/Audit/History.lean)).
