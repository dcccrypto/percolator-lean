# Auditing Percolator

Start with the three pages of part 2, then take one program or operation: its promises, then its code. Everything else
is proofs, which a reader does not have to read.

## 1. The programs

| Program | Code | Its promises |
|---|---|---|
| Core: markets, portfolios, trades | [Program](Percolator/Core/Program.lean) | parts 2 and 3 below |
| Matcher PropAMM | [PropAmm](Percolator/PropAmm.lean) | [PropAmm](Percolator/Matchers/Audit/PropAmm.lean) |
| Matcher limit order book | [LimitBook](Percolator/LimitBook.lean) | [LimitBook](Percolator/Matchers/Audit/LimitBook.lean) |
| Insurance and buffer pools | [InsuranceModule](Percolator/InsuranceModule.lean) | [all of them](Percolator/Insurance/Audit/InsuranceAll.lean) |
| Reward auction | [Module](Percolator/Reward/Impl/Module.lean) | [each instruction](Percolator/Reward/Audit/InitReward.lean) and its neighbours, [History](Percolator/Reward/Audit/History.lean), [Program](Percolator/Reward/Audit/Program.lean) |
| Governance | [GovernanceModule](Percolator/GovernanceModule.lean) | [the list](Percolator/Governance/Audit/Governance.lean) |
| Incentives | [Dispatch](Percolator/Incentives/Impl/Dispatch.lean) | [Audit/](Percolator/Incentives/Audit), one file per operation, [History](Percolator/Incentives/Audit/History.lean) |
| Oracle adapter | [Adapter](Percolator/Oracle/Impl/Adapter.lean) | [Init](Percolator/Oracles/Audit/AdapterInit.lean), [Record](Percolator/Oracles/Audit/AdapterRecordProgram.lean), [Crank](Percolator/Oracles/Audit/AdapterCrankProgram.lean), [History](Percolator/Oracles/Audit/AdapterHistory.lean) |
| EWMA oracle | [EwmaOracle](Percolator/EwmaOracle.lean) | [all of them](Percolator/Oracles/Audit/EwmaOracle.lean) |

A matcher is a program that a portfolio's owner may name. `TestMatcher` and `noop` are for tests and promise nothing.

## 2. What Core promises

* [Headline](Percolator/Core/Audit/Headline.lean): what holds for capital, isolation, new markets and the pools.
* [Never](Percolator/Core/Audit/Never.lean): what never happens.
* [Exit](Percolator/Core/Audit/Exit.lean): nobody's money gets stuck.

## 3. Core, one operation at a time

The table of operations is [`Core/Program.lean`](Percolator/Core/Program.lean): the first data byte picks a row, any other
byte is refused. For each row read the promises, then the code.

<!-- guide -->
| Operation | Promises, lines | Code, lines |
|---|---|---|
| 0 set up a DEX and its vault | [InitDex](Percolator/Core/Audit/InitDex.lean) 113 | [InitDex](Percolator/Core/Impl/InitDex.lean) 95 |
| 2 create a market | [CreateMarket](Percolator/Core/Audit/CreateMarket.lean) 165 | [CreateMarket](Percolator/Core/Impl/CreateMarket.lean) 110 |
| 4 give a market its price | [Cranks](Percolator/Core/Audit/Cranks.lean) 158 | [NewPrice](Percolator/Core/Impl/NewPrice.lean) 123 |
| 5 open a portfolio | [Cranks](Percolator/Core/Audit/Cranks.lean) 158 | [NewPortfolio](Percolator/Core/Impl/NewPortfolio.lean) 54 |
| 6, 8, 24 pay in: collateral, insurance, buffer | [PayIn](Percolator/Core/Audit/PayIn.lean) 145 | [Deposit](Percolator/Core/Impl/Deposit.lean) 99 |
| 7 withdraw collateral | [WithdrawCollateral](Percolator/Core/Audit/WithdrawCollateral.lean) 149 | [WithdrawCollateral](Percolator/Core/Impl/WithdrawCollateral.lean) 70 |
| 9, 25 take out insurance or buffer | [PotPayout](Percolator/Core/Audit/PotPayout.lean) 128 | [PotPayout](Percolator/Core/Impl/PotPayout.lean) 91 |
| 10, 12 refresh a portfolio, close broke positions | [Portfolio](Percolator/Core/Audit/Portfolio.lean) 287 | [PortfolioWalk](Percolator/Core/Impl/PortfolioWalk.lean) 181, [PortfolioProgram](Percolator/Core/Impl/PortfolioProgram.lean) 12 |
| 11, 23 trade: two signers, or a matcher | [TradeOp11](Percolator/Core/Audit/TradeOp11.lean) 113, [TradeOp23](Percolator/Core/Audit/TradeOp23.lean) 202 | [Trade](Percolator/Core/Impl/Trade.lean) 138, [TradeWithMatcher](Percolator/Core/Impl/TradeWithMatcher.lean) 217 |
| 15 take a position over | [Takeover](Percolator/Core/Audit/Takeover.lean) 227 | [TakeoverProgram](Percolator/Core/Impl/TakeoverProgram.lean) 218 |
| 13 clear a position that is dead, under its floor, or in a winding-down market | [ClearPosition](Percolator/Core/Audit/ClearPosition.lean) 121 | [ClearPosition](Percolator/Core/Impl/ClearPosition.lean) 143 |
| 14 start a market's wind-down | [Cranks](Percolator/Core/Audit/Cranks.lean) 158 | [StartWindDown](Percolator/Core/Impl/StartWindDown.lean) 40 |
| 16, 17 resolve a market, claim from it | [Resolve](Percolator/Core/Audit/Resolve.lean) 132 | [Resolve](Percolator/Core/Impl/Resolve.lean) 53, [Claim](Percolator/Core/Impl/Claim.lean) 72 |
| 19 close a portfolio | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 79 | [ClosePortfolio](Percolator/Core/Impl/ClosePortfolio.lean) 52 |
| 21 claim a reward | [ClaimReward](Percolator/Core/Audit/ClaimReward.lean) 113 | [ClaimReward](Percolator/Core/Impl/ClaimReward.lean) 60 |
| 22 name a matcher | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 79 | [SetMatcher](Percolator/Core/Impl/SetMatcher.lean) 34 |
| 26 close a market | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 79 | [CloseMarket](Percolator/Core/Impl/CloseMarket.lean) 45 |

The three pages of part 1: [Exit](Percolator/Core/Audit/Exit.lean) 110, [Headline](Percolator/Core/Audit/Headline.lean) 346, [Never](Percolator/Core/Audit/Never.lean) 177.

Shared code: [HandOn](Percolator/Core/Impl/HandOn.lean) 39, [Keys](Percolator/Core/Impl/Keys.lean) 33, [Portfolio](Percolator/Core/Impl/Portfolio.lean) 144, [Position](Percolator/Core/Impl/Position.lean) 151, [Settle](Percolator/Core/Impl/Settle.lean) 138, [Takeover](Percolator/Core/Impl/Takeover.lean) 113, [TakeoverProgramPointers](Percolator/Core/Impl/TakeoverProgramPointers.lean) 147, [TradeBook](Percolator/Core/Impl/TradeBook.lean) 40, [TradeFill](Percolator/Core/Impl/TradeFill.lean) 166, [TradeMoney](Percolator/Core/Impl/TradeMoney.lean) 56, [TradeRecords](Percolator/Core/Impl/TradeRecords.lean) 266, [TradeSides](Percolator/Core/Impl/TradeSides.lean) 25, [TradeStep](Percolator/Core/Impl/TradeStep.lean) 30, [TradeWithMatcherPointers](Percolator/Core/Impl/TradeWithMatcherPointers.lean) 324, [ZeroWrites](Percolator/Core/Impl/ZeroWrites.lean) 54, [Program](Percolator/Core/Program.lean) 61, [Layout](Percolator/Layout.lean) 120, [MatcherRequest](Percolator/MatcherRequest.lean) 254, [Records](Percolator/Records.lean) 99.

Shared words of the promises: [Accounts](Percolator/Core/Audit/Accounts.lean) 108, [ExactCounts](Percolator/Core/Audit/ExactCounts.lean) 31, [Payment](Percolator/Core/Audit/Payment.lean) 48, [Plain](Percolator/Core/Audit/Plain.lean) 51, [Positions](Percolator/Core/Audit/Positions.lean) 142, [TakeoverWords](Percolator/Core/Audit/TakeoverWords.lean) 67, [Trade](Percolator/Core/Audit/Trade.lean) 258, [TradeWords](Percolator/Core/Audit/TradeWords.lean) 173.

**In all: promises 3,643 lines, code 4,167 lines, each file counted once.**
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
* No two rewards on the chain have the same authority address (that would be a SHA-256 collision). The promises about
  the money of one reward ([History](Percolator/Reward/Audit/History.lean), `OwnAuthority`) assume it.
* A call into Percolator Core that would succeed does succeed (`CoreAnswers`). The sentences that a call works with the
  real Core assume this: a pool's withdrawal ([InsuranceWithdraw](Percolator/Insurance/Audit/InsuranceWithdraw.lean)),
  the reward's `StartEpoch` ([ClaimArrives](Percolator/Reward/Audit/ClaimArrives.lean)) and the cranks of both oracles
  ([adapter](Percolator/Oracles/Audit/AdapterCrankProgram.lean), [EWMA](Percolator/Oracles/Audit/EwmaCrankProgram.lean)).
* Only the owner of an account changes its data or takes lamports from it. So the promises of each program over a
  history assume that every other program leaves its accounts alone, also the other programs here: that Insurance,
  Reward, Governance, Incentives, the oracles and the matchers change no account of Core is Solana's rule, not proved
  from their code. When one of them calls Core, Core's own promises say what Core does.
* The deployed bytes are the compiled Lean program. The build runs a validator on each compiled program; the Lean
  theorem that carries a promise over to the bytes is in `Percolator/Verify/TypedCertified*.lean`, with the pinned sizes
  and hashes in [TypedCertifiedIndex](Percolator/Verify/TypedCertifiedIndex.lean). It takes the checked program file as a
  premise: Lean does not construct it ([what exactly](README.md#certification--tcb-boundary)).
* A failed transaction changes no account, except the fee that Solana takes. This is how Solana works, and the model
  defines it so (`committed`), so no program has a theorem for it. No code controls which transactions reach a block.

## 5. What is not covered

* **Reading past the end of data.** In the model such a read gives 0; on Solana it fails
  ([lean-svm#136](https://github.com/aeyakovenko/lean-svm/issues/136)). A proof can then say something about a program
  that the real program does not do. No program that is to be deployed has a certificate of its read bounds
  (SIMD-0460). The test program `TestMatcher` has one, a first proof that the way works: it assumes a call with at
  least one account and with no account passed twice.
* **Frozen token accounts.** The promises that money arrives assume that nobody freezes a token account. A mint with a
  freeze authority, as USDC has, can. A DEX says at setup whether it takes such a mint
  ([`allowFreeze`](Percolator/Core/Audit/InitDex.lean)).
* **Other tokens.** Core, Insurance, Reward and Governance refuse Token-2022. Core also refuses wrapped SOL.
* **Honest outsiders.** Nothing promises that a price feed or a matcher's quote is good, that somebody will trade
  with you, or what a token is worth. Who sends prices to an oracle chooses which publications count ([record](Percolator/Oracles/Audit/AdapterRecord.lean), [settle](Percolator/Oracles/Audit/EwmaInit.lean)).
* **Which Core.** An insurance pool ([`InitPool`](Percolator/Insurance/Audit/InsuranceInitPool.lean)) and a reward accept
  any program as their Core: read it in the account before you deposit or bid.
  The pool's pages take Core's acceptance of a deposit or payout as a condition. What a share is worth over time
  ([ShareValue](Percolator/Insurance/Audit/ShareValue.lean)) is proved for pools whose Core is the real one.
* **Only tested.** That Core's call of the limit order book goes through
  ([lean-svm#217](https://github.com/aeyakovenko/lean-svm/issues/217)), and compute units: the model does not count them.

## 6. How to check

From the repository root, with the toolchain in [`lean-toolchain`](lean-toolchain) and Cargo:

```bash
# every program, promise and proof, with the axiom audit
lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck
# every sentence of the pages has a proof, on the three axioms
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean
# a second, fresh kernel on the Core theorems
./scripts/check-kernel.sh
# no file left out, the pins of the compiled programs, the links, the list of operations in OPS.md
python3 -B scripts/check_orphans.py && python3 -B scripts/check_certified_artifacts.py --no-build-dir
python3 -B scripts/check_docs.py && python3 -B scripts/ops_table.py
# compile the programs with --certify and run the stories on LiteSVM
./scripts/build-and-test.sh
python3 -B scripts/check_certified_artifacts.py --check-build-dir build
```

## 7. Warnings

**A trader** should read:

* [a stranger can choose the moment a refresh or a takeover happens](Percolator/Core/Audit/Portfolio.lean) (`OnlyTheStateDecides`)
* [a market may not be able to pay its winners in full](Percolator/Core/Audit/Headline.lean) (point 4, SAFE POOLS)
* [a refresh of somebody else can end it](Percolator/Core/Audit/Portfolio.lean) (`UpToDateMeansNothingToDo`)
* [older markets are paid from your free money first, and a hedge can lose one side while your worth is positive](Percolator/Core/Audit/Portfolio.lean) (`ClosesExactlyTheBroke`)
* [a gain elsewhere protects a position only down to three fifths of its own margin](Percolator/Core/Audit/Takeover.lean) (`CanBeTaken`)
* [how old a "young" price can be](Percolator/Core/Audit/Portfolio.lean) (`ClosedAtAYoungPrice`)
* [a stranger may choose when a position ends that is dead, under its floor, or in a market that winds down; its lock can then pay losses elsewhere](Percolator/Core/Audit/ClearPosition.lean) (`MayBeClosed`)
* [a position under its floor cannot be closed where that cuts a side too far; one person can make the buffer pay there](docs/closing-under-the-floor.md)
* [a position of somebody who is broke in a second market with an old price can run on until the buffer pays](docs/closing-under-the-floor.md)
* [an unpaid gain counts nothing when a position is opened, also if the market could pay it](Percolator/Core/Audit/TradeWords.lean) (`credit`)
* [a second market with an old price can hold up your exit](Percolator/Core/Audit/Exit.lean) (`OthersAreYoung`)
* [what is left of cross margin](Percolator/Core/Audit/Headline.lean) ("WHAT IS LEFT" at the top)

**A pool investor** (insurance or buffer) should read the trader's list and:

* [the price key decides the price](Percolator/Core/Audit/Cranks.lean) (`Price.new`)
* [when insurance is lent and when it is lost](Percolator/Core/Audit/Headline.lean) (point 4, SAFE POOLS)
* [when a share loses value, and why you can be paid less than it is worth](Percolator/Insurance/Audit/ShareValue.lean): a deposit does not stay whole

**A market creator** should read:

* [what your price key can do, and when the index runs out](Percolator/Core/Audit/Cranks.lean) (`Price.new`)
* [the program does not judge your settings](Percolator/Core/Audit/Headline.lean) ("NOT OURS"), and they never change

**A bidder** of a reward should read [the risk of a bidder](Percolator/Reward/Audit/InitReward.lean): which Core the
reward trusts is the choice of whoever set it up, the target token's issuer can print more, and a mint that can be
frozen can stop all claims. A bid cannot be taken back, later bids lower what it gets, and a small bid can get
nothing. **A voter:** the tally of a proposal is exactly the coins of the votes cast on it, and a proposal that
failed has no stored result; it looks like one that is still open
([History](Percolator/Governance/Audit/History.lean)).
