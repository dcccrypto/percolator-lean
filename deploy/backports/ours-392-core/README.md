# Records and bound accounts must hold lamports (our fix for upstream #392)

**Problem.** The runtime deletes an account that has no lamports when the transaction ends. The programs did not look at the lamports.
Mallory opens a position with a portfolio that holds 0 lamports. The market counts the position, but the portfolio is gone after the transaction.
Nobody can close or liquidate it, so the market can never resolve (error 118) and Bob's $1,500 gain stays unpaid. It costs Mallory 1 cent.
The same gap is in the vault share, reward, insurance, oracle adapter and oracle AMM records.

**Fix.** 13 checks in six programs, `lamports != 0`, else `AccountNotRentExempt`. Each is appended to the line that already checks the same account, so no
line numbers move.

| Program | Checked accounts |
|---|---|
| Core (`SimpleOps.lean`, `checkFreshAccount`) | new DEX, market and portfolio (Op 0, 2, 5) |
| PercolatorVault | new vault, new receipt, matcher context in SetVaultMatcher |
| RewardModule | new config, epoch, bid receipt |
| InsuranceModule | new receipt |
| OracleAdapter | new adapter, both price feeds |
| OracleAmmMatcher | new context, curve |

| | old | bytes | new | bytes |
|---|---|---|---|---|
| percolator.so | 4458ccbe3888d4b69f3735aa85ff8b90bd0f18ec7c37a161d80bf17cde29d52b | 114,360 | fd9db8c63d8214c68efbeb9ab075af6703a406ba996c17badff74a5b386b9516 | 114,528 |
| percolator_vault.so | 593c60c71659f3d562efa83f6765a81bb02de784a616705c823cc99bdb4d1066 | 63,288 | 84040ad304aa09b585628d507ac0ec3d2c738322bc623a08c9c3c3589cf0fd00 | 63,456 |
| insurance_module.so | 6602dad35552568a7d97a3d61a654cad4724868d32cfb650bab12ac0fd111164 | 28,056 | 44cb24e7cdbf745e4bbe122c37ececf4c3fe41ad632b106c4b6af5bb799750b9 | 28,112 |
| reward_module.so | 3ca1aa91110c7b2dd7bbaa2d0a4308213eeb59b08ce7e378085be9f376612ce8 | 38,280 | 02d536f010946e5459e013f019c017ce9d6feeedc5c049d375aa5068fee8ddb2 | 38,448 |
| oracle_adapter.so | daac91eae75ce92fdea51629606a34dac809e15f6640ba1c58ce352b49d8bbba | 25,448 | 1ac67453658119133ef393e7c177f49a6b195662b1895fb96c1993a0478f90b8 | 25,632 |
| oracle_amm_matcher.so | 763e3465f58fa70bfe94f40ab688420fdfd240a9e89bbb52ea3fa634757990bc | 35,472 | 406f95eeba75e8d5ec4a7a3119bb371cd283a510f203c31570a796db69e23ce6 | 35,600 |

No account layout or instruction changes. The programs can be upgraded in any order. Accounts created with the usual `createAccount` and rent are not affected.

**Tests** (`svm-runner/src/unfunded_tests.rs`, `verify.sh`). All 7 fail on the old files and pass on the new ones. `a_vanishing_portfolio_cannot_block_an_honest_winner`
is the story above. The others send each account without lamports (refused, no account changes) and then funded (accepted).

    deploy/backports/ours-392-core/verify.sh /path/to/clone

rebuilds both sets of six programs from source, checks the twelve hashes, checks that the two patches are the whole source change, and runs the tests on both sets.

**Proofs** (`proofs.patch`). The proofs read the added check, and the example accounts now hold a lamport. Four theorems that say a market or a
portfolio can be created (`op2_initMarket_constructive`, `op2_createMarket_front_constructive`, `dex_to_windDown_reachable`,
`op5_initPortfolio_constructive`) now ask for a funded account: without
lamports the statement is false.

**Known limits**
- The check is `lamports != 0`, not the rent minimum. The runtime itself refuses a new account between 1 lamport and the minimum.
- SetVaultMatcher's check of the matcher context has no test: LiteSVM drops a 0-lamport account before the instruction runs. It is checked by reading the code.
- Two places still take an address without looking at its account: Core Op 22 (the matcher context a portfolio owner binds) and `lpPfl` in
  InitOracleAmm. The owner can only bind an account that is not there and then has no matcher; no harm to others was found.
- The add-on programs get the same checks in their own pull request (#59).
- Portfolios that already vanished on a running deployment are not repaired. A new deployment starts without them.
