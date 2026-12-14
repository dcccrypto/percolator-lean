# stake-buffer (L2): stake as first loss = Toly's InsuranceModule buffer pool (kind 1), unmodified

Spec: ~/orch-lab/kb/lean/specs/stake-buffer-pool.md. Pin UP-011: percolator-lean d8dee78 + lean-svm 4adb202.
There is **no on-chain program of ours** here: staking is `InsuranceModule` Deposit / RequestWithdraw / Withdraw on the pool PDA that is the
market's birth-pinned `bufferAuth`; Core does all accounting (`C+I+R+F+B=V`). This directory holds the client, the e2e and the logs;
the pure model + theorems are `../Companions/StakeBufferModel.lean`.

| path | what |
|---|---|
| client/stake.ts | thin builders over Toly's percolator-cli `insurance-module.ts` (pool PDA, InitPool, stake, request/cancel/unstake, close, `readStake` view) |
| e2e/stake-e2e.ts | the scenario (40+ assertions); `STAKE_MUTANT=wallet-auth\|no-delay` = RED variants |
| e2e/e2e-stake.sh | Toly's runbook on surfpool :19199 (own dirs), then stake-e2e.ts. `./e2e-stake.sh <label>` |
| e2e/run-all.sh | RED x2 then GREEN x2 -> logs/ |
| logs/ | e2e logs, axioms-stake.log |
| ../Companions/StakeBufferModel.lean | 7 theorems (no sorry): donation monotone, loss never helps, charge bounded, loss pro rata (+1 atom), stakers never over-paid, queued exit takes loss (x2) |

Build the model: `cd ~/leanmig/companions && lake build Companions.StakeBufferModel`.
