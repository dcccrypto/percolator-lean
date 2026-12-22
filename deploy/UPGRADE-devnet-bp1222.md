# Devnet Core upgrade to 19499573 (done 22 Dec 21:18Z)

Every statement below is either a hash/id from `deploy/release.json` or a line of the run log in `deploy/devnet-upgrades/core-19499573/` (copied from `/Users/khubair/leanmig/lanes/devnet-out-1222/work/core/`). Anything not in that log is not claimed here.

## Program, hashes, authority

| | |
|---|---|
| program | percolator (Core), devnet id `ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT` |
| before | sha256 `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26`, 113664 B (Toly a653dcf program code) |
| after | sha256 `19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568`, 114000 B (a653dcf + #236/#237; pin `release-src/core-236-1222` @ `fa4e408f4`) |
| upgrade authority | `D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm` (unchanged) |
| programdata | `7v4SBkhvw7todTKBHkKDTyT6s54B24n5Fjj5Efua76dz` |
| upgrade tx | `4GU82bkL7BTP9u9X16XgjDxdNHfpERns3xEJLPyDbMqG6FPV5WmuG7v9YwaNJy25Hn8qA8BAi3t9Y9vzVFitYV9U` |

Unchanged in this set: vault `593c60c7` (Toly #194 / vault Op 9 is not included), oracle_adapter, reward_module, insurance_module, oracle_amm_matcher; account layouts (no `Layout.lean` diff).

## Script and log

Script: `deploy/devnet-upgrades/core-19499573/devnet-upgrade-5.sh` (devnet only; stops on a wrong cluster genesis, authority or hash). Log: `deploy/devnet-upgrades/core-19499573/run.log`, plus `show-before.txt`, `show-after.txt`, `upgrade.log`, `write.log`, `SHA256SUMS`. What the log shows, in order:
1. The new ELF is 114000 B with sha 19499573; the on-chain dump before is a79323f1 and was saved as the rollback bytes (`rollback-a79323f1.so`, sha256 in `SHA256SUMS`).
2. `extend by 10240 (data length 113664 -> 123904)`; the run extended by 10240.
3. The buffer write was interrupted twice (RPC error, keeper-health pause) and resumed; the finished buffer was verified: first 114000 bytes = 19499573, tail zero.
4. Upgrade sent (tx above). Post dump: first 114000 bytes sha 19499573, size 114000; `show-after.txt` reports Data Length 114000.

## Why devnet was upgraded before this PR passed

Khubair wanted devnet upgraded as soon as possible (orchestrator note, 22 Dec 18:50Z). The orchestrator ran the upgrade at 21:18Z, while this PR had green CI, the council had judged the bytes sound in round 1 (the failures were about the wording of this file), and the whole-library proof run C was still running. So this file records an upgrade that happened before the PR passed. The proof run finished green afterwards (run link below).

## After the upgrade

- New-wallet journey on an existing market, 12 of 12 steps ok: `/Users/khubair/leanmig/lanes/ui-lean-full/evidence/e2e-core-1949-existing/` (`journey.json`, `run.log`).
- Test evidence for the bytes: `deploy/backports/toly-236-237/README.md` (boring_97 family fails 103 on a79323f1 and passes on 19499573); RC v8 e2e on the exact release set 212/0 exits, 74/0 main, risk-adl 24/0 (PR description).
- Proof run C (whole library on the pin tree), all six groups green: https://github.com/dcccrypto/percolator-lean/actions/runs/51126735602

## Not in this set

- #194 / vault Op 9 (percolator-lean#44) is held and not in the set.
- The Core #336 fix `aa2a1484` is not in these bytes (Toly #366: do not deploy it).
- #265/#266 are closed upstream; their fixes are not in this set (it is a653dcf program code plus #236/#237 only).
- Mainnet is not touched and still needs its own decision.
- Rollback: the pre-upgrade bytes are saved (`rollback-a79323f1.so`, sha in `SHA256SUMS`). A rollback has not been run, so no rollback procedure is documented here.
