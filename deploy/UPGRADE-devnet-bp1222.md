# Devnet Core upgrade to 19499573 (done 22 Dec 21:18Z)

Sourcing: the hashes, lengths and the program/authority ids in the table are `deploy/release.json` or lines of the run log in `deploy/devnet-upgrades/core-19499573/` (copied from `/Users/khubair/leanmig/lanes/devnet-out-1222/work/core/`). Each other line says where it comes from: "log", "release.json", "code" (read in the repo, not run on devnet) or "record" (a message of the orchestrator or a CI run). A line with no such tag is a pointer, not a claim.

## Program, hashes, authority

| | |
|---|---|
| program | percolator (Core), devnet id `ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT` |
| before | sha256 `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26`, 113664 B (Toly a653dcf program code) |
| after | sha256 `19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568`, 114000 B (a653dcf + #236/#237; pin `release-src/core-236-1222` @ `fa4e408f4`) |
| upgrade authority | `D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm` (unchanged) |
| programdata | `7v4SBkhvw7todTKBHkKDTyT6s54B24n5Fjj5Efua76dz` |
| upgrade tx | `4GU82bkL7BTP9u9X16XgjDxdNHfpERns3xEJLPyDbMqG6FPV5WmuG7v9YwaNJy25Hn8qA8BAi3t9Y9vzVFitYV9U` |

Unchanged in this set (release.json, code): vault `593c60c7` (Toly #194 / vault Op 9 is not included), oracle_adapter, reward_module, insurance_module, oracle_amm_matcher; account layouts (code: no `Layout.lean` diff).

## Script and log

Script: `deploy/devnet-upgrades/core-19499573/devnet-upgrade-5.sh` (devnet only). Its `pre` phase stops on a wrong cluster genesis, authority or old hash (code); that is true for a full run only: `PHASES=upgrade` alone skips `pre` and the buffer check of `verify` (code, noted in the script). The copy has a placeholder for the key path; apart from that and two NOTE lines it is the script that ran (sha256 of the original in `SHA256SUMS`). Log: `deploy/devnet-upgrades/core-19499573/run.log`, plus `show-before.txt`, `show-after.txt`, `upgrade.log`, `write.log`, `SHA256SUMS`. What the log shows, in order:
1. The new ELF is 114000 B with sha 19499573; the on-chain dump before is a79323f1 and was saved as the rollback bytes (`rollback-a79323f1.so`, sha256 in `SHA256SUMS`).
2. `extend by 10240 (data length 113664 -> 123904)`; the run extended by 10240.
3. The buffer write was interrupted twice (RPC error, keeper-health pause) and resumed; the finished buffer was verified: first 114000 bytes = 19499573, tail zero.
4. Upgrade sent (tx above). Post dump: first 114000 bytes sha 19499573, size 114000; `show-after.txt` reports Data Length 114000.

## Why devnet was upgraded before this PR passed

Record, not log. The orchestrator decided to upgrade devnet at 21:18Z because Khubair wanted devnet out as soon as possible (orchestrator note, 22 Dec 18:50Z; decision referenced as OPS-021 in the orchestrator note of 23 Dec 00:15Z, not independently checked). At that time the PR was not accepted: council round 1 had returned FAIL 6.5 (UPGRADE wording and the then-unfinished whole-library proof run C), and round 2 had returned FAIL 6.4 at 19:53Z (UPGRADE loader and rollback statements, and the run C gate); the proof run C finished green only afterwards (link below). CI on the PR was green. So this file records an upgrade that happened after r1 and r2 had failed, on the orchestrator's decision, before any council passed #47.

## After the upgrade

- Record: new-wallet journey on an existing market, 12 of 12 steps ok, after the upgrade: `/Users/khubair/leanmig/lanes/ui-lean-full/evidence/e2e-core-1949-existing/` (`journey.json`, `run.log`).
- Record (CI and lane evidence, not devnet): boring_97 family fails 103 on a79323f1 and passes on 19499573 (`deploy/backports/toly-236-237/README.md`, CI run 51194466078); RC v8 e2e on the exact release set 212/0 exits, 74/0 main, risk-adl 24/0 (PR description, `/Users/khubair/leanmig/lanes/backport-land-1222/evidence-47/rc-exact/`).
- Record: proof run C (whole library on the pin tree), all six groups green: https://github.com/dcccrypto/percolator-lean/actions/runs/51126735602

## Not in this set

- Record: #194 / vault Op 9 (percolator-lean#44) is held and not in the set.
- Record: the Core #336 fix `aa2a1484` is not in these bytes (Toly #366: do not deploy it); ancestry check `/Users/khubair/leanmig/lanes/backport-land-1222/evidence-47/aa2a1484-check.txt`.
- Record: #265/#266 are closed upstream; their fixes are not in this set (code: the set is a653dcf program code plus #236/#237 only).
- Mainnet is not touched and needs its own decision.
- Log: the pre-upgrade bytes are saved (`rollback-a79323f1.so`, sha in `SHA256SUMS`). No rollback has been run, so no rollback procedure is documented here.
