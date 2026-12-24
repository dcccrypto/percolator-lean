# Devnet track upgrade: what to run

All programs keep their ids. The 10 vault accounts grow from 304 to 320 bytes in place. No other account changes size.
EarnTranche is NOT in this upgrade. It stays what it is and takes no new money ("Earn" below).
Do not start before "Ready when" is all true.

## Ready when
- [ ] a full rehearsal of THIS plan and THIS script passed on a local copy of devnet (cutover, verify, rollback, verify-old, cutover again), after the last change to either
- [ ] `plan.tsv` was made from the final certified ELFs, and RESULT.md lists the same hashes. The copy in git has no file paths and is for reading only. Make a runnable one with
      `python3 make-plan.py <stack manifest> <dir with today's devnet ELFs> <dir with the new ELFs> <vault_grow.so> plan.tsv`
- [ ] a fresh snapshot was taken today and both replays (`devnet_replay`, `exit_replay`) passed on it with the ELFs of the plan; its vaults are the ones in `vaults.txt`
- [ ] proofs are green in CI for the track commit named in RESULT.md
- [ ] the lite councils named in RESULT.md passed
- [ ] indexer: the service runs `1b8283aa` or later (#587 to #589; it reads the relay's new funding unit from the slot in the manifest). The live devnet service keeps its own SQLite file and needs no migration. Only a deployment on Postgres needs `supabase/migrations/20261223000000_lean_events_repin_kinds.sql` first (two more event kinds, safe to run twice)
- [ ] keeper, indexer, SDK and app changes are deployed on devnet, still with `coreRules` = `leg-v1`. They work with the old and the new programs.
- [ ] the app has #4122 (Earn deposits closed on the upgraded programs) and #4123 (funding figures in the new unit)
- [ ] every open market can take its next price step: `python3 mark-floor.py <the snapshot of today>` prints none in the refused band (the new oracle adapter and FeedRelay refuse a step for a mark just below one full step, 104). It also lists markets with funding and a side that a bankruptcy has reduced: crank those every 30 slots or more, not every slot, or the payer pays more than the cap
- [ ] the FeedRelay state test (`relay_upgrade_rollback`: relay accounts of the old program used by the new one, back, and forward again) passed on the relay of the plan
- [ ] the list of who holds Earn shares or tickets, and in which tranche, was taken today and is in RESULT.md. Every wallet in it is one of our own test wallets, or its owner was told to withdraw and had the time to do it. Our own wallets were throwaway keys, so what they hold stays at risk ("Earn" below)

## Which program set
`plan.tsv`: upstream `7c96c4eb` without #342 and with our funding fixes (#406, #405, #412), Core source `b59cff02` (`release-src/track-7c96c4eb-412`). The fixes change the unit of funding in Core, the oracle adapter and the FeedRelay together. While Core is new and the adapter or the FeedRelay is still old, cranks land and marks move, but almost no funding is charged (1/10,000 of it). The other way round, old Core with a new adapter or FeedRelay, every crank with funding is refused (104) and those markets go stale. So they are three rows in a row in the plan, Core first, and the rollback runs the plan backwards. A market that gets no crank for `maxStaleness` slots can be wound down by anybody: 1,500 slots (10 minutes) on most open markets, 600 (4 minutes) on `DRRvC5`. The whole cutover took 2 minutes in the rehearsal, with all services stopped, so start the pushers again as soon as `verify` is through. Never put the old Core back alone: use `rollback`.

## Earn
Devnet keeps EarnTranche `1798d50e`. Withdrawals run on the new programs as before (115 instructions of real accounts, no difference), new tranches cannot be made (the vault has another size). It is NOT safe there: once a withdrawal batch is ripe anybody can end it at the vault and send its money to an account of the tranche that is not the one Earn pays from. If nobody brings the money over within the tranche's own waiting time (12 to 60 slots here, seconds), the same stranger can close the tickets for nothing. So:
- the app takes no deposits (#4122) and tells holders to collect at once,
- nobody does this for the holders: the keeper's payout job (percolator-oracle-keeper#584) is parked until there is a new Earn. By hand, for a batch that was ended but not yet closed: Sweep (op 10) from the account that got the money, then the app's collect button,
- the program itself still accepts a deposit into an old tranche from somebody who builds the transaction by hand.
So holders have to withdraw before the cutover; what is left is at risk. On 24 Dec that was only our own throwaway wallets. A new Earn waits for the vault change upstream (#388). Test money only; nothing of this is on mainnet.

## Run
```
cd /Users/khubair/leanmig/lanes/repin-latest-1223/upgrade
export KEY=<devnet authority keypair file> WORK=$PWD/run-devnet
./upgrade.sh check          # read-only
./upgrade.sh prepare        # writes all buffers, and the buffers for the vault's way back; live programs keep running; can be repeated after a stop
```
Stop keeper, both pushers and the soak bot (`launchctl bootout gui/$UID/com.percolator.lean-{keeper,pusher,pusher-b,soakbot}-devnet`). If a second keeper for user-token markets runs by then (`launchctl list | grep lean-`), stop it too; it reads the same stack manifest. Then:
```
SERVICES_STOPPED=yes ./upgrade.sh cutover   # users see errors on vault calls between the two vault steps
./upgrade.sh verify
```
Then switch the services over:
```
M=~/leanmig/svc/lean-devnet/stack-manifest.public.json; cp $M $M.pre-track
SLOT=$(~/leanmig/tools/agave-4.4.2-dl/solana-release/bin/solana --config /dev/null program show 4DYXnrWiFhCf6Xj85yf94HHXZMc5TxEFbdvGJLLnrtfH -u devnet | awk '/Last Deployed In Slot/{print $5}')   # from here on the FeedRelay counts funding in Core's unit; the indexer needs it
python3 flip-manifest.py $M.pre-track plan.tsv b59cff0 b235c69 portfolio-v1 $M $SLOT   # checks every id and old hash first
```
Set `NEXT_PUBLIC_LEAN_CORE_RULES=portfolio-v1` for the app preview and leave `NEXT_PUBLIC_LEAN_EARN_RULES` unset, which closes Earn deposits (if the deployment manifest the app reads has a `coreRules` key, change it in the same step: the app stops when the two differ), start the services again, and watch keeper health for 15 minutes.

Only now, with the services running:
```
./upgrade.sh rollback-prepare   # not when it is needed: a later rollback then takes one step
```
It writes about 670 KB of buffers through the shared RPC. At the speed measured on 24 Dec (about 150 bytes a second, next to the running services) that is more than an hour; `prepare` writes as much. Before the services are up nobody cranks, and after 4 to 10 minutes anybody could wind markets down.

Tell the follow job what devnet runs now:
```
mkdir -p ~/leanmig/follow-toly/deployed && cp ../rehearsal/elfs-412k/*.so ~/leanmig/follow-toly/deployed/   # the directory plan.tsv was made from
```

## Stop and go back
A stopped step can be run again; it continues. You can also turn round at any point, from a cutover to a rollback or back. Stop a step with Ctrl-C or `kill <pid>`; what it leaves behind sends nothing more once the next step runs. It first finds out what became of the last transaction, which can take up to two minutes. To go back to the old programs:

```
./upgrade.sh rollback-prepare
SERVICES_STOPPED=yes ./upgrade.sh rollback
./upgrade.sh verify-old
```
Then `cp $M.pre-track $M`, app preview back to `leg-v1` (this opens Earn deposits again), start the services, and move `~/leanmig/follow-toly/deployed` away if you made it. 

The script never uses an answer from before its own last transaction. When it cannot get a fresh one for 5 minutes it stops and changes nothing more. Run the step again.

| It says | Why | Do |
|---|---|---|
| run cutover again / run rollback again | the RPC gave no answer, or a transaction did not land | run the same step again; vault calls fail until it is through |
| the RPC failed N writes so far, still trying | the RPC returns errors | nothing: it tries for up to an hour (`BUF_MAX`), what is written stays |
| no end after 300 s, stopped: ... write-buffer | the Solana CLI hung after a lost answer | nothing: the script tries again and keeps what is written. `WRITE_MAX=600` for a slow line |
| not everything this step needs is there. Nothing was changed | a buffer is missing | run the prepare step (`prepare`, or `rollback-prepare` for the way back), then the step again |
| vault sizes are not confirmed | a vault has another length than this point needs | run the same step again. If it then asks for a buffer: its prepare step, then the step |
| a vault uses the new fields, some are ours | an AMM exit was armed on the new vault program | go forward: `prepare`, then `cutover` |
| a vault uses the new fields, 0 of ours | somebody else's vault has one | go forward, or go back with `LEAVE_USED=yes`. EVERY later step needs the same flag (`rollback-prepare`, `rollback`, `verify-old`): export it. Their vault then does not work until the next upgrade. The next `cutover` needs no flag for it: it takes their vault as it is, and their exit goes on |
| one of our vaults has an AMM exit running on the old program | the upgrade would forget it | finish or cancel that exit first. `vaults.txt` is the list of our vaults; exits of other people's vaults do not stop the upgrade |
| (at `verify`) one of our vaults has an AMM exit that the new vault program does not know | an exit from before the upgrade was not carried over | do not start the services; its owner cancels the exit and starts it again on the new program |
| the old vault program is live again, the programs before it in the plan are new | an exit was started just before vault calls stopped | `rollback-prepare`, `rollback`, finish or cancel that exit, start again with `prepare` |
| the AMM exits running on our vaults were started on the new program | a stopped rollback had left the migrator live, and an exit was armed on the new vault program | nothing: this cutover goes forward and keeps that exit |
| the old program is not saved (or the file is damaged) | a saved old ELF in `run-devnet/old` was cut short and the live program is already the new one | copy the file from the directory with today's devnet ELFs (its hash is `old_sha` in plan.tsv), then the prepare step again |
| the live program is neither ... / is none of the three this plan knows | somebody deployed another program | find out who, then make a new plan |
| another step is running | two copies of the script | wait for the first one |

## Money
The authority needs about 3 SOL free while the buffers exist. It gets the buffer rent back at cutover. About 0.2 SOL stays in the longer programs and vaults.
