# Devnet track upgrade: what to run

All programs keep their ids. The 10 vault accounts grow from 304 to 320 bytes in place. No other account changes size.
Do not start before "Ready when" is all true.

## Ready when
- [ ] `plan.tsv` was made from the final certified ELFs, and RESULT.md lists the same hashes. The copy in git has no file paths and is for reading only. Make a runnable one with
      `python3 make-plan.py <stack manifest> <dir with today's devnet ELFs> <dir with the new ELFs> <vault_grow.so> plan.tsv`
- [ ] a fresh snapshot was taken today and both replays (`devnet_replay`, `exit_replay`) passed on it; its vaults are the ones in `vaults.txt`
- [ ] proofs are green in CI for the track commit named in RESULT.md
- [ ] the lite councils named in RESULT.md passed
- [ ] indexer: `supabase/migrations/20261223000000_lean_events_repin_kinds.sql` applied to the devnet database (adds two event kinds, safe to run twice), then the service updated to `fd0d63f3` (#587)
- [ ] keeper, indexer, SDK and app changes are deployed on devnet, still with `coreRules` = `leg-v1`. They work with the old and the new programs.
- [ ] the keeper's Earn sweep job (#584, `LEAN_EARN=1`) is on. It protects the tranches from before the upgrade

## Which program set
`plan.tsv`: upstream `7c96c4eb` without #342, the set the councils looked at. (The reward module of `d1e5f8ae` is not needed any more: his later commits went back to the bytes we have.)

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
./upgrade.sh rollback-prepare   # now, not when it is needed: a later rollback then takes one step
```
Then switch the services over:
```
M=~/leanmig/svc/lean-devnet/stack-manifest.public.json; cp $M $M.pre-track
python3 flip-manifest.py $M.pre-track plan.tsv 424a3a0 b235c69 portfolio-v1 $M   # checks every id and old hash first
```
Set `NEXT_PUBLIC_LEAN_CORE_RULES=portfolio-v1` for the app preview (if the deployment manifest the app reads has a `coreRules` key, change it in the same step: the app stops when the two differ), start the services again, and watch keeper health for 15 minutes.

Make an Earn tranche that takes deposits. The ones from before the upgrade are closed for deposits (error 1116); their holders can still get out:
```
shasum -a 256 new-earn-tranche.mjs   # must be 242547c9733bc97bbbbcff3457cde9ba319ab8fc36ce584296cf769cf1f74222; made from the reviewed new-earn-tranche.mts by bin/bundle-tranche.sh
CLUSTER=devnet RPC_URL=http://127.0.0.1:8821/pusher MANIFEST=$M node new-earn-tranche.mjs   # needs KEY and 2 USDC of the devnet mint in its account
```
Add the `vault` it prints as a new line to `vaults.txt`: the script then treats that vault as ours.

Tell the follow job what devnet runs now:
```
mkdir -p ~/leanmig/follow-toly/deployed && cp ../rehearsal/elfs-v10/*.so ~/leanmig/follow-toly/deployed/   # the directory plan.tsv was made from
```

## Stop and go back
A stopped step can be run again; it continues. You can also turn round at any point, from a cutover to a rollback or back. Stop a step with Ctrl-C or `kill <pid>`; what it leaves behind sends nothing more once the next step runs. It first finds out what became of the last transaction, which can take up to two minutes. To go back to the old programs:

The Earn tranches made after the upgrade have no batches. Their deposits and waiting tickets survive a rollback; on the old programs an owner can cancel a ticket and gets the shares back. (tested, both classes)
```
./upgrade.sh rollback-prepare
SERVICES_STOPPED=yes ./upgrade.sh rollback
./upgrade.sh verify-old
```
Then `cp $M.pre-track $M`, app preview back to `leg-v1`, start the services, and move `~/leanmig/follow-toly/deployed` away if you made it. 

The script never uses an answer from before its own last transaction. When it cannot get a fresh one for 5 minutes it stops and changes nothing more. Run the step again.

| It says | Why | Do |
|---|---|---|
| run cutover again / run rollback again | the RPC gave no answer, or a transaction did not land | run the same step again; vault calls fail until it is through |
| the RPC failed N writes so far, still trying | the RPC returns errors | nothing: it tries for up to an hour (`BUF_MAX`), what is written stays |
| no end after 300 s, stopped: ... write-buffer | the Solana CLI hung after a lost answer | nothing: the script tries again and keeps what is written. `WRITE_MAX=600` for a slow line |
| not everything this step needs is there. Nothing was changed | a buffer is missing | run the prepare step (`prepare`, or `rollback-prepare` for the way back), then the step again |
| vault sizes are not confirmed | a vault has another length than this point needs | run the same step again. If it then asks for a buffer: its prepare step, then the step |
| a vault uses the new fields, some are ours | an AMM exit was armed on the new vault program | go forward: `prepare`, then `cutover` |
| a vault uses the new fields, 0 of ours | somebody else's vault has one | go forward, or go back with `LEAVE_USED=yes`. EVERY later step needs the same flag (`rollback-prepare`, `rollback`, `verify-old`): export it. Their vault then does not work until the next upgrade |
| one of our vaults has an AMM exit running on the old program | the upgrade would forget it | finish or cancel that exit first |
| the old vault program is live again, the programs before it in the plan are new | an exit was started just before vault calls stopped | `rollback-prepare`, `rollback`, finish or cancel that exit, start again with `prepare` |
| that exit was armed on the new program ... going on | a stopped rollback had left the migrator live, and an exit was armed on the new vault program | nothing: this cutover goes forward and keeps that exit |
| the old program is not saved (or the file is damaged) | a saved old ELF in `run-devnet/old` was cut short and the live program is already the new one | copy the file from the directory with today's devnet ELFs (its hash is `old_sha` in plan.tsv), then the prepare step again |
| the live program is neither ... | somebody deployed another program | find out who, then make a new plan |
| another step is running | two copies of the script | wait for the first one |

## Money
The authority needs about 3 SOL free while the buffers exist. It gets the buffer rent back at cutover. About 0.2 SOL stays in the longer programs and vaults.
