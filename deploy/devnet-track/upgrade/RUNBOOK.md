# Devnet track upgrade: what to run

All programs keep their ids. The 10 vault accounts grow from 304 to 320 bytes in place. No other account changes size.
Do not start before "Ready when" is all true.

## Ready when
- [ ] `upgrade/plan.tsv` was made from the final certified ELFs (`make-plan.py`), and RESULT.md lists the same hashes
- [ ] proofs are green in CI for the track commit named in RESULT.md
- [ ] the lite councils named in RESULT.md passed
- [ ] indexer: `supabase/migrations/20261223000000_lean_events_repin_kinds.sql` applied to the devnet database (adds two event kinds, safe to run twice), then the service updated to `fd0d63f3` (#587)
- [ ] keeper, indexer, SDK and app changes are deployed on devnet, still with `coreRules` = `leg-v1`. They work with the old and the new programs.

## Run
```
cd /Users/khubair/leanmig/lanes/repin-latest-1223/upgrade
export KEY=<devnet authority keypair file> WORK=$PWD/run-devnet
./upgrade.sh check          # read-only
./upgrade.sh prepare        # writes all buffers; live programs keep running; can be repeated after a stop
```
Stop keeper, both pushers and the soak bot (`launchctl bootout gui/$UID/com.percolator.lean-{keeper,pusher,pusher-b,soakbot}-devnet`). Then:
```
SERVICES_STOPPED=yes ./upgrade.sh cutover   # users see errors on vault calls between the two vault steps
./upgrade.sh verify
```
Then switch the services over:
```
M=~/leanmig/svc/lean-devnet/stack-manifest.public.json; cp $M $M.pre-track
python3 flip-manifest.py $M.pre-track plan.tsv 424a3a0 b235c69 portfolio-v1 $M   # checks every id and old hash first
```
Set `NEXT_PUBLIC_LEAN_CORE_RULES=portfolio-v1` for the app preview, start the services again, and watch keeper health for 15 minutes.

Tell the follow job what devnet runs now:
```
mkdir -p ~/leanmig/follow-toly/deployed && cp ../rehearsal/elfs-final/*.so ~/leanmig/follow-toly/deployed/
```

## Stop and go back
A stopped step can be run again; it continues. To go back to the old programs:
```
./upgrade.sh rollback-prepare
SERVICES_STOPPED=yes ./upgrade.sh rollback
```
Then `cp $M.pre-track $M`, app preview back to `leg-v1`, start the services, and move `~/leanmig/follow-toly/deployed` away if you made it. The rollback refuses before changing anything if a vault already uses the new
fields (an AMM exit was armed on the new vault program). In that case fix forward.

## Money
The authority needs about 2.5 SOL free while the buffers exist. It gets the buffer rent back at cutover. About 0.2 SOL stays in the longer programs and vaults.
