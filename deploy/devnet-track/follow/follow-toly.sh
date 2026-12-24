#!/bin/bash
# follow-toly.sh [--force] : "his main moved" -> a tested devnet upgrade proposal. No model, no devnet writes, nothing posted upstream.
#  1 pins     his certified hashes at main vs the revision our devnet track is built on. Same bytes for our six programs: done, no build.
#  2 tree     worktree at his main, our patches applied ($PATCHES: #342 out, our funding fixes #406 #405 #412), strict tests written. A patch that no longer applies stops here.
#  3 elfs     certified build; his own pins must match for every program except Core and the oracle adapter, then these two are pinned
#  4 addons   our eight add-ons rebuilt and certified on that tree. EarnTranche is not rebuilt: devnet keeps the one it has, exit-only, until the vault settles upstream (#388)
#  5 tests    his LiteSVM suite, our scenario harness, the 450-seed sequence harness, ABI diff
#  6 replay   fresh devnet snapshot, before/after replay on real accounts, local upgrade + rollback rehearsal
#  7 proofs   whole library on GitHub CI (branch ci/track-proofs-SHA); the proposal carries the link
#  8 report   ~/leanmig/follow-toly/SHA/PROPOSAL.md + one inbox event for the orchestrator
# When a patch does not apply, stages 2-5 run once more on his main as it is (SHA.plain, PLAIN=1) and end in SHA.plain/REPORT.md: a look at what is coming, never a proposal.
# Each stage leaves SHA/ok.N and is skipped when it exists, so a stopped run continues where it was. A failed stage sends one attention event.
set -uo pipefail
export PATH="$HOME/orch-lab/bin:$HOME/bin:$HOME/.elan/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
D=$(cd "$(dirname "$0")/.." && pwd); B=$D/bin; O=$HOME/leanmig/follow-toly; mkdir -p "$O"
exec 9> "$O/lock${PLAIN:+.plain}"; /usr/bin/python3 -c 'import fcntl;fcntl.flock(9,fcntl.LOCK_EX|fcntl.LOCK_NB)' 2>/dev/null || { echo "another run is active"; exit 0; }
PLAIN=${PLAIN:-}; PATCHES="no342-src 406-src 405-src 412-src"; [ -z "$PLAIN" ] || PATCHES=; SET=$(cd $D/patches && for p in $PATCHES; do cat $p.patch; done | shasum -a 256 | cut -c1-12)
ADD=${ADDONS:-$D/w/track412}; EARN=$O/deployed/earn_tranche.so; [ -f "$EARN" ] || EARN=$D/rehearsal/elfs-412/earn_tranche.so
BASE=$(cat "$O/base") || { echo "no $O/base (upstream revision of the devnet track)"; exit 2; }
ev() { orch-inbox emit "$1" follow-toly "$2" "$3" > /dev/null; }
git -C $D/src/toly fetch -q origin main || { ev follow-toly-fail attention "follow-toly: fetch failed"; exit 2; }
H=$(git -C $D/src/toly rev-parse "${REV:-origin/main}^{commit}") || { echo "unknown revision ${REV:-origin/main}"; exit 2; }
# On 23 Dec 2026 he took the vault and OracleAmm out of main "until after the port" (#409). While they are missing: his newest main for every other program, the sources of these two
# (without proofs) put back only so that our add-ons compile, and the two program files we certified last ($O/keep, else the set of the first upgrade). Never mix: a kept file is named in the proposal.
KEEP=; RO=; if ! git -C $D/src/toly cat-file -e "$H:Percolator/PercolatorVault.lean" 2>/dev/null; then
  KEEP=$(git -C $D/src/toly log -1 --format=%H "$H" -- Percolator/PercolatorVault.lean); [ -n "$KEEP" ] || { ev follow-toly-fail attention "follow-toly: cannot find the commit that removed the vault"; exit 2; }; RO=--removed-ok
  KD=$O/keep; [ -d "$KD" ] || KD=$D/rehearsal/elfs-final; echo "main ${H:0:8} has no vault and OracleAmm (removed in ${KEEP:0:8}): keeping ours from $KD"; fi
S=${H:0:8}; W=$O/$S${PLAIN:+.plain}; mkdir -p "$W"; echo "$(date -u +%FT%TZ) base ${BASE:0:8} main $S" | tee -a "$O/history.log"
fail() { ev "follow-toly-$S" attention "follow-toly $S stopped at stage $1: $2 (log $W/$1.log)"; echo "FAIL $1: $2"; exit 1; }
stage() { local n=$1; shift; [ -f "$W/ok.$n" ] && return 0; echo "$(date -u +%T) $n"; "$@" > "$W/$n.log" 2>&1 || fail "$n" "$(tail -1 "$W/$n.log" | cut -c1-160)"; touch "$W/ok.$n"; }
# the issues that decide the single pre-mainnet re-pin (#384, #389), our removed feature (#380, #381) and the other money bugs
for i in 380 381 384 388 389 391 397 398 404 405 406 408 410 412; do gh issue view $i -R aeyakovenko/percolator-lean --json number,state,title -q '"#\(.number) \(.state) \(.title)"'; done > "$O/issues.new" 2>/dev/null
if [ "$(wc -l < "$O/issues.new")" -eq 14 ]; then
  [ -f "$O/issues" ] && c=$(diff "$O/issues" "$O/issues.new" | grep '^>' | cut -c3-140) && [ -n "$c" ] && ev follow-toly-issue attention "upstream issue state changed: $(echo "$c" | paste -sd';' -). When #384 and #389 are both closed: pick the pre-mainnet pin (RESULT.md, section Pre-mainnet re-pin)"
  mv "$O/issues.new" "$O/issues"; fi
python3 $B/follow-pins.py $D/src/toly $BASE $H $RO > "$W/pins.txt"; r=$?; tail -1 "$W/pins.txt"
[ $r = 2 ] && fail pins "cannot read his certified index"
[ $r = 0 ] && [ "${1:-}" != --force ] && { echo "$H" > "$O/checked"; exit 0; }
# his main moves every hour: an earlier run whose six programs are the same bytes is finished instead of starting over
ours() { grep '^DEPLOYED' "$1" | sort; }
if [ -z "$PLAIN" ] && [ ! -f "$W/ok.elfs" ] && [ "${1:-}" != --force ]; then for p in $(ls -t "$O"/*/ok.elfs 2>/dev/null); do q=${p%/ok.elfs}
  [ "$(cat "$q/patches" 2>/dev/null)" = "$SET" ] || continue   # built with other patches of ours
  [ -f "$q/pins.txt" ] && [ -n "$(ours "$W/pins.txt")" ] && [ "$(ours "$q/pins.txt")" = "$(ours "$W/pins.txt")" ] || continue
  N=$S; W=$q; S=${q##*/}; H=$(git -C $D/src/toly rev-parse "$S"); echo "same program bytes as $S: continuing that run (main is $N)"; break; done; fi
if [ -f "$W/patches" ] && [ "$(cat "$W/patches")" != "$SET" ]; then mv "$W" "$W.$(cat "$W/patches")"; mkdir -p "$W"; python3 $B/follow-pins.py $D/src/toly $BASE $H $RO > "$W/pins.txt"; fi; echo "$SET" > "$W/patches"
[ -z "$PLAIN" ] || [ ! -f "$W/REPORT.md" ] || { echo "report exists: $W/REPORT.md"; exit 0; }
[ -f "$W/PROPOSAL.md" ] && { echo "proposal exists: $W/PROPOSAL.md"; exit 0; }
T=$D/w/follow-$S${PLAIN:+p}; OPEN=$(for i in 380 381 405 406 412; do gh issue view $i -R aeyakovenko/percolator-lean --json number,state -q '"#\(.number) \(.state)"'; done | paste -sd' ' -)
tree() { set -e; [ -d "$T" ] || git -C $D/src/toly worktree add -q --detach "$T" $H; [ -d "$T/.lake" ] || { c=$(ls -dt $D/w/follow-*/.lake $D/w/coretrk*/.lake 2>/dev/null | head -1); [ -z "$c" ] || cp -Rc "$c" "$T/.lake"; }; cd "$T"; git reset -q --hard $H; for p in $PATCHES; do git apply --3way $D/patches/$p.patch || { echo "$p.patch does not apply: has he fixed it himself?"; return 1; }; done; [ -z "$KEEP" ] || git diff -R "$KEEP^" "$KEEP" -- Percolator/PercolatorVault.lean Percolator/OracleAmmMatcher.lean Percolator/Vault/Abi Percolator/Vault/Impl Percolator/Vault/Records.lean Percolator/Matchers/Abi/OracleAmmMatcher.lean Percolator/Matchers/Impl | git apply --3way; python3 $B/track-core.py "$T"; git add -A; git -c user.name=dcccrypto -c user.email=noreply@github.com commit -q --allow-empty -m "Track: upstream $S without #342, with our funding fixes"; }
elfs() { heavy run --prio 7 --name follow-elfs --mem 12 -- $B/track-build.sh "$T" elfs 5 || true; [ -f "$T/build/percolator.so" ] || { echo "programs not built: $(grep -E '^✖|^error|file:' "$D/logs/${T##*/}-elfs-lake.log" | head -4 | tr -s ' \n' ' ')"; return 1; }; [ -z "$PLAIN" ] || return 0; local x; x=$(cd "$T" && python3 -B scripts/check_certified_artifacts.py --check-build-dir build 2>&1); python3 $B/pin-two.py "$T" "$T/build/percolator.so" "$T/build/oracle_adapter.so" || return 1; (cd "$T" && python3 -B scripts/check_certified_artifacts.py --check-build-dir build) || { echo "a pin other than Core and the adapter differs"; return 1; }; git -C "$T" -c user.name=dcccrypto -c user.email=noreply@github.com commit -qam "Pin Core and the oracle adapter"; }
# plain: the add-ons, vault and matcher that devnet runs now, next to his new programs (calls between programs are what counts; the sources may not build on his tree)
plain_addons() { mkdir -p "$W/elfs"; local f n; for f in "$O"/deployed/*.so; do n=${f##*/}; cp "$f" "$W/elfs/${n#core_}" || return 1; done; cp "$T"/build/*.so "$W/elfs/"; ls "$W/elfs"; }
addons() { [ -z "$PLAIN" ] || { plain_addons; return; }; local K=$D/w/followcomp-$S${PLAIN:+p}; [ -d "$K" ] || { mkdir -p "$K/src" "$K/companions"; rsync -a --exclude node_modules --exclude .lake --exclude build --exclude e2e "$ADD/companions/" "$K/companions/"; }; ln -sfn "$T" "$K/src/percolator-lean-a653dcf"   # a private clone on his new tree
  COMP="$K" CLOG="$W" heavy run --prio 7 --name follow-addons --mem 12 -- $B/build-comp.sh certify Launcher PositionCustody FeedRelay BetaGate RiskController LongTailVault BufferTranche PushFeed | tee "$W/addons.txt"; [ "$(grep -c 'CERTIFY .* exit=0' "$W/addons.txt")" = 8 ] || { echo "not 8 of 8 add-ons certified"; return 1; }; mkdir -p "$W/elfs"; cp "$T"/build/*.so $K/companions/build/*.so "$EARN" "$W/elfs/"; [ -z "$KEEP" ] || { cp $KD/core_percolator_vault.so "$W/elfs/percolator_vault.so" && cp $KD/core_oracle_amm_matcher.so "$W/elfs/oracle_amm_matcher.so"; }; }
tests() { ADD="$ADD" $B/follow-tests.sh "$T" "$W"; }
replay() { $B/follow-replay.sh "$W"; }
proofs() { $B/follow-proofs.sh "$T" "$S"; }
# his main as it is: report what works, stop at nothing but the build
if [ -n "$PLAIN" ]; then st() { [ -f "$W/ok.$1" ] || { echo "$(date -u +%T) $1 (plain)"; ( "$1" ) > "$W/$1.log" 2>&1 && touch "$W/ok.$1"; }; [ -f "$W/ok.$1" ] && echo "- $1: ok" || echo "- $1: FAILS: $(tail -1 "$W/$1.log" | cut -c1-300)"; }
  { echo "# Upstream $S as it is, without our patches ($(cat "$W/why" 2>/dev/null))"; echo; cat "$W/pins.txt"; echo; python3 $B/record-diff.py $D/src/toly $BASE $H; echo; } > "$W/r.new"; for n in tree elfs addons tests; do st $n | tee "$W/x"; grep '^- ' "$W/x" >> "$W/r.new"; [ -f "$W/ok.$n" ] || [ $n = tests ] || break; done
  [ -f "$W/summary.txt" ] && cat "$W/summary.txt" >> "$W/r.new"; python3 $B/abi-diff.py $D/src/toly $BASE $H > "$W/abi.txt" && echo "- ABI: no change" >> "$W/r.new" || { echo "- ABI: changed"; head -60 "$W/abi.txt"; } >> "$W/r.new"
  mv "$W/r.new" "$W/REPORT.md"; ev "follow-toly-$S-plain" attention "upstream $S without our patches: $W/REPORT.md. Our patches need a port before a proposal"; echo "report $W/REPORT.md"; exit 0; fi
if [ ! -f "$W/ok.tree" ]; then echo "$(date -u +%T) tree"; if ( tree ) > "$W/tree.log" 2>&1; then touch "$W/ok.tree"; elif w=$(grep 'does not apply' "$W/tree.log"); then echo "$w"; mkdir -p "$W.plain"; echo "$w" > "$W.plain/why"
  r=$(find "$O" -maxdepth 2 -path '*.plain/REPORT.md' -mmin -1440 | head -1); [ -z "$r" ] || [ "${1:-}" = --force ] || { echo "patches do not apply; a plain report of the last 24 h exists: $r"; exit 0; }   # a full build each time: once a day is enough
  PLAIN=1 REV=$H exec "$0"; fi; fi
stage tree tree; stage elfs elfs; stage addons addons; stage tests tests; stage proofs proofs; stage replay replay
python3 $B/record-diff.py $D/src/toly $BASE $H > "$W/records.txt"; [ $? = 0 ] || fail records "$(tail -1 "$W/records.txt")"   # never propose an upgrade in place then
A=$H; [ -z "$KEEP" ] || A=$(git -C "$T" rev-parse HEAD); python3 $B/abi-diff.py $D/src/toly $BASE $A > "$W/abi.txt"; a=$?
{ echo "# Devnet upgrade proposal: upstream $S"; echo; echo "Base ${BASE:0:8}. Upstream #342 is taken out ($OPEN; for each closed one: check his fix and drop our patch in patches/: 380 and 381 are no342-src, the others have their number). EarnTranche is the one devnet has; new tranches and deposits stay closed."; echo; echo '```'; cat "$W/pins.txt"; echo '```'
  git -C $D/src/toly cat-file -e "origin/main:Percolator/PercolatorVault.lean" 2>/dev/null || { echo; echo "His main has no vault and OracleAmm at the moment (#409); the vault and the matcher in this set are the files we certified before: $(shasum -a 256 "$W"/elfs/{percolator_vault,oracle_amm_matcher}.so | cut -c1-12 | paste -sd' ' -)."; }
  echo; [ $a = 0 ] && echo "ABI: no change. In-place upgrade, clients unchanged." || { echo "ABI: CHANGED. A person must read this list before the upgrade (layouts need a migration, clients may need a release):"; echo '```'; head -60 "$W/abi.txt"; echo '```'; }
  echo; echo "Tests:"; cat "$W/summary.txt"; echo; echo "Proofs: https://github.com/dcccrypto/percolator-lean/actions?query=branch%3Aci%2Ftrack-proofs-$S (must be green)"
  echo; echo "Run: see $D/upgrade/RUNBOOK.md with PLAN=$W/plan.tsv. After the upgrade: echo $H > $O/base"; } > "$W/PROPOSAL.md"
ev "follow-toly-$S" attention "devnet upgrade proposal ready for upstream $S: $W/PROPOSAL.md"; echo "proposal $W/PROPOSAL.md"
