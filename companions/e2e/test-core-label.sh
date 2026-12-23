#!/bin/bash
# Local test (needs ~/leanmig, like the e2e harnesses): the Core-set name printed by step [1] of the companion e2e harnesses
# (e2e-launcher.sh, e2e-feedrelay.sh, e2e-betagate.sh, e2e-launcher-rc.sh, e2e-on-core.sh) and the rev that make-pins.mjs writes
# into the pins file both name the ELF set that the step [1] gate checked, whatever the caller's CORE_LABEL / PINS_REV env says.
# Each case runs the real harness under a scratch HOME (stub env.sh / e2e-setup.sh / tool files; real ~/leanmig/src and make-pins.mjs,
# wrapped so the run stops right after the gate) and a scratch output dir; nothing outside the scratch dir is written or removed.
# Usage: bash e2e/test-core-label.sh [companions dir to test, default this checkout]   exit 0 iff every case passes
set -uo pipefail
D=$(cd "${1:-$(dirname "$0")/..}" && pwd); E=$D/e2e; RH=$HOME
T=$(mktemp -d /tmp/core-label.XXXXXX); trap 'rm -rf "$T"' EXIT
FH=$T/home; mkdir -p $FH/leanmig/e2e $FH/leanmig/keys $FH/.config/solana $FH/leanmig/tools/surfpool-1.10.0 $FH/leanmig/tools/agave-4.4.2-dl/solana-release/bin $T/c/e2e/out
ln -s $RH/leanmig/src $FH/leanmig/src; echo '[]' > $FH/.config/solana/id.json
touch $FH/leanmig/tools/surfpool-1.10.0/surfpool $FH/leanmig/tools/agave-4.4.2-dl/solana-release/bin/solana $T/any.so
printf '#!/bin/bash\nexit 0\n' > $FH/leanmig/e2e/e2e-setup.sh; chmod +x $FH/leanmig/e2e/e2e-setup.sh
cat > $FH/leanmig/e2e/env.sh <<'EOF'
export SOLANA_RPC_URL=http://127.0.0.1:$RPC_PORT TSX=/usr/bin/true
export BUILD_DIR=${BUILD_DIR:-$REAL_HOME/leanmig/src/percolator-lean-d8dee78/build}
EOF
cat > $FH/leanmig/e2e/make-pins.mjs <<EOF
import { spawnSync } from "node:child_process";
const r = spawnSync(process.execPath, ["$RH/leanmig/e2e/make-pins.mjs", ...process.argv.slice(2)], { stdio: "inherit" });
console.log("STOP-AFTER-GATE rc=" + r.status); process.exit(1);
EOF
# a scratch Core checkout: six small "ELFs" and TypedCertified<Program>.lean files that certify their real sha256 / size, committed
CS=$T/core; mkdir -p $CS/build $CS/Percolator/Verify; git -C $CS init -q
for pf in percolator:Core oracle_adapter:OracleAdapter reward_module:RewardModule insurance_module:InsuranceModule oracle_amm_matcher:OracleAmmMatcher percolator_vault:PercolatorVault; do
  p=${pf%%:*}; head -c $((1000 + ${#p})) /dev/urandom > $CS/build/$p.so
  printf 'def expectedElfSize : Nat := %s\ndef expectedSha256Hex : String :=\n  "%s"\n' $(wc -c < $CS/build/$p.so) $(shasum -a 256 $CS/build/$p.so | cut -c1-64) > $CS/Percolator/Verify/TypedCertified${pf#*:}.lean
done
git -C $CS add -A; git -C $CS -c user.name=t -c user.email=t@t commit -qm core; REV=$(git -C $CS rev-parse --short=7 HEAD)

fails=0; n=0; port=27400
run() { # run <case> <expect [1] substring or REFUSE> <expect pins rev or -> <env...> -- <cmd...>
  local name=$1 want=$2 wrev=$3; shift 3; local envs=(); while [ "$1" != -- ]; do envs+=("$1"); shift; done; shift
  n=$((n+1)); port=$((port+10)); local out=$T/$name.out
  ( cd $T && env -i PATH="$PATH" HOME=$FH C=$T/c SURF_FLAGS=x RPC_PORT=$port LAUNCHER_SO=$T/any.so FEED_RELAY_SO=$T/any.so BETAGATE_SO=$T/any.so GATE_LAUNCHER_SO=$T/any.so \
      RISK_SO=$T/any.so EXPECT_RISK_SHA=0 "${envs[@]}" bash "$@" $name ) > $out 2>&1
  local line; line=$(grep -m1 '\[1\]' $out); local rev; rev=$(node -e 'try{console.log(JSON.parse(require("fs").readFileSync(process.argv[1],"utf8")).rev)}catch{console.log("-")}' $T/c/e2e/out/*$name/pins-built.json 2>/dev/null | head -1)
  local ok=1
  if [ "$want" = REFUSE ]; then [ -z "$line" ] || ok=0
  else case "$line" in *"$want"*) ;; *) ok=0;; esac; [ "$(grep -c '^  OK ' $out)" = 6 ] || ok=0; [ "$wrev" = - ] || [ "$rev" = "$wrev" ] || ok=0; fi
  if [ $ok = 1 ]; then echo "PASS $name"; else fails=$((fails+1)); echo "FAIL $name: want [1] '$want' rev '$wrev'; got [1] '${line:-<none>}' rev '${rev:-<none>}'"; sed 's/^/    | /' $out | tail -4; fi
}
# e2e-on-core.sh: the name is CORE_SRC's commit; a caller label that differs, or certified files that differ from that commit, stop the run
run oncore-rev "Toly's 6 ELFs ($REV)" $REV CORE_SRC=$CS -- $E/e2e-on-core.sh e2e-launcher.sh
run oncore-envlabel REFUSE - CORE_SRC=$CS CORE_LABEL=a653dcf -- $E/e2e-on-core.sh e2e-launcher.sh
echo '-- edit' >> $CS/Percolator/Verify/TypedCertifiedCore.lean
run oncore-dirty REFUSE - CORE_SRC=$CS -- $E/e2e-on-core.sh e2e-launcher.sh
git -C $CS checkout -q -- Percolator/Verify
# e2e-launcher-rc.sh default mix: a653dcf Core + the five d8dee78 ELFs
run rc-mix "Toly's 6 ELFs (a653dcf Core + d8dee78 five)" a653dcf+d8dee78 CORE_LABEL=bogus PINS_REV=bogus -- $E/e2e-launcher-rc.sh
# default runs (no PINS_ABI): the CLI abi.ts set, whatever the env says
for h in e2e-launcher.sh e2e-feedrelay.sh e2e-betagate.sh; do
  run default-${h%.sh} "Toly's 6 ELFs (d8dee78 + lean-svm 4adb202)" d8dee78 CORE_LABEL=bogus PINS_REV=bogus -- $E/$h
done
echo "core-label: $n cases, $fails failed ($D)"; [ $fails = 0 ]
