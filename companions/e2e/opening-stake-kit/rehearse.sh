#!/bin/bash
# rehearse.sh OUT : put.sh, as it is, on a validator of this machine. Needs solana 4.4.2 in PATH, node, npm ci done in companions
D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; O=$(cd "$1" && pwd); export WEB3=$D/../../node_modules/@solana/web3.js SOLANA=$(command -v solana) CLUSTER=local RPC_URL=http://127.0.0.1:8899; BAD=0; N=0
umask 077; for k in up other p1 p2 p3 p4 p5; do solana-keygen new --no-bip39-passphrase --silent -o "$O/$k.json" > /dev/null; done; a() { solana-keygen pubkey "$O/$1.json"; }; export AUTH=$(a up); L="solana -u $RPC_URL --commitment confirmed"
solana-test-validator --ledger "$O/ledger" --reset --quiet --mint "$AUTH" --url https://api.devnet.solana.com --clone-feature-set > "$O/validator.out" 2>&1 & V=$!; trap 'kill $V' EXIT
for i in $(seq 90); do [ "$($L slot 2>/dev/null || echo 0)" -gt 5 ] && break; sleep 1; done; $L slot; $L transfer --from "$O/up.json" --fee-payer "$O/up.json" --allow-unfunded-recipient "$(a other)" 5 > /dev/null || exit 1
# run ID WANTED-EXIT WORDS COMMAND [VAR=...] : one call and what it has to say
run() { local id=$1 want=$2 re=$3 c=$4 s r; shift 4; s=$(env WORD=yes KEY="$O/up.json" PKEY="$O/p1.json" WORK="$O/w1" "$@" /bin/bash "${KIT:-$D}/put.sh" "$c" 2>&1); r=$?; N=$((N + 1)); if [ $r = "$want" ] && grep -qE "$re" <<< "$s"; then echo "ok   $id"; else echo "FAIL $id (exit $r, wanted $want and /$re/)"; BAD=$((BAD + 1)); fi; sed 's/^/       /' <<< "$s"; }
show() { $L program show "$(a p1)" --keypair "$O/up.json" --output json | sed -n "s/.*\"$1\": *\"\{0,1\}\([0-9A-Za-z]*\).*/\1/p"; }
is() { N=$((N + 1)); if [ -n "$2" ] && [ "$2" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: '$2', wanted '$3'"; BAD=$((BAD + 1)); fi; }
killed() { # ID WORK PKEY SECONDS : put is killed, with all that it started, in the middle of its writes
  setsid env WORD=yes KEY="$O/up.json" PKEY="$O/$3.json" WORK="$O/$2" /bin/bash "$D/put.sh" put > "$O/$1.log" 2>&1 & local p=$!; for i in $(seq 400); do [ -f "$O/$2/keys/buffer.json" ] && $L account "$(solana-keygen pubkey "$O/$2/keys/buffer.json")" > /dev/null 2>&1 && break; sleep 0.05; done; sleep "$4"; kill -9 -- -$p 2>/dev/null; echo "     $1: killed; it had said:"; sed 's/^/       /' "$O/$1.log"; }

run LOOK-EMPTY 0 'not there yet' look; run DRY-EMPTY 0 'All of it is well' dry; run NO-WORD 2 'wants WORD=yes' put WORD=; run NO-KEY 2 'names no file' put KEY=/no; run OTHER-KEY 2 'not the upgrade key' put KEY="$O/other.json"
cp -r "$D" "$O/kit2"; : > "$O/kit2/here.sh"; KIT=$O/kit2 run NOT-DEVNET 2 'this node is not devnet' look CLUSTER=devnet
 printf 'x' | dd of="$O/kit2/opening_stake.so" bs=1 seek=20000 conv=notrunc 2>/dev/null; KIT=$O/kit2 run WRONG-FILE 2 'not the certified file' put; chmod 644 "$O/p1.json"; run OPEN-KEY-FILE 2 'read by others' look; chmod 600 "$O/p1.json"
run POOR 2 'not enough SOL' put AUTH="$(a p5)" KEY="$O/p5.json" WORK="$O/w5" PKEY="$O/p2.json"
is NOTHING-WRITTEN-SO-FAR "$(ls "$O/w1/keys" | wc -l | tr -d ' ')" 0
B0=$($L balance --lamports "$AUTH" | cut -d' ' -f1)
$L transfer --from "$O/other.json" --fee-payer "$O/other.json" --allow-unfunded-recipient "$(a p1)" 0.002 > /dev/null; run SOL-SENT-BEFORE 0 'does no harm' look
killed KILLED-WHILE-WRITING w1 p1 0.3; run LOOK-AFTER-KILL 0 'buffer: (part|whole)' look; run PUT 0 'after: program .*e0e3b826.*upgrade key' put
S1=$(show lastDeploySlot); B1=$($L balance --lamports "$AUTH" | cut -d' ' -f1); echo "     it cost $((B0 - B1)) lamports here (6,960 a byte is the validator's rate at most, devnet 2,575)"
run PUT-AGAIN 0 'there already: nothing is written' put; is PUT-AGAIN.same-deploy "$(show lastDeploySlot)" "$S1"; is PUT-AGAIN.no-cost "$($L balance --lamports "$AUTH" | cut -d' ' -f1)" "$B1"
run LOOK 0 'there, sha256 e0e3b826.*' look; run RUNS 0 'it runs' look; run DRY-DONE 0 'cost: nothing more' dry; run TIDY-DONE 0 'gone already|no buffer' tidy
$L program dump "$(a p1)" "$O/dump.so" > /dev/null; is CHAIN-BYTES "$(head -c 28672 "$O/dump.so" | sha256sum | cut -c1-64)" e0e3b826ca7d9dfbcf8b0e8454d79362bc88192a68146cb3f0dfbf3f9c09f0b6; is AUTHORITY "$(show authority)" "$AUTH"
# a buffer that is given up: the SOL comes back
B2=$($L balance --lamports "$AUTH" | cut -d' ' -f1); killed KILLED-THEN-TIDY w2 p2 0.1; run TIDY 0 'buffer closed' tidy PKEY="$O/p2.json" WORK="$O/w2"; B3=$($L balance --lamports "$AUTH" | cut -d' ' -f1); is TIDY.only-fees-are-gone "$([ $((B2 - B3)) -lt 2000000 ] && echo yes)" yes; run TIDY-AGAIN 0 'no buffer of ours' tidy PKEY="$O/p2.json" WORK="$O/w2"
# killed at the deploy itself: whether it landed or not, the next call finds out and ends well
setsid env WORD=yes KEY="$O/up.json" PKEY="$O/p2.json" WORK="$O/w2" /bin/bash "$D/put.sh" put > "$O/K3.log" 2>&1 & P=$!; for i in $(seq 1200); do [ -n "$(ls "$O/w2/pending.d" 2>/dev/null)" ] && grep -q 'asked the loader' "$O/K3.log" && break; sleep 0.02; done; kill -9 -- -$P 2>/dev/null; echo "     KILLED-AT-DEPLOY, it had said:"; sed 's/^/       /' "$O/K3.log"; is KILLED-AT-DEPLOY.it-had-not-ended "$(grep -c 'put is done' "$O/K3.log")" 0
run PUT-AFTER-THAT 0 'after: program .*e0e3b826.*upgrade key' put PKEY="$O/p2.json" WORK="$O/w2"; run TIDY-AFTER-THAT 0 'gone already|no buffer' tidy PKEY="$O/p2.json" WORK="$O/w2"
# the address is taken: by another program, and by ours under another upgrade key
gzip -dc "$D/other.so.gz" > "$O/other.so"; for x in "p3 $O/other.so" "p4 $D/opening_stake.so"; do set -- $x; $L program deploy "$2" --program-id "$O/$1.json" --keypair "$O/other.json" --upgrade-authority "$O/other.json" > "$O/$1.log" 2>&1 || cat "$O/$1.log"; done
for c in look dry put; do run "UNKNOWN-BYTES-$c" 2 'UNKNOWN BYTES' $c PKEY="$O/p3.json" WORK="$O/w3"; run "OTHER-UPGRADE-KEY-$c" 2 'its upgrade key is' $c PKEY="$O/p4.json" WORK="$O/w4"; done
kill $V; sleep 2; run NODE-SILENT 2 'does not answer' look
echo "$N checks, $BAD failed"; [ $BAD = 0 ]
