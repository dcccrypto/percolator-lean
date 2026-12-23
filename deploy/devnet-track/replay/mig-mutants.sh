#!/bin/bash
# mig-mutants.sh : remove one migrator guard at a time; the named replay check must fail
D=$(cd "$(dirname "$0")/.." && pwd); M=$D/rehearsal/mutants; mkdir -p $M; cd $D
R() { w/seq/harness/target/release/devnet_replay rehearsal/devnet-snap.tsv rehearsal/programs.tsv w/seq/harness/elfs rehearsal/elfs-track "$1" $(mktemp); }
m() { # NAME  EXPECTED-FAILING-CHECK  PYTHON-REPLACE-FROM  TO
  mkdir -p $M/$1; cp -R migrate/vault-grow/{Cargo.toml,Cargo.lock,src} $M/$1/; python3 - "$M/$1/src/lib.rs" "$3" "$4" <<'P' || { echo "FAIL $1: text not found"; return; }
import sys; f,a,b=sys.argv[1:]; s=open(f).read(); assert s.count(a)==1; open(f,'w').write(s.replace(a,b))
P
  migrate/vault-grow/build.sh $M/$1 > $M/$1/build.log 2>&1 || { echo "FAIL $1: does not build"; return; }
  R $M/$1/out/vault_grow.so > $M/$1/run.log 2>&1; if grep -q "^FAIL migrate: $2" $M/$1/run.log; then echo "KILLED $1 by '$2' $(shasum -a 256 $M/$1/out/vault_grow.so | cut -c1-8)"; else echo "SURVIVED $1"; grep ^FAIL $M/$1/run.log | cut -c1-120; fi; }
m signer "authority without signature" "!auth.is_signer() || " "" &
m authority "another signer" " || auth.key() != &AUTHORITY" "" &
m owner "a vault-shaped account" "!v.is_owned_by(program_id)" "false" &
m magic "a receipt is refused" " || d[..4] != MAGIC" "" &
m length "any other length" "if len != from" "if false" &
m in-use "shrink is refused once" "d[OLD..NEW].iter().any(|b| *b != 0)" "false" &
m writable "a read-only vault" "!v.is_writable()" "false" &
m op "an unknown op" "_ => return Err(ProgramError::InvalidInstructionData)," "_ => false," &
m noop "second run is a no-op" "continue; // already done" "return Err(ProgramError::Custom(9)); // already done" &
wait; echo "control: $(R migrate/vault-grow/out/vault_grow.so | grep -c '^PASS migrate') pass, $(R migrate/vault-grow/out/vault_grow.so | grep -c '^FAIL') fail"
