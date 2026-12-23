#!/bin/bash
# faults.sh UPGRADE_SH : the upgrade script against a fake chain. For every fault in cutover and in rollback:
#  - whenever a vault program goes live, the vault accounts have its size (old 304, new 320)
#  - a step that says rc 0 really reached its end state; a stopped step reaches it when run again
B=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; mkdir $T/h; cp "$1" $T/h/upgrade.sh; chmod +x $T/h/upgrade.sh; chmod +x $B/bin/*
one() { # STEP KIND N
  export SIM=$T/$1-$2-$3; mkdir -p $SIM/{live,prev,buf,elf,work}; cd $SIM
  mk() { python3 -I -c "import struct,sys;b=bytearray(sys.argv[1].encode().ljust(64,b'.'));b[48:52]=struct.pack('<I',3);open(sys.argv[2],'wb').write(b)" $1 elf/$1; }
  for f in core_old core_new vault_old mig vault_new; do mk $f; done; s() { shasum -a 256 elf/$1 | cut -c1-64; }
  { printf 'oracle_amm_matcher\tAMM\t%s\t64\t%s\t64\t%s\n' $(s core_old) $(s core_old) $SIM/elf/core_old; printf 'percolator\tCID\t%s\t64\t%s\t64\t%s\n' $(s core_old) $(s core_new) $SIM/elf/core_new; printf 'vault_migrator\tVID\t%s\t64\t%s\t64\t%s\n' $(s vault_old) $(s mig) $SIM/elf/mig; printf 'percolator_vault\tVID\t%s\t64\t%s\t64\t%s\n' $(s mig) $(s vault_new) $SIM/elf/vault_new; } > plan.tsv
  cp elf/core_old live/CID; cp elf/core_old live/AMM; cp elf/vault_old live/VID; echo 304 > vsize; echo AUTHKEY > key
  export PATH=$B/bin:$PATH KEY=$SIM/key WORK=$SIM/work PLAN=$SIM/plan.tsv CLUSTER=local RPC_URL=http://127.0.0.1:9 SOLANA=$B/bin/solana WEB3=unused SERVICES_STOPPED=yes; U=$T/h/upgrade.sh; bad=""
  good() { case $1 in cutover) [ "$(head -c 9 live/VID) $(cat vsize) $(head -c 8 live/CID)" = "vault_new 320 core_new" ];; rollback) [ "$(head -c 9 live/VID) $(cat vsize) $(head -c 8 live/CID)" = "vault_old 304 core_old" ];; esac; }
  $U prepare > /dev/null 2>&1 || bad="prepare"
  [ $1 = rollback ] && { $U cutover && $U rollback-prepare; } > /dev/null 2>&1
  if [ $2 = armed ]; then echo $3 > armed; $U rollback > /dev/null 2>&1 && bad="went back although an exit is armed"; [ "$(head -c 9 live/VID) $(cat vsize)" = "vault_new 320" ] || bad="$bad; the vaults do not work any more"
  elif [ $2 = oldexit ]; then touch oldexit; $U cutover > /dev/null 2>&1 && bad="grew a vault with a running exit"; [ "$(head -c 9 live/VID) $(cat vsize)" = "vault_old 304" ] || bad="$bad; the vaults do not work any more"
  elif [ $2 = nobuffer ]; then rm -f buf/buf-percolator_vault; $U cutover > /dev/null 2>&1 && bad="went on without a buffer"; [ "$(head -c 9 live/VID) $(cat vsize)" = "vault_old 304" ] || bad="$bad; the migrator was left in place"
  elif [ $2 = foreign ]; then echo "someone else's program" > live/CID; $U $1 > /dev/null 2>&1 && bad="replaced a program that is not in the plan"; grep -q else live/CID || bad="overwrote a foreign program"
  else echo "$2 $3" > fault; $U $1 > /dev/null 2>&1; r=$?; [ $r = 0 ] && ! good $1 && bad="rc 0 but the end state is wrong"
    # a stop, then: buffers again (a used buffer is gone), and the same step again
    if [ $r != 0 ]; then rm -f fault; [ $1 = cutover ] && [ $3 -gt 4 ] && $U prepare > /dev/null 2>&1; [ $1 = rollback ] && $U rollback-prepare > /dev/null 2>&1; $U $1 > /dev/null 2>&1; good $1 || bad="$bad; does not recover on the second run"; fi; fi
  grep -qE "vault_old 320|vault_new 304" hist 2>/dev/null && bad="$bad; vault program went live over vaults of the wrong size"
  [ -z "$bad" ] && echo "PASS $1 $2 $3" || echo "FAIL $1 $2 $3: $bad"; }
( for st in cutover rollback; do one $st fail 0 & one $st foreign 0 & [ $st = rollback ] && { one $st armed 0 & one $st armed 1 & one $st armed 2 & }; [ $st = cutover ] && { one $st oldexit 0 & one $st nobuffer 0 & }; for k in fail stale; do for n in 1 2 3 4 5 8 9 12 16 24; do one $st $k $n & done; wait; done; done; wait ) | sort | tee $T/out; echo "passed $(grep -c ^PASS $T/out), failed $(grep -c ^FAIL $T/out)"; ! grep -q ^FAIL $T/out
