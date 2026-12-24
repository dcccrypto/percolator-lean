#!/bin/bash
# exit-replay.sh SNAP.tsv PROGRAMS.tsv OLD_DIR NEW_DIR OUT.log : exit replay with the program hashes in the log; fails on any difference
D=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp "$5.XXXXXX")
h() { (cd "$1" && for f in core_percolator core_percolator_vault earn_tranche buffer_tranche; do echo "#   $f $(shasum -a 256 $f.so | cut -c1-16)"; done); }
{ echo "# snapshot $1"; echo "# OLD $3"; h "$3"; echo "# NEW $4"; h "$4"; } > "$T"
"$D/w/seq/harness/target/release/exit_replay" "$1" "$2" "$3" "$4" "$D/migrate/vault-grow/out/vault_grow.so" >> "$T" 2>&1; r=$?
mv "$T" "$5"; echo "$(basename "$5") exit $r: $(tail -1 "$5")"; grep -q "differences 0$" "$5" && exit $r || exit 1
