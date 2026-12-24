#!/bin/bash
# Pin a new build of an add-on: ./scripts/pin-elf.sh <name> <file.so> "<source>"  -> elfs/<name>.so and its row in certified.tsv
set -euo pipefail; cd "$(dirname "$0")/.."
cp "$2" "elfs/$1.so"; h=$(shasum -a 256 "$2" | cut -d' ' -f1); n=$(wc -c < "$2" | tr -d ' ')
grep -v "^$1	" certified.tsv > certified.tsv.new || true
printf '%s\t%s\t%s\tcertified\t%s\n' "$1" "$h" "$n" "$3" >> certified.tsv.new; mv certified.tsv.new certified.tsv
