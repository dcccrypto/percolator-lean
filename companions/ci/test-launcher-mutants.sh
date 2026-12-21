#!/bin/bash
# Negative tests for ci/check-launcher-mutants.sh (PROD-052 item 4): each defect injected into a copy of ci/launcher-mutants.tsv must be refused;
# the unmodified table must pass. NOBUILD=1: only the table checks (the sampled rebuild is exercised by the main run).
set -uo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; fails=0
chk() { NOBUILD=1 TABLE=$1 EQUIV=${2:-ci/launcher-mutants-equivalent.tsv} ./ci/check-launcher-mutants.sh 2>&1; }
out=$(chk ci/launcher-mutants.tsv); echo "$out" | grep -q "^launcher mutants OK" && echo "passes      unmodified table" || { echo "ERROR unmodified table fails: $(echo "$out" | grep FAIL | head -2)"; fails=$((fails+1)); }
t() { # $1 name, $2 expected regex, $3 awk program applied to the data rows (stdin: table; sets $0)
  awk -F'\t' -v OFS='\t' "$3" ci/launcher-mutants.tsv > $T/t.tsv
  out=$(chk $T/t.tsv)
  if echo "$out" | grep -qE "$2"; then echo "refused     $1 [$(echo "$out" | grep -m1 -E "$2" | cut -c1-120)]"; else echo "NOT REFUSED $1"; echo "$out" | head -3; fails=$((fails+1)); fi; }
t survived        "has class 'SURVIVED'"            '/^#/{print;next} $6=="KILLED-SUITE" && !d {$6="SURVIVED"; d=1} {print}'
t no-class        "has class '-'"                   '/^#/{print;next} $6=="KILLED-SUITE" && !d {$6="-"; d=1} {print}'
t missing-row     "mutation sites differ"           '/^#/{print;next} NR==FNR+3 && 0 {next} {n++} n==5{next} {print}'
t extra-row       "mutation sites differ"           '/^#/{print;next} {print} n++==3{print "999GD","GD","fake","1","fake"}'
t moved-line      "mutation sites differ"           '/^#/{print;next} !d {$4=$4+1; d=1} {print}'
t bad-launcher    "not bound to this Companions"    '/^#launcher_lean_sha256/{$2="00"} {print}'
t bad-elf         "not bound to the head ELF"       '/^#head_elf_sha256/{$2="00"} {print}'
t suite-no-rows   "KILLED-SUITE without a suite:row" '/^#/{print;next} $6=="KILLED-SUITE" && !d {$8=""; d=1} {print}'
t suite-no-sha    "without the mutant ELF sha256"   '/^#/{print;next} $6=="KILLED-SUITE" && !d {$7="-"; d=1} {print}'
t proof-no-msg    "without the Lean/compiler message" '/^#/{print;next} $6=="KILLED-PROOF" && !d {$8=""; d=1} {print}'
t equiv-elf-wrong "EQUIVALENT-ELF but sha256"       '/^#/{print;next} $6=="KILLED-SUITE" && !d {$6="EQUIVALENT-ELF"; d=1} {print}'
echo "launcher mutant checker negative tests: $fails failures"; [ $fails = 0 ]
