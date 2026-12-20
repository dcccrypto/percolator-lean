#!/bin/bash
# Launcher single-source check (lane lean-launcher-fix16, council lean-launcher-r16 G7). One canonical statement per guarantee:
# the spec (Companions/Launcher.lean theorem statements and header). Every other copy is a pointer or deleted. This script greps the files of
# SCOPE below in the working tree (git grep --no-index; not only the files a council quoted) for the words each guarantee is stated with, prints every hit, and fails on a hit in a
# file that is not on that guarantee's allowed list (a file whose line is the DEFINITION or a TEST of the rule, not a restatement).
# Scope: the Launcher component and every file that restates or consumes its guarantees (the Launcher and BufferTranche / BetaGate Lean
# files, the launcher / btranche / betagate clients, the launcher-*, btranche-* and betagate e2e suites and their checkers, docs/btranche-design.md, beta-gate/README.md, ci).
# FeedRelay, LTV, Risk, Custody and EarnTranche have their own single-source gates and are not searched here.
# Excluded from the search: generated copies (Companions/Variants, client/launcher_mut_*, e2e/*-cm-*), frozen reviewed clients
# (e2e/legacy, beta-gate/base), run output (e2e/out, logs), and ci/*.tsv (generated from the source by ci/launcher_claims.py; its `check` refuses a difference).
# Policy: an e2e row narrative (what a row feeds and what it expects, with its numbers) is the test and stays; a sentence that states the RULE
# (with or without a number) does not. Printed detail strings of rows (check( ... `${...}`) are row data and are not matched by G2b.
# The check is lexical: a restatement in other words passes it. It lowers the chance of a missed copy; it does not judge meaning.
cd "${SINGLE_SOURCE_ROOT:-$(dirname "$0")/..}"
SCOPE=('Companions/Launcher.lean' 'Companions/BufferTranche.lean' 'Companions/BetaGate.lean' 'client/launcher.ts' 'client/btranche.ts' 'client/betagate.ts'
       'e2e/launcher-*' 'e2e/btranche-*' 'e2e/betagate-*' 'e2e/check-*' 'docs/btranche-design.md' 'beta-gate/README.md' 'ci/')
EX=(':!Companions/Variants' ':!client/launcher_mut_*' ':!e2e/*-cm-*' ':!e2e/legacy' ':!beta-gate/base' ':!e2e/out' ':!logs' ':!ci/*.tsv' ':!make-variants-*' ':!make-client-mutants-*' ':!ci/check-launcher-single-source.sh' ':!ci/test-launcher-single-source.sh')
rc=0
# g NAME 'ALLOWED-FILE-REGEX' 'PATTERN' ['DROP-LINE-REGEX']   (DROP: lines that are row data, i.e. a check( call or a printed detail string)
g() {
  local name=$1 allow=$2 pat=$3 drop=${4:-NEVER-MATCHES-ANY-LINE} hits bad
  hits=$(git grep --no-index -nIiE "$pat" -- "${SCOPE[@]}" "${EX[@]}" | grep -vE "$drop" | cut -c1-200)
  echo "== $name   [allowed in: $allow]"; echo "$hits" | sed '/^$/d' | sed 's/^/   /'
  bad=$(echo "$hits" | sed '/^$/d' | grep -vE "^($allow):" || true)
  echo "   hits: $(echo "$hits" | sed '/^$/d' | wc -l | tr -d ' '), outside the allowed files: $(echo "$bad" | sed '/^$/d' | wc -l | tr -d ' ')"
  [ -n "$bad" ] && { echo "$bad" | sed 's/^/   NOT ALLOWED: /'; rc=1; }
}
# 1 identity rule (instance, not address): the spec states it; BT design 8.1 is BufferTranche's own statement of what InitTranche binds
g "G1 identity rule restated" 'Companions/Launcher\.lean|Companions/BufferTranche\.lean|docs/btranche-design\.md' \
  'market instance|re-?created market|granted to|closed or re-assigned|identity unknown|not the market the (label|tranche)|label never outlives|still the market'
# 2 age limits of Op 9 / the mark: numbers and names live in Launcher.lean (unverifyAgeLimitU, markAgeLimitU) and the client functions that compute them
g "G2 Op 9 age limit stated as a number or sentence" 'Companions/Launcher\.lean|client/launcher\.ts|ci/test-launcher-claims\.sh' \
  'age limit [0-9]|age limit (is|of|=)|2 x 150|x 150 slots|CANON_GRACE_SLOTS *=|316 slots|841 slots|563 slots'
g "G2b Op 9 / mark-age rule sentences with a number" 'Companions/Launcher\.lean|ci/test-launcher-single-source\.sh' \
  'older than 150|> ?150 slots|holdDt \+ 31[0-9]|CANON_MAX_MARK_AGE \(|keeps (through|the label until)|refuses maxStaleness|maxStaleness [<>] ?31[0-9]|below 316|2 x maxFeedAge|2 x 60 s' \
  'check\(|`[^`]*\$\{|^[^:]+:[0-9]+:[[:space:]]*[+]'
# 3 advice / chain-outcome words in client prose (the client says what it observed)
g "G3 advice or chain-outcome words" 'ci/launcher_claims\.py|ci/test-launcher-claims\.sh|ci/check-launcher-single-source\.sh' \
  'send (un|Un)verify|unverified in effect|in effect \(send'
# 4 legacy bump-0 record: the outcome (f12:X1) is stated in the client doc for marketIdentity and the row itself
g "G4 legacy bump-0 record" 'client/launcher\.ts|e2e/launcher-findings12-e2e\.ts|e2e/launcher-client12-unit\.ts|e2e/launcher-client16-unit\.ts|e2e/launcher-relay-e2e\.fr[56]\.ts|e2e/check-mutants-r1[0-9]\.py|ci/launcher-claims\.tsv' \
  'legacy.{0,40}(bump|record)|byte 7|byte is 0|oracleBump byte|bump-0'
# 5 evidence / coverage sentences about runs and mutants
g "G5 evidence or coverage sentence" 'Companions/Launcher\.lean|ci/launcher_claims\.py|ci/check-launcher-client-mutants\.sh|ci/check-launcher-single-source\.sh' \
  'runs in e2e|no mutant|no e2e row|runs on the pinned ELF|summari[sz]ed in'
# 6 MODEL-LEVEL rule
g "G6 MODEL-LEVEL rule" 'Companions/Launcher\.lean|ci/launcher_claims\.py' 'no handler reaches|names no function that a handler'
echo "launcher single-source: $([ $rc = 0 ] && echo OK || echo FAIL)"; exit $rc
