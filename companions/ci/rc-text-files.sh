#!/bin/bash
# Shared file list for the RC text checks (check-single-source.sh, check-exit-absolutes.sh): every tracked RC text file.
# Run from companions/. Prints one path per line. logs/ and claims tables are INCLUDED when they are RC's (name has risk / rc), r15 #2:
# a claims table that restates the guarantee must not escape the single-source check by living under logs/.
# Not scanned: e2e/out (run output), .orch*, FeedRelay's own claim checker/lock files (ci/check-funding-claims.py, ci/test-funding-claims.py,
# ci/feedrelay-prose.tsv: they quote FeedRelay theorem premises, not the RC window), and Companions/Variants/ for the absolutes check only (test-only mutant copies of
# RiskController.lean that CI regenerates from it; see check-exit-absolutes.sh).
git ls-files | grep -v -E '^(e2e/out/|\.orch|ci/(check|test)-funding-claims\.py$|ci/feedrelay-prose\.tsv$)' | grep -E '^(Companions/(RiskController|Variants/Rc)|client/risk|e2e/(v8/|risk-|e2e-risk)|ci/|build-risk|make-variants-risk|tests/risk|beta-gate/README|docs/|README|logs/[^/]*(risk|(^|[-_/])rc[-_.0-9]|claims)[^/]*$|[^/]*(risk|(^|[-_/])rc[-_])[^/]*claims[^/]*$|[^/]*claims[^/]*(risk|(^|[-_/])rc[-_])[^/]*$)'
