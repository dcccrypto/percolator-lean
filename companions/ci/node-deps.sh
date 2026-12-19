#!/bin/bash
# CI: install the node packages the custody client suites need (companions/package.json: exact versions of the direct dependencies; the
# versions the e2e evidence was produced with). With a package-lock.json present it uses `npm ci`. Locally, where node_modules is a
# link to the shared install, it only checks that the pinned packages resolve and does not touch it.
set -euo pipefail; cd "$(dirname "$0")/.."
if [ -L node_modules ] || [ -x node_modules/.bin/tsx ]; then echo "node_modules present (not reinstalled)"
elif [ -f package-lock.json ]; then npm ci --ignore-scripts --no-audit --no-fund
else npm install --ignore-scripts --no-audit --no-fund; fi
for p in @solana/web3.js @solana/spl-token @noble/hashes tsx; do
  want=$(node -p "require('./package.json').dependencies?.['$p'] ?? require('./package.json').devDependencies['$p']"); have=$(node -p "require('./node_modules/$p/package.json').version")
  echo "$p $have (pinned $want)"
  # an exact pin must match for the two Solana packages; the helpers (noble, tsx) may be a patch newer in a shared install
  case "$p" in @solana/*) [ "$have" = "$want" ] || { echo "FAIL: $p $have != pinned $want"; exit 1; };; esac
done
