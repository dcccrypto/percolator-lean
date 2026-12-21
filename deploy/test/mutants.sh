#!/bin/bash
# Mutation check: hand mutants of the deploy tools (verify, plan, check-release, compare-built, build-certified, common) must all be killed by the node:test suite.
set -euo pipefail
exec node "$(cd "$(dirname "$0")" && pwd)/mutants.mjs"
