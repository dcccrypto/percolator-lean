#!/bin/bash
# Mutation check: hand mutants of verify-onchain.mjs and plan.mjs must all be killed by the node:test suite.
set -euo pipefail
exec node "$(cd "$(dirname "$0")" && pwd)/mutants.mjs"
