#!/bin/bash
# CI (lane lean-custody-fix12): the custody single-source grep (ci/custody_single_source.py) and its negative tests.
set -euo pipefail; cd "$(dirname "$0")/.."
python3 -I ci/custody_single_source.py
python3 -I ci/test-custody-single-source.py
