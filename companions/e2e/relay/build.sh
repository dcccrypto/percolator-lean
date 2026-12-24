#!/bin/bash
# Build the test-only CPI relay as sBPF v3 into companions/build/cpi_relay.so.
# Mainnet and devnet run disable_sbpf_v0_v1_v2_deployment (B8JJ), and the live-feature surfpool flags
# (tools/live-svm/features/surfpool-flags.sh) turn it on locally, so a default (v0) build no longer deploys.
set -euo pipefail
cd "$(dirname "$0")"
cargo build-sbf --arch v3 --tools-version "${TOOLS_VERSION:-v1.53}" # v1.51 and v1.52 have no core library for sBPF v3
python3 - target/deploy/cpi_relay.so <<'PY'
import struct, sys
v = struct.unpack_from('<I', open(sys.argv[1], 'rb').read(0x40), 0x30)[0]
sys.exit(0 if v == 3 else f"cpi_relay.so is sBPF v{v}, expected v3")
PY
mkdir -p ../../build && cp target/deploy/cpi_relay.so ../../build/cpi_relay.so
shasum -a 256 ../../build/cpi_relay.so
