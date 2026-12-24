#!/bin/bash
# build.sh [SRC_DIR] : build the migrator as sBPF v3 (devnet refuses to deploy v0 to v2). Calls the v1.53 platform tools directly, so no shared toolchain link changes.
set -euo pipefail; cd "${1:-$(dirname "$0")}"; P=$HOME/.cache/solana/v1.53/platform-tools; T=sbpfv3-solana-solana
export RUSTC=$P/rust/bin/rustc CARGO_TARGET_SBPFV3_SOLANA_SOLANA_LINKER=$P/llvm/bin/ld.lld CARGO_TARGET_DIR=$PWD/target-v3
$P/rust/bin/cargo build --release --offline --lib --target $T
mkdir -p out; $P/llvm/bin/llvm-objcopy --strip-all target-v3/$T/release/vault_grow.so out/vault_grow.so
python3 -c "import struct;b=open('out/vault_grow.so','rb').read();v=struct.unpack('<I',b[48:52])[0];print('machine',struct.unpack('<H',b[18:20])[0],'sbpf v',v,len(b),'B');assert v==3"; shasum -a 256 out/vault_grow.so
