#!/usr/bin/env bash
# sources at a fixed commit, toolchain, swap, and the files of earlier stages
set -euo pipefail
REV=6caf145ebb0e9de8abf6ab0d97bf6adb0f9dd6d0
for d in /mnt /; do f=${d%/}/swapfile2; [ -e "$f" ] && continue; sudo dd if=/dev/zero of=$f bs=1M count=20000 status=none && sudo chmod 600 $f && sudo mkswap -q $f && sudo swapon $f && break; done || true; swapon --show; free -m
curl -sSfL https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz | tar xz -C /tmp
/tmp/elan-init -y --default-toolchain none >/dev/null
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"; export PATH="$HOME/.elan/bin:$PATH"
sudo mkdir -p /w && sudo chown "$USER" /w && cd /w
git clone -q https://github.com/aeyakovenko/percolator-lean.git src && cd src && git checkout -q "$REV"
for f in "$GITHUB_WORKSPACE"/parts/*/*.tar.zst; do [ -e "$f" ] && tar -C /w/src -I 'zstd -d -T0' -xf "$f" && rm "$f"; done
lake env true; lean --version; df -h /w | tail -1; free -g | head -2
