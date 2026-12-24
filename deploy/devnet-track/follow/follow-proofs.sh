#!/bin/bash
# follow-proofs.sh TREE SHA8 : push the tree's source and a copy with the chained proof workflow to dcccrypto/percolator-lean (our public repo; never upstream)
set -euo pipefail; D=$(cd "$(dirname "$0")/.." && pwd); T=$1; S=$2; U=https://github.com/dcccrypto/percolator-lean.git
git -C "$T" push -q "$U" "HEAD:refs/heads/release-src/track-$S"
C=$D/w/followci-$S; [ -d "$C" ] || git -C "$T" worktree add -q --detach "$C" HEAD
python3 "$D/bin/make-proof-ci.py" "$C" 6; git -C "$C" add -f .github/proof-groups .github/workflows/proofs.yml
git -C "$C" -c user.name=dcccrypto -c user.email=noreply@github.com commit -qm "CI: proofs of track $S" || true
git -C "$C" push -q "$U" "HEAD:refs/heads/ci/track-proofs-$S"; git -C "$C" rev-parse HEAD
