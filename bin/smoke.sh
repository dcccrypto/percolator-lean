#!/usr/bin/env bash
# the bed on a tiny file: true proofs pass; skip, sorry, the stub, native code and an endless loop do not
set -euo pipefail
B=$GITHUB_WORKSPACE/bed; T=$GITHUB_WORKSPACE/t; export LEAN_PATH=$B BED_IMPORTS=BedStub ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0; cd $B
lean -o BedStub.olean BedStub.lean; rm -f /tmp/smoke; lean --run Replay.lean $T/T.lean $T/jobs /tmp/smoke 2
python3 -I - <<'P'
import json
R={(j['line'],j['id']):j['ok'] for j in map(json.loads,open('/tmp/smoke')) if 'ok' in j};L={l for l,_ in R}
assert len(L)==4 and all(R[(l,'orig')] for l in L) and not any(v for (l,i),v in R.items() if i in('nope','stub','sorry','native','loop','parse')),R
assert R[(6,'o_grind')] and R[(11,'grind')] and not R[(6,'grind')];print('bed is sound on the tiny file,',len(R),'tries')
P
printf '%s\n' '{"text":"theorem bad (r : R) (h : r.a = 1 ∧ r.b = 2 ∧ r.c = 3) : r.c = 3 := by\n  sorry"}' '{"text":"theorem bad (r : R) (h : r.a = 1 ∧ r.b = 2 ∧ r.c = 3) : r.c = 3 := by\n  obtain ⟨_, _, hc⟩ := h\n  exact hc","take":true}' | lean --run Mend.lean $T/M.lean M > /tmp/smoke2; grep -c '"kind":"try","ms":[0-9]*,"ok":true' /tmp/smoke2 | grep -qx 1; env -u MENDER python3 $GITHUB_WORKSPACE/bin/test_edits.py > /dev/null; MENDER=mend3 python3 $GITHUB_WORKSPACE/bin/test_edits.py > /dev/null; echo 'mend core and edits hold'
