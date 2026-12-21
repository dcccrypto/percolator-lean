#!/bin/bash
# v8 proof-killed RC mutants: each variant (make-variants-risk-v8.sh GEN_ONLY=1) must be refused by the kernel, either by a theorem
# inside the variant module itself (e.g. ExitV7.flags_admitted) or by the link theorems (Companions/RiskControllerV8Link.lean:
# exitCase / splitJ == the Nat route of ExitV8.solo_exit_v8) re-checked against the variant.
set -uo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
GEN_ONLY=1 ./make-variants-risk-v8.sh
fails=0; T=$(mktemp -d)
# evidence binding (G3): proof-killed mutants load no ELF; bind the sources the kernel checks (RC, Link file, each variant)
echo "BIND rc-src  $(shasum -a 256 Companions/RiskController.lean | cut -c1-64) Companions/RiskController.lean"
echo "BIND link    $(shasum -a 256 Companions/RiskControllerV8Link.lean | cut -c1-64) Companions/RiskControllerV8Link.lean"
for v in ${@:-Rc8CaseNo5 Rc8SplitJ Rc8Flags4 Rc8PadMin Rc8eMask32 Rc8ePackPad Rc8eKeep Rc8eFlatKeep Rc8fHiUntag Rc8fNoLower Rc8fHiPadDrop Rc8fUntagZero}; do echo "BIND variant $(shasum -a 256 Companions/Variants/$v.lean | cut -c1-64) Companions/Variants/$v.lean"; done
for v in ${@:-Rc8CaseNo5 Rc8SplitJ Rc8Flags4 Rc8PadMin Rc8eMask32 Rc8ePackPad Rc8eKeep Rc8eFlatKeep Rc8fHiUntag Rc8fNoLower Rc8fHiPadDrop Rc8fUntagZero}; do
  if ! lake build Companions.Variants.$v > $T/b 2>&1; then
    e=$(grep -m1 -E "error: .*Variants/$v.lean" $T/b); ln=$(echo "$e" | sed -E 's/.*\.lean:([0-9]+):.*/\1/')
    th=$(awk -v n="$ln" 'NR<=n && /^theorem /{t=$2} END{print t}' Companions/Variants/$v.lean)
    all=$(grep -E "error: .*Variants/$v.lean:[0-9]+" $T/b | sed -E 's/.*\.lean:([0-9]+):.*/\1/' | sort -un | while read l; do
      awk -v n="$l" 'NR<=n && /^theorem /{t=$2} END{print t}' Companions/Variants/$v.lean; done | sort -u | tr '\n' ' ')
    if [ -n "$th" ]; then echo "killed      $v  [variant module: theorem $th fails; all: $all]"; else echo "ERROR: variant $v does not build ($e)"; fails=$((fails+1)); fi
    continue
  fi
  sed -e "s/^import Companions.RiskController$/import Companions.Variants.$v/" -e "s/Companions\.RiskController\./Companions.Variants.$v./g" -e "s/open Companions.RiskController/open Companions.Variants.$v/g" \
    Companions/RiskControllerV8Link.lean > $T/L.lean
  grep -q "Companions.Variants.$v" $T/L.lean || { echo "ERROR: link file not retargeted for $v"; fails=$((fails+1)); continue; }
  if lake env lean $T/L.lean > $T/out 2>&1; then echo "NOT KILLED  $v"; fails=$((fails+1))
  else echo "killed      $v  [$(grep -m1 -E "error" $T/out | sed 's/.*error: //' | cut -c1-100)]"; fi
done
# v8f model mutants: each weakens one definition or hypothesis of CapitalV8.Range; the file must then fail to check
if [ -z "${1:-}" ]; then
  echo "BIND capv8   $(shasum -a 256 Companions/RiskControllerCapitalV8.lean | cut -c1-64) Companions/RiskControllerCapitalV8.lean"
  python3 - "$T" <<'PY'
import sys
T=sys.argv[1]; src=open('Companions/RiskControllerCapitalV8.lean').read()
M={
 'RgBandWide':   ('(hx : 0 ≤ x) (hu : 0 ≤ u) (huL : u ≤ aL) (haS : 0 ≤ aS) (hq : q * 10000 ≤ hi * (10000 + σ))', '(hx : 0 ≤ x) (hu : 0 ≤ u) (huL : u ≤ aL) (haS : 0 ≤ aS) (hq : q * 10000 ≤ hi * (10000 + σ) + 1)'),
 'RgBandWideS':  ('(hq : lo * (10000 - σ) ≤ q * 10000)', '(hq : lo * (10000 - σ) ≤ q * 10000 + 1)'),
 'RgNoChargeL':  ('  aL * 10000 * max 0 ((hi - x) * (10000 + σ)) + aS * 10000 * max 0 ((x - lo) * (10000 - σ))', '  0 * aL + aS * 10000 * max 0 ((x - lo) * (10000 - σ))'),
 'RgConvMin':    ('    Conv (fun x => max (f x) (g x)) lo hi := by', '    Conv (fun x => min (f x) (g x)) lo hi := by'),
 'RgOneEnd':     ('    (hlo : lockX σ im fee mm lo hi E s p aL aS lo) (hhi : lockX σ im fee mm lo hi E s p aL aS hi) :', '    (hlo : lockX σ im fee mm lo hi E s p aL aS lo) (hhi : lockX σ im fee mm lo hi E s p aL aS lo) :'),
 'RgWdLoOnly':   ('        lk σ im fee mm { st with E := st.E - a * 100000000000000 } st.hi then', '        lk σ im fee mm { st with E := st.E - a * 100000000000000 } st.lo then'),
 'RgFillNoCont': ("if 0 ≤ aL' ∧ 0 ≤ aS' ∧ 0 ≤ lo' ∧ lo' ≤ st.lo ∧", "if 0 ≤ aL' ∧ 0 ≤ aS' ∧ 0 ≤ lo' ∧"),
 'RgNoFlows':    ('fa := st.fa + u * 100000000, fb := st.fb - u * q * 100000000 }', 'fa := st.fa, fb := st.fb }'),
 'RgPxScale':    ("  | .px p' => { st with E := st.E + st.s * (p' - st.p) * 100000000, p := p' }", "  | .px p' => { st with E := st.E + st.s * (p' - st.p) * 10000000, p := p' }"),
 'RgSyncGrow':   ("if 0 ≤ aL' ∧ aL' ≤ st.aL ∧ 0 ≤ aS' ∧ aS' ≤ st.aS then { st with aL := aL', aS := aS' } else st", "if 0 ≤ aL' ∧ 0 ≤ aS' ∧ aS' ≤ st.aS then { st with aL := aL', aS := aS' } else st"),
 'RgLossW':      ('  reqX σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) x + chX σ lo hi aL aS x ≤ eqX E s p x', '  reqX σ im fee mm (Anchor.wI s aL aS) (Anchor.wI s aL aS) x + chX σ lo hi aL aS x ≤ eqX E s p x'),
 'RgChargeFloor':('    cdivN (aL * ((hi + upN hi σ) - (x + x * σ / 10000))) 1000000', '    cdivN (aL * ((hi + hi * σ / 10000) - (x + x * σ / 10000))) 1000000'),
 'RgLossFloor':  ('theorem loss_ge (l x σ : Nat) : l * σ * 10000 * x ≤ 100000000000000 * lossN l x σ := by', 'theorem loss_ge (l x σ : Nat) : l * σ * 10000 * x ≤ 99999999999999 * lossN l x σ := by'),
 'RgNoLoPos':    ('theorem check_sound (σ im fee mm lo hi y eqAt : Nat) (E s p aL aS : Int) (hσ : σ ≤ 10000) (hlo : 0 < lo)', 'theorem check_sound (σ im fee mm lo hi y eqAt : Nat) (E s p aL aS : Int) (hσ : σ ≤ 10000) (hlo : 0 ≤ lo)'),
 'RgPxEq':       ("theorem eqX_px (E s p p' x : Int) : eqX (E + s * (p' - p) * 100000000) s p' x", "theorem eqX_px (E s p p' x : Int) : eqX (E + s * (p' - p) * 10000000) s p' x"),
 'RgSyncWide':   ("(h2 : aL' ≤ aL) (h3 : 0 ≤ aS') (h4 : aS' ≤ aS)", "(h2 : aL' ≤ aL + 1) (h3 : 0 ≤ aS') (h4 : aS' ≤ aS)"),
 'RgWalkNoFlow': ('    f.taken * 100000000000000 ≤ eqX st.E st.s st.p x + (f.fa * x + f.fb) -', '    f.taken * 100000000000000 ≤ eqX st.E st.s st.p x -'),
 'RgEndSlack':   ('(hhi : r hi ≤ a * hi + b) :', '(hhi : r hi ≤ a * hi + b + 1) :'),
 'RgShiftNoU':   ("(hL' : 0 ≤ L') (hLL : L' + u ≤ L)", "(hL' : 0 ≤ L') (hLL : L' ≤ L)"),
 'RgReqSound':   ('    reqX σ im fee mm w l x ≤ 100000000000000 * (stressReqN w l x σ im mm fee : Int) := by', '    reqX σ im fee mm w l x + 1 ≤ 100000000000000 * (stressReqN w l x σ im mm fee : Int) := by'),
 'RgUpLe':       ('theorem upN_le (p σ : Nat) (hσ : σ ≤ 10000)', 'theorem upN_le (p σ : Nat) (hσ : σ ≤ 10001)'),
 'RgDustCast':   ('def dustI (W : Int) : Int := if W ≤ 0 then 0 else (W - 1) / 2000000 + 1', 'def dustI (W : Int) : Int := if W ≤ 0 then 0 else (W - 1) / 2000000'),
 'RgChargeNum':  ('chargeN 2000 80000000 100000000 1000000 1000000 80000000 = 24000000', 'chargeN 2000 80000000 100000000 1000000 1000000 80000000 = 23999999'),
 'RgRunInvNoQ':  ('    ∀ (es : List REv) (st : RS), Inv σ im fee mm st → inQ σ im fee mm st es →', '    ∀ (es : List REv) (st : RS), Inv σ im fee mm st → True →'),
}
for n,(a,b) in M.items():
    assert src.count(a)>=1, (n,a[:60])
    open(f'{T}/{n}.lean','w').write(src.replace(a,b,1))
open(f'{T}/model.lst','w').write(' '.join(M))
TG={'RgBandWide': 'exit_long', 'RgBandWideS': 'exit_short', 'RgNoChargeL': 'exit_long', 'RgConvMin': 'conv_max', 'RgOneEnd': 'range_lock', 'RgWdLoOnly': 'inv_step', 'RgFillNoCont': 'inv_step', 'RgNoFlows': 'run_conserve', 'RgPxScale': 'inv_step', 'RgSyncGrow': 'inv_step', 'RgLossW': 'exit_long', 'RgChargeFloor': 'charge_sound', 'RgLossFloor': 'loss_ge', 'RgNoLoPos': 'check_sound', 'RgPxEq': 'eqX_px', 'RgSyncWide': 'sync_keeps', 'RgWalkNoFlow': 'walk_bound_range', 'RgEndSlack': 'endpoints', 'RgShiftNoU': 'reqX_shift', 'RgReqSound': 'req_sound', 'RgUpLe': 'upN_le', 'RgDustCast': 'dustI_cast', 'RgChargeNum': 'charge_numbers', 'RgRunInvNoQ': 'run_inv'}
open(f'{T}/targets.lst','w').write('\n'.join(f'{k} {v}' for k,v in TG.items()))
PY
  for v in $(cat $T/model.lst); do
    if lake env lean $T/$v.lean > $T/out 2>&1; then echo "NOT KILLED  $v (CapitalV8 model)"; fails=$((fails+1))
    else tg=$(awk -v v=$v '$1==v{print $2}' $T/targets.lst)
      ths=$(grep -E "^[^ ]*\.lean:[0-9]+:[0-9]+: error" $T/out | sed -E 's/^[^:]*:([0-9]+):.*/\1/' | sort -un | while read ln; do
        awk -v n="$ln" 'NR<=n && /^(theorem|def|instance) /{t=$2} END{print t}' $T/$v.lean; done | sort -u | tr '\n' ' ')
      if echo " $ths" | grep -q " $tg "; then echo "killed      $v  [CapitalV8 model: target $tg fails; all: $ths]"
      else echo "WRONG KILL  $v  [target $tg not among failures: $ths]"; fails=$((fails+1)); fi; fi
  done
fi
# A cohort model mutants: each weakens one definition or hypothesis of CapitalV8.Cohort; the named theorem must then fail
if [ -z "${1:-}" ]; then
  echo "BIND cohort   $(shasum -a 256 Companions/RiskControllerCohort.lean | cut -c1-64) Companions/RiskControllerCohort.lean"
  python3 - "$T" <<'PY'
import sys
T=sys.argv[1]; src=open('Companions/RiskControllerCohort.lean').read()
FX='def feeX (σ fee : Int) (c : Co) (x : Int) : Int := c.aL * fee * (c.hi * (10000 + σ)) + c.aS * fee * 10000 * x'
M={
 'CoNoFeeL':   (FX, FX.replace(':= c.aL', ':= 0 * c.aL')),
 'CoNoFeeS':   (FX, FX.replace('+ c.aS', '+ 0 * c.aS')),
 'CoOneEnd':   ('lockC σ im fee mm cs E s p aL aS c.lo ∧ lockC σ im fee mm cs E s p aL aS c.hi) :', 'lockC σ im fee mm cs E s p aL aS c.lo ∧ lockC σ im fee mm cs E s p aL aS c.lo) :'),
 'CoBandWide': ("(hq : q * 10000 ≤ (cs[j]'hj).hi * (10000 + σ))", "(hq : q * 10000 ≤ (cs[j]'hj).hi * (10000 + σ) + 1)"),
 'CoNoHull':   ('def hullK (k c : Co) : Co := { c with lo := min c.lo k.lo, hi := max c.hi k.hi }', 'def hullK (k c : Co) : Co := { c with lo := c.lo, hi := c.hi }'),
}
TG={'CoNoHull': 'exit_long_k', 'CoNoFeeL': 'exit_long_c', 'CoNoFeeS': 'exit_short_c', 'CoOneEnd': 'cohort_lock', 'CoBandWide': 'exit_long_c'}
for n,(a,b) in M.items():
    assert src.count(a)==1, (n,a[:60]); open(f'{T}/{n}.lean','w').write(src.replace(a,b,1))
open(f'{T}/co.lst','w').write(' '.join(M)); open(f'{T}/cotg.lst','w').write('\n'.join(f'{k} {v}' for k,v in TG.items()))
PY
  for v in $(cat $T/co.lst); do
    if lake env lean $T/$v.lean > $T/out 2>&1; then echo "NOT KILLED  $v (Cohort model)"; fails=$((fails+1))
    else tg=$(awk -v v=$v '$1==v{print $2}' $T/cotg.lst)
      ths=$(grep -E "^[^ ]*\.lean:[0-9]+:[0-9]+: error" $T/out | sed -E 's/^[^:]*:([0-9]+):.*/\1/' | sort -un | while read ln; do
        awk -v n="$ln" 'NR<=n && /^(private )?(theorem|def|instance) /{t=($1=="private")?$3:$2} END{print t}' $T/$v.lean; done | sort -u | tr '\n' ' ')
      if echo " $ths" | grep -q " $tg "; then echo "killed      $v  [Cohort model: target $tg fails; all: $ths]"
      else echo "WRONG KILL  $v  [target $tg not among failures: $ths]"; fails=$((fails+1)); fi; fi
  done
  lake env lean Companions/RiskControllerCohort.lean > /dev/null 2>&1 || { echo "ERROR: control Cohort file fails"; fails=$((fails+1)); }
fi
# control: the unmutated link file compiles
lake env lean Companions/RiskControllerV8Link.lean > /dev/null 2>&1 || { echo "ERROR: control link file fails"; fails=$((fails+1)); }
[ $fails = 0 ] && echo "OK RC v8 proof-killed mutants" || { echo "FAIL: $fails"; exit 1; }
