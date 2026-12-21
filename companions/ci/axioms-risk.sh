#!/bin/bash
# CI (v8 branch, RC only): every theorem in Companions/RiskController*.lean compiles with no `sorry` and only the standard axioms
# (propext, Quot.sound, Classical.choice); the v8 exit theorems are named explicitly so a rename cannot drop them silently.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
F=$(mktemp -t axioms-risk.XXXX).lean
for f in Companions/RiskController*.lean; do echo "import Companions.$(basename $f .lean)" >> $F; done
for f in Companions/RiskController*.lean; do
  awk '/^namespace /{st[++d]=$2; next}
       /^end /{ if (d>0 && $2==st[d]) d--; next }
       /^(@\[[^]]*\] )?theorem [A-Za-z0-9_]+/{ t=($1=="theorem")?$2:$3; ns=""; for(i=1;i<=d;i++) ns=ns st[i] "."; print "#print axioms " ns t }' $f >> $F
done
for t in ExitV8.solo_exit_v8 ExitV8.route_rx_le4 ExitV8.witness_stuck_without_receiver ExitV8.lemmaA ExitV8.lemmaB ExitV8.dust_clear_inv \
         ExitV8.Refine.legCloseCap_ok ExitV8.Refine.prr_ok ExitV8.Refine.scr_ok ExitV8.Link.exitCase_toNat ExitV8.Link.splitJ_toNat ExitV8.Link.route_of_case \
         Companions.RiskController.CapitalV8.window_handoff Companions.RiskController.CapitalV8.lev_cap Companions.RiskController.CapitalV8.pool_dominates \
         Companions.RiskController.CapitalV8.split_topup_ok Companions.RiskController.CapitalV8.lock_numbers Companions.RiskController.CapitalV8.Refine.stressImFee_sound \
         Companions.RiskController.CapitalV8.window_path Companions.RiskController.CapitalV8.Path.path_drain Companions.RiskController.CapitalV8.Path.tv_le_lstar \
         Companions.RiskController.CapitalV8.Path.k_sub_p Companions.RiskController.CapitalV8.band_20pct Companions.RiskController.CapitalV8.fund_edge_instance Companions.RiskController.CapitalV8.upd_net_instance \
         Companions.RiskController.CapitalV8.stressReqN_mono_sigma Companions.RiskController.CapitalV8.lock_lowered \
         Companions.RiskController.CapitalV8.window_path_B Companions.RiskController.CapitalV8.fund_edge_instance_B Companions.RiskController.CapitalV8.LpLock.run_ge Companions.RiskController.CapitalV8.LpLock.no_walk Companions.RiskController.CapitalV8.LpLock.step_wd_refused \
         Companions.RiskController.dialsOk_spread_fee Companions.RiskController.lpWdUnlocked_refuses Companions.RiskController.lpWdUnlocked_flat Companions.RiskController.lpWdUnlocked_released Companions.RiskController.lpWdUnlocked_iff \
         Companions.RiskController.initAuthOk_recipient Companions.RiskController.initAuthOk_stranger Companions.RiskController.recAuthOk_iff Companions.RiskController.initAuthOk_refuses; do
  grep -q "^#print axioms $t\$" $F || { echo "FAIL: v8 theorem $t not found"; exit 1; }
done
n=$(grep -c '^#print' $F)
out=$(lake env lean $F 2>&1) || { echo "$out"; echo "FAIL: lean"; exit 1; }
out=$(echo "$out" | awk '/^\047/{if(r!="")print r; r=$0; next} {sub(/^ +/," "); r=r $0} END{if(r!="")print r}' | sed -E 's/\[ +/[/; s/, +/, /g')
echo "$out"
bad=$(echo "$out" | grep -E "depends on axioms" | grep -vE "depends on axioms: \[((propext|Quot\.sound|Classical\.choice)(, )?)+\]$" || true)
none=$(echo "$out" | grep -cE "does not depend on any axioms|depends on axioms" || true)
[ -z "$bad" ] || { echo "FAIL: non-standard axioms:"; echo "$bad"; exit 1; }
[ "$none" = "$n" ] || { echo "FAIL: $none axiom lines for $n theorems"; exit 1; }
echo "axioms OK: $n RC theorems, standard axioms only"
