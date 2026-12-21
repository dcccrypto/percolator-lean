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
         Companions.RiskController.CapitalV8.Anchor.lock_kept Companions.RiskController.CapitalV8.Anchor.walk_bound Companions.RiskController.CapitalV8.Anchor.walk_instance \
         Companions.RiskController.CapitalV8.Anchor.req_mono Companions.RiskController.CapitalV8.Anchor.req_after_exit Companions.RiskController.CapitalV8.Anchor.window_rewind \
         Companions.RiskController.CapitalV8.window_path_legs Companions.RiskController.anchorP0_pack Companions.RiskController.anchorP0_untagged Companions.RiskController.anchorNext_keeps \
         Companions.RiskController.anchorNext_flat Companions.RiskController.packP0_pad Companions.RiskController.maxPrice_fits \
         Companions.RiskController.CapitalV8.Range.range_lock Companions.RiskController.CapitalV8.Range.endpoints Companions.RiskController.CapitalV8.Range.reqX_conv Companions.RiskController.CapitalV8.Range.chX_conv Companions.RiskController.CapitalV8.Range.exit_long Companions.RiskController.CapitalV8.Range.exit_short Companions.RiskController.CapitalV8.Range.eqX_px Companions.RiskController.CapitalV8.Range.sync_keeps Companions.RiskController.CapitalV8.Range.reqX_shift Companions.RiskController.CapitalV8.Range.run_inv Companions.RiskController.CapitalV8.Range.run_conserve Companions.RiskController.CapitalV8.Range.walk_bound_range Companions.RiskController.CapitalV8.Range.req_sound Companions.RiskController.CapitalV8.Range.charge_sound Companions.RiskController.CapitalV8.Range.check_sound Companions.RiskController.CapitalV8.Range.charge_numbers \
         Companions.RiskController.rangeHi_untagged Companions.RiskController.rangeHi_tagged Companions.RiskController.loNext_pad Companions.RiskController.hiNext_pad Companions.RiskController.range_flat Companions.RiskController.range_noext Companions.RiskController.range_fresh Companions.RiskController.range_extends Companions.RiskController.anchorP0_le Companions.RiskController.pad_untagged Companions.RiskController.spread_mask_id \
         Companions.RiskController.CapitalV8.Cohort.chSum_conv Companions.RiskController.CapitalV8.Cohort.cohort_lock Companions.RiskController.CapitalV8.Cohort.exit_long_c Companions.RiskController.CapitalV8.Cohort.exit_short_c Companions.RiskController.CapitalV8.Cohort.shrink_keeps Companions.RiskController.CapitalV8.Cohort.drop_empty Companions.RiskController.CapitalV8.Cohort.run_inv_c Companions.RiskController.CapitalV8.Cohort.cov_other Companions.RiskController.CapitalV8.Cohort.cov_join Companions.RiskController.CapitalV8.Cohort.cov_create Companions.RiskController.CapitalV8.Cohort.create_join_ok Companions.RiskController.CapitalV8.Cohort.cov_own_cont Companions.RiskController.CapitalV8.Cohort.cov_own_moved Companions.RiskController.CapitalV8.Cohort.cov_own_fresh Companions.RiskController.CapitalV8.Cohort.fee_sound Companions.RiskController.CapitalV8.Cohort.chC_sound Companions.RiskController.CapitalV8.Cohort.holder_safe \
         Companions.RiskController.CapitalV8.Cohort.cohort_lock_k Companions.RiskController.CapitalV8.Cohort.exit_long_k Companions.RiskController.CapitalV8.Cohort.exit_short_k Companions.RiskController.CapitalV8.Cohort.hull_band Companions.RiskController.CapitalV8.Cohort.exit_in_band_k Companions.RiskController.CapitalV8.Cohort.shrink_keeps_k Companions.RiskController.CapitalV8.Cohort.drop_empty_k Companions.RiskController.CapitalV8.Cohort.invK_step Companions.RiskController.CapitalV8.Cohort.run_inv_k Companions.RiskController.CapitalV8.Cohort.run_inv_k_band Companions.RiskController.CapitalV8.Cohort.chK_sound Companions.RiskController.CapitalV8.Cohort.nextN_adj Companions.RiskController.CapitalV8.Cohort.find_mergeAdj Companions.RiskController.CapitalV8.Cohort.cov_createAdj Companions.RiskController.CapitalV8.Cohort.createAdj_join_ok Companions.RiskController.CapitalV8.Cohort.cov_own_moved_adj Companions.RiskController.CapitalV8.Cohort.cov_own_fresh_any \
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
