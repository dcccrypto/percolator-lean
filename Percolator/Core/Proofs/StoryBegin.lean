import Percolator.Core.Proofs.StoryPuts
import Percolator.Core.Proofs.StoryStages
import Percolator.Core.Proofs.StoryStart
import Percolator.Core.Proofs.StoryTokens

/-!
# One history of Core: from the DEX to the deposits
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

theorem small_blank : Small blank := small_of (by decide +kernel)
theorem small_withDex : Small withDex := small_of (by decide +kernel)

theorem to_withDex : Leads blank (initMetas dex vault) [dex, payer] ⟨⟨[0, 0]⟩⟩ withDex := by
  have p := put_dex blank withDex.dex withDex.vault withDex.payer
  refine init_step small_blank dex vault (by decide +kernel) blank.dex withDex.dex 1 withDex.payer.lamports dex_in
    vault_in rfl ?_ ?_ ⟨rfl, rfl, by decide⟩ ⟨by decide +kernel, by decide +kernel⟩ 255 vault_is.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    p.1 p.2
  · refine ⟨⟨by decide +kernel, by decide +kernel, .inl (by decide +kernel)⟩, ?_, ?_, ?_, ?_⟩
    all_goals decide +kernel
  · refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, fun _ => ?_⟩, rfl, rfl, ?_, ?_, ?_, ⟨255, vault_is.2⟩, ?_, ?_⟩
    all_goals decided

theorem to_withBoth : Leads withDex (initMetas otherDex otherVault) [otherDex, payer] ⟨⟨[0, 0]⟩⟩ withBoth := by
  have p := put_otherDex withDex withBoth.otherDex withBoth.otherVault withBoth.payer
  refine init_step small_withDex otherDex otherVault (by decide +kernel) withDex.otherDex withBoth.otherDex 1
    withBoth.payer.lamports otherDex_in otherVault_in rfl ?_ ?_ ⟨rfl, rfl, by decide⟩
    ⟨by decide +kernel, by decide +kernel⟩ 253 otherVault_is
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    p.1 p.2
  · refine ⟨⟨by decide +kernel, by decide +kernel, .inl (by decide +kernel)⟩, ?_, ?_, ?_, ?_⟩
    all_goals decide +kernel
  · refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, fun _ => ?_⟩, rfl, rfl, ?_, ?_, ?_, ⟨253, otherVault_is⟩, ?_, ?_⟩
    all_goals decided

theorem small_withBoth : Small withBoth := small_of (by decide +kernel)

def terms : Impl.CreateMarket.Terms where
  imBps := 6000
  mmBps := 5000
  liqFeeBps := 50
  tradeFeeBps := 10
  maxMoveBps := 800
  maxOi := 1000000000000
  maxStaleness := 100
  minMm := 1
  fundingCfg := 0
  maxFrontBps := 5000
  rewardRecipient := rewardKey
  crossMarginBufferAuth := crossMarginBufferKey
  bankruptcyBufferAuth := bankruptcyBufferKey
  rentTo := payer
  minBankruptcyBufferBps := 0

theorem to_withMarket : Leads withBoth (createMetas .one priceKey) [market] (CreateMarket.dataOf terms) withMarket := by
  refine create_step small_withBoth .one priceKey terms withMarket.dex withMarket.market (by decide +kernel) ?_
    ⟨rfl, rfl, by decide⟩
    ⟨rfl, rfl, by decide⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (fun is => is.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem small_withMarket : Small withMarket := small_of (by decide +kernel)

open Percolator.Core.Audit.Cranks in
theorem new_allowed {w : World} (small : Small w) (who : Who) (dexIs : IsRecord ((chain w).acctOrEmpty dex) program
      Rec.Dex.size Rec.Dex.marker) (open_ : (Rec.Dex.readBytes ((chain w).acctOrEmpty dex).data).closed = 0)
    (blank_ : (w.of who).owner = program ∧ (w.of who).lamports ≠ 0 ∧
      (w.of who).data.size = 904 ∧ byteArrayReadU32 (w.of who).data 0 = 0) : (newCall small who).Allowed := by
  have old : (newCall small who).pfl.old = (w.of who).at_ who.place := holds (of_in who)
  have once : ([dex, who.place, who.key] : List Pubkey).Nodup := by
    cases who
    all_goals decide +kernel
  have writable : metaIsWritable [⟨dex, false⟩, ⟨who.place, true⟩, ⟨who.key, false⟩] who.place = true := by
    cases who
    all_goals decide +kernel
  refine ⟨rfl, once, rfl, writable, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, dexIs, ?_, ?_, ?_,
    ?_, .inl open_⟩
  all_goals rw [old]
  · exact blank_.2.1
  · exact blank_.1
  · exact blank_.2.2.1
  · exact blank_.2.2.2

theorem to_withAnn : Leads withMarket [⟨dex, false⟩, ⟨ann, true⟩, ⟨annKey, false⟩] [ann, annKey] ⟨⟨[5]⟩⟩ withAnn :=
  new_step small_withMarket .one withAnn.ann ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩
    (new_allowed _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by looked_up) (by looked_up)

theorem small_withAnn : Small withAnn := small_of (by decide +kernel)

theorem to_withBob : Leads withAnn [⟨dex, false⟩, ⟨bob, true⟩, ⟨bobKey, false⟩] [bob, bobKey] ⟨⟨[5]⟩⟩ withBob :=
  new_step small_withAnn .two withBob.bob ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩
    (new_allowed _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by looked_up) (by looked_up)

theorem small_withBob : Small withBob := small_of (by decide +kernel)

theorem to_withCleo : Leads withBob [⟨dex, false⟩, ⟨cleo, true⟩, ⟨cleoKey, false⟩] [cleo, cleoKey] ⟨⟨[5]⟩⟩
    withCleo :=
  new_step small_withBob .three withCleo.cleo ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩
    (new_allowed _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by looked_up) (by looked_up)

theorem small_withCleo : Small withCleo := small_of (by decide +kernel)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
