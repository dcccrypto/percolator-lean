import LeanSVM.Verify.DslAuto
import Percolator.Reward.Proofs.StartEpochPromises

/-!
# Percolator.Reward.Proofs.StartEpochWorks

Op 1 `StartEpoch`: an allowed one succeeds.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.StartEpoch
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)
open Percolator.Reward.Proofs.Market (Live market_value)

/-- What the checks read from an allowed call. -/
def readOf (d : Call) : StartRead :=
  { held := byteArrayReadU64 d.vaultData 64, pending := rewPending (d.cfgData d.c), over := decide d.over
    minBatch := rewMinBatch (d.cfgData d.c), rate := rewRate (d.cfgData d.c)
    slots := rewEpochSlots (d.cfgData d.c), previous := rewActiveEpochId (d.cfgData d.c)
    configKey := d.config.key, epochKey := d.epoch.key }

theorem read_ok {d : Call} (A : d.Allowed) : startRead.eval d.inputs = .ok (readOf d) := by
  have size : (d.inputs.acct Start.market).data.size < 2 ^ 64 := small d _
  have hm : (marketRead (l := 1) Start.config Start.market Start.authority).eval d.inputs =
      .ok { accrued := if d.live then d.market.before.rewardAccrued else 0, over := decide d.over } := by
    refine market_value _ _ _ size ?_ ?_
    · rw [marketData]
      by_cases yes : d.live
      · rw [ite_eq_left ((live_iff d).mpr yes), ite_eq_left yes]
        rfl
      · rw [ite_eq_right (fun h => yes ((live_iff d).mp h)), ite_eq_right yes]
    · rw [live_iff, marketData]
      exact Iff.rfl
  have idle : rewActiveQuote (d.cfgData d.c) = 0 := A.config.2
  have none : (if d.live then d.market.before.rewardAccrued else 0) = 0 := by
    split
    · next live => exact A.collected live
    · rfl
  obtain ⟨mkt, vault, token⟩ := A.accounts
  have keyOf : ∀ (i : Fin 6), d.inputs.key i = (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)).key := key_eq d
  have kConfig : d.inputs.key Start.config = d.config.key := keyOf 0
  have kEpoch : d.inputs.key Start.epoch = d.epoch.key := keyOf 1
  have kMarket : d.inputs.key Start.market = d.market.key := keyOf 2
  have kVault : d.inputs.key Start.quoteVault = d.quoteVault.key := keyOf 4
  have kToken : d.inputs.key Start.token = d.token.key := keyOf 5
  unfold startRead
  svm_query_ok [LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField, hm]
  simp only [configData, vaultData, kConfig, kEpoch, kMarket, kVault, kToken]
  refine ⟨idle, decide_eq_true mkt, decide_eq_true vault, ?_, none, rfl⟩
  rw [token]
  exact (DslArith.pubkeyEq4_eq_true_iff _ _).mpr rfl

theorem then_ok {α β : Type} {v : Query.Scalar α} {f : α → Query.Scalar β} {a : α} (first : v.eval = .ok a)
    (rest : ∃ b, (f a).eval = .ok b) : ∃ b, (v >>= f).eval = .ok b := by
  obtain ⟨b, hb⟩ := rest
  exact ⟨b, Query.Scalar.eval_ok_bind.mpr ⟨a, first, hb⟩⟩

theorem plan_ok {d : Call} (A : d.Allowed) : ∃ b, (startPlan (readOf d) d.c.slot).eval = .ok b := by
  obtain ⟨covered, some_, batch, positive, floor⟩ := A.pot
  obtain ⟨slot, number⟩ := A.room
  have potEq : d.pot = if d.dust ∨ (rewRate (d.cfgData d.c)).toNat < 250000 then d.total
      else min d.total (MAX_VIRT_BIDS.toNat * 1000000 / (rewRate (d.cfgData d.c)).toNat) := rfl
  have least' : (readOf d).pending ≤ (readOf d).held := UInt64.le_iff_toNat_le.mpr covered
  have subtracted : (Query.Scalar.sub (readOf d).held (readOf d).pending).eval =
      .ok ((readOf d).held - (readOf d).pending) := by
    change (if (readOf d).pending ≤ (readOf d).held then _ else _) = _
    exact ite_eq_left least'
  have difference : ((readOf d).held - (readOf d).pending).toNat = d.total := by
    rw [UInt64.toNat_sub_of_le _ _ least']
    rfl
  generalize (readOf d).held - (readOf d).pending = total at subtracted difference
  have value : total.toNat = d.total := difference
  have enough : (decide (total > 0) && (decide (total ≥ (readOf d).minBatch) || (readOf d).over)) = true := by
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨UInt64.lt_iff_toNat_lt.mpr (value.symm ▸ some_), batch.imp (fun h => ?_) decide_eq_true⟩
    exact UInt64.le_iff_toNat_le.mpr (value.symm ▸ h)
  have dusty : ((readOf d).over && (decide (total < (readOf d).minBatch) || total == 1)) = true ↔ d.dust := by
    unfold Call.dust
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← value, ← UInt64.toNat_inj,
      UInt64.lt_iff_toNat_lt]
    exact and_congr decide_eq_true_iff Iff.rfl
  generalize hDust : ((readOf d).over && (decide (total < (readOf d).minBatch) || total == 1)) = dust at dusty
  have low : ((readOf d).rate < 250000) ↔ (rewRate (d.cfgData d.c)).toNat < 250000 := UInt64.lt_iff_toNat_lt
  have capped : ∃ cap : UInt64, (Query.Scalar.ite (dust || decide ((readOf d).rate < 250000)) (Query.Scalar.pure total)
        (Query.Scalar.mulDiv MAX_VIRT_BIDS 1000000 (readOf d).rate)).eval = .ok cap ∧
      (Nat.min total.toNat cap.toNat = d.pot) := by
    by_cases whole : d.dust ∨ (rewRate (d.cfgData d.c)).toNat < 250000
    · have yes : (dust || decide ((readOf d).rate < 250000)) = true := by
        rw [Bool.or_eq_true, decide_eq_true_eq]
        exact whole.imp dusty.mpr low.mpr
      refine ⟨total, ?_, ?_⟩
      · rw [yes]
        rfl
      · rw [potEq]
        rw [ite_eq_left whole, value]
        exact Nat.min_self _
    · have no : (dust || decide ((readOf d).rate < 250000)) = false := by
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨Bool.eq_false_iff.mpr fun h => whole (Or.inl (dusty.mp h)), fun h => whole (Or.inr (low.mp h))⟩
      have big : 250000 ≤ (rewRate (d.cfgData d.c)).toNat := Nat.le_of_not_lt fun h => whole (Or.inr h)
      have quotient : MAX_VIRT_BIDS.toNat * (1000000 : UInt64).toNat / (readOf d).rate.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_div_left big (by decide)) (by decide)
      have nonzero : (readOf d).rate ≠ 0 := fun h => by
        have zero : (rewRate (d.cfgData d.c)).toNat = 0 := congrArg UInt64.toNat h
        omega
      refine ⟨UInt64.ofNat (MAX_VIRT_BIDS.toNat * (1000000 : UInt64).toNat / (readOf d).rate.toNat), ?_, ?_⟩
      · rw [no]
        change (if (readOf d).rate ≠ 0 ∧ _ then _ else _) = _
        exact ite_eq_left ⟨nonzero, quotient⟩
      · rw [potEq]
        rw [ite_eq_right whole, value, UInt64.toNat_ofNat', Nat.mod_eq_of_lt quotient]
        rfl
  obtain ⟨cap, hCap, least⟩ := capped
  have picked : (if total ≤ cap then total else cap).toNat = d.pot := by
    rw [← least]
    by_cases le : total ≤ cap
    · rw [ite_eq_left le]
      exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
    · rw [ite_eq_right le]
      exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le fun h => le (UInt64.le_iff_toNat_le.mpr h)))).symm
  have smallest : (Query.Scalar.min total cap).eval = .ok (if total ≤ cap then total else cap) := rfl
  generalize (if total ≤ cap then total else cap) = won at picked smallest
  have nonempty : decide (won > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (picked.symm ▸ positive))
  have divided : (Query.Scalar.mulDiv won (readOf d).rate 1000000).eval =
      .ok (UInt64.ofNat (won.toNat * (readOf d).rate.toNat / (1000000 : UInt64).toNat)) := by
    change (if (1000000 : UInt64) ≠ 0 ∧ _ then _ else _) = _
    exact ite_eq_left ⟨by decide, picked.symm ▸ floor⟩
  have ends : (Query.Scalar.add d.c.slot (readOf d).slots).eval = .ok (d.c.slot + (readOf d).slots) := by
    change (if d.c.slot.toNat + (readOf d).slots.toNat < 2 ^ 64 then _ else _) = _
    exact ite_eq_left slot
  have next : (Query.Scalar.add (readOf d).previous 1).eval = .ok ((readOf d).previous + 1) := by
    change (if (readOf d).previous.toNat + (1 : UInt64).toNat < 2 ^ 64 then _ else _) = _
    exact ite_eq_left number
  unfold startPlan
  refine then_ok subtracted (then_ok (a := ()) (Query.Scalar.eval_ok_require.mpr enough) ?_)
  dsimp only
  rw [hDust]
  exact then_ok hCap (then_ok smallest (then_ok (a := ()) (Query.Scalar.eval_ok_require.mpr nonempty)
    (then_ok divided (then_ok ends (then_ok next ⟨_, rfl⟩)))))

/-- The six accounts of an allowed call pass the checks on single accounts. -/
theorem sat_ok {d : Call} (A : d.Allowed) :
    ∀ q ∈ (startEpoch (startAuthority.gate.signer d.inputs) d.c.slot).specs, q.2.Sat d.inputs q.1 := by
  have kConfig : d.inputs.key Start.config = d.config.key := key_eq d 0
  have kEpoch : d.inputs.key Start.epoch = d.epoch.key := key_eq d 1
  have kVault : d.inputs.key Start.quoteVault = d.quoteVault.key := key_eq d 4
  have kToken : d.inputs.key Start.token = d.token.key := key_eq d 5
  have aConfig : d.inputs.acct Start.config = d.c.acctOrEmpty d.config.key := by rw [acct_eq, kConfig]
  have aEpoch : d.inputs.acct Start.epoch = d.c.acctOrEmpty d.epoch.key := by rw [acct_eq, kEpoch]
  have aVault : d.inputs.acct Start.quoteVault = d.c.acctOrEmpty d.quoteVault.key := by rw [acct_eq, kVault]
  have program : d.inputs.pid = d.pid := (saw d).program
  have exactly : ∀ (i : Fin 6) (w : UInt64), (d.inputs.acct i).data.size = w.toNat →
      UInt64.ofNat (d.inputs.acct i).data.size = w := fun i w h => by rw [h, UInt64.ofNat_toNat]
  have configSize : UInt64.ofNat (d.inputs.acct Start.config).data.size = Rec.Reward.size :=
    exactly _ _ (by rw [aConfig]; exact A.config.1.2.2.1)
  have epochSize : UInt64.ofNat (d.inputs.acct Start.epoch).data.size = Rec.Epoch.size :=
    exactly _ _ (by rw [aEpoch]; exact A.blank.2.2.1)
  have writable : ∀ i : Fin 6, d.inputs.key i ∈ [d.config.key, d.epoch.key] → d.inputs.writable i = true :=
    fun i listed => ((saw d).writable i).trans (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with h | h
      · rw [h]
        exact A.writable.1
      · rw [h]
        exact A.writable.2)
  refine List.forall_mem_cons.2 ⟨
    { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
      writable := fun _ => writable _ (kConfig ▸ List.mem_cons_self ..)
      owner := by
        change (d.inputs.acct Start.config).owner = d.inputs.pid
        rw [aConfig, program]
        exact A.config.1.2.1
      minSize := fun _ => by
        change Rec.Reward.size ≤ UInt64.ofNat (d.inputs.acct Start.config).data.size
        rw [configSize]
        exact UInt64.le_refl _
      tag := fun _ _ h => by
        cases h
        rw [aConfig]
        exact A.config.1.2.2.2
      lamports := fun _ => by
        rw [aConfig]
        exact A.config.1.1
      exactSize := fun _ h => by
        cases h
        exact configSize },
    List.forall_mem_cons.2 ⟨
    { signer := fun _ => ((saw d).signer _).trans (decide_eq_true (kEpoch ▸ A.signed)),
      magic := fun _ _ h => (nomatch h)
      writable := fun _ => writable _ (kEpoch ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      owner := by
        change (d.inputs.acct Start.epoch).owner = d.inputs.pid
        rw [aEpoch, program]
        exact A.blank.2.1
      minSize := fun _ => by
        change Rec.Epoch.size ≤ UInt64.ofNat (d.inputs.acct Start.epoch).data.size
        rw [epochSize]
        exact UInt64.le_refl _
      tag := fun _ _ h => by
        cases h
        rw [aEpoch]
        exact A.blank.2.2.2
      lamports := fun _ => by
        rw [aEpoch]
        exact A.blank.1
      exactSize := fun _ h => by
        cases h
        exact epochSize },
    List.forall_mem_cons.2 ⟨
    { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
      writable := fun h => (nomatch h)
      owner := by
        change (d.inputs.acct Start.quoteVault).owner = d.inputs.key Start.token
        rw [aVault, kToken, A.accounts.2.2]
        exact A.vault.2.1
      minSize := fun _ => by
        change 165 ≤ UInt64.ofNat (d.inputs.acct Start.quoteVault).data.size
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (small d _), aVault]
        exact A.vault.2.2
      lamports := fun _ => by
        rw [aVault]
        exact A.vault.1
      exactSize := fun _ h => (nomatch h) },
    fun _ none => (nomatch none)⟩⟩⟩

theorem works : Works := by
  intro d A
  have address : startAuthority.matchesPda d.inputs = true := by
    obtain ⟨bump, found⟩ := A.authority
    refine (startAuthority.matchesPda_iff d.inputs).mpr ?_
    have same : startAuthority.canonical d.inputs = some (pubkeyToBytes d.authority.key, bump) :=
      (search d).trans found
    have eq : startAuthority.bump d.inputs = bump := by
      unfold PdaCheck.bump
      rw [same]
      rfl
    rw [eq]
    exact same
  obtain ⟨b, computed⟩ := plan_ok A
  exact d.meets_pda_routed startEpoch routed (fun _ => start_safe _ _) (fun _ => start_bounded _ _)
    (fun _ _ _ _ => rfl) (fun _ p listed => by
      obtain rfl := List.mem_singleton.mp listed
      decide)
    (show (1 : UInt64).toNat ≤ d.ix.size from d.opcode.1)
    ⟨A.count, A.distinct, sat_ok A, _, b, read_ok A, computed⟩ ⟨trivial, trivial, trivial, trivial⟩ address

theorem all : Promises :=
  ⟨onlyIf, works, sellsOnlyWhatIsThere, opensTheNextEpoch, nothingElseChanges, noReserveOnlyWhenOver, feesComeFirst⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.StartEpoch."

end Percolator.Reward.Proofs.StartEpoch
