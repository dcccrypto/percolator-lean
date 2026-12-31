import Percolator.Reward.Proofs.HistoryBooks

/-!
# Percolator.Reward.Proofs.HistoryCounts

`InitReward`, `StartEpoch` and `SettleEpoch` keep the books.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {pid : Pubkey}

/-- A record of one kind is none of another. -/
theorem other_kind {a : ChainAcct} {s s' : UInt64} {t t' : UInt32} (is : IsRecord a pid s t) (ne : t ≠ t') :
    ¬ IsRecord a pid s' t' := fun also => ne (one_kind is also)

/-- Every account that is not written is calm: a foreign one by the zero rule, one of the program by what the op leaves.
-/
theorem outside {c c' : Chain} {written : List Pubkey} (books : Books pid c) (zeroed : Blank pid c c')
    (rest : ∀ k, k ∉ written → (c.acctOrEmpty k).owner = pid → Only c c' k) : Outside pid c c' written := by
  refine ⟨fun k free => ?_, books.live⟩
  by_cases own : (c.acctOrEmpty k).owner = pid
  · exact (rest k free own).calm (books.live k)
  · exact calm_foreign own zeroed

theorem div_add_div (a b c : Nat) : a / c + b / c ≤ (a + b) / c := by
  rcases Nat.eq_zero_or_pos c with rfl | positive
  · simp only [Nat.div_zero, Nat.add_zero, Nat.le_refl]
  refine (Nat.le_div_iff_mul_le positive).mpr ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)

/-- Parts of a pot, each rounded down, are together no more than the part of all the bids at once. -/
theorem sum_parts (pot all : Nat) (bids : List Nat) :
    (bids.map fun a => pot * a / all).sum ≤ pot * bids.sum / all := by
  induction bids with
  | nil => exact Nat.zero_le _
  | cons a bids ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (div_add_div ..)

/-- The receipts of one epoch are owed no more than the part that its counted bids take of the pot. -/
theorem owed_epoch {c : Chain} {e : Pubkey} {rs : List Pubkey} (same : ∀ r ∈ rs, (bidAt c r).epochAcc = e)
    (most : said c rs ≤ (epochAt c e).totalBids.toNat) : owedTo c rs ≤
      (epochAt c e).pot.toNat * (epochAt c e).totalBids.toNat /
        ((epochAt c e).totalBids.toNat + (epochAt c e).virtBids.toNat) := by
  have parts : owedTo c rs = ((rs.map fun r => (bidAt c r).amount.toNat).map fun a => (epochAt c e).pot.toNat * a /
      ((epochAt c e).totalBids.toNat + (epochAt c e).virtBids.toNat)).sum := by
    unfold owedTo
    rw [List.map_map]
    refine congrArg _ (List.map_congr_left fun r member => ?_)
    unfold share
    dsimp only [Function.comp]
    rw [same r member]
  rw [parts]
  exact Nat.le_trans (sum_parts ..) (Nat.div_le_div_right (Nat.mul_le_mul_left _ most))

theorem owedTo_split (c : Chain) (rs : List Pubkey) (p : Pubkey → Bool) :
    owedTo c rs = owedTo c (rs.filter p) + owedTo c (rs.filter fun r => !p r) := by
  unfold owedTo
  rw [← List.sum_append_nat, ← List.map_append]
  exact ((List.filter_append_perm p rs).map _).sum_nat.symm

/-- `InitReward`: one blank account becomes a config. -/
theorem books_init (d : Audit.InitReward.Call) (ok : d.ok) (books : Books d.pid d.c)
    (zeroed : Blank d.pid d.c d.committed) : Books d.pid d.committed := by
  have only := InitReward.nothingElseChanges d ok
  have once := InitReward.setUpOnce d ok
  obtain ⟨bump, -, bytes⟩ := InitReward.configRecords d ok
  have new := (init_record d ok bump bytes).1
  have blank : byteArrayReadU32 (d.c.acctOrEmpty d.config.key).data 0 = 0 := once.2.2.2.2
  have noKind : ∀ (size : UInt64) (tag : UInt32), tag ≠ 0 →
      ¬ IsRecord (d.c.acctOrEmpty d.config.key) d.pid size tag := fun _ _ ne is => ne (is.2.2.2.symm.trans blank)
  have out : Outside d.pid d.c d.committed [d.config.key] := outside books zeroed fun k free _ =>
    .same (only.2.1 k free)
  have free : ∀ k, k ≠ d.config.key → k ∉ [d.config.key] := fun k ne h => ne (List.mem_singleton.mp h)
  have bids : ∀ r, (IsBid d.committed d.pid r ↔ IsBid d.c d.pid r) ∧
      (IsBid d.c d.pid r → r ≠ d.config.key ∧ bidAt d.committed r = bidAt d.c r) := fun r => by
    by_cases isConfig : r = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind new (by decide)), fun is => absurd is (noKind _ _ (by decide))⟩,
        fun is => absurd is (noKind _ _ (by decide))⟩
    have at_ := out.bid (free r isConfig)
    exact ⟨at_.1, fun is => ⟨isConfig, at_.2 is⟩⟩
  have epochs : ∀ e, (IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e) ∧
      (IsEpoch d.c d.pid e → epochAt d.committed e = epochAt d.c e) := fun e => by
    by_cases isConfig : e = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind new (by decide)), fun is => absurd is (noKind _ _ (by decide))⟩,
        fun is => absurd is (noKind _ _ (by decide))⟩
    exact out.epoch (free e isConfig)
  have rewards : ∀ g, IsReward d.c d.pid g → IsReward d.committed d.pid g ∧ rewardAt d.committed g = rewardAt d.c g :=
    fun g is => by
    have at_ := out.reward (free g fun h => noKind _ _ (by decide) (h ▸ is))
    exact ⟨at_.1.mpr is, at_.2 is⟩
  refine ⟨fun k is => ?_, fun r is => ?_, fun e is => ?_, fun e is => ?_, fun g is => ?_, fun e is open_ => ?_,
    fun g is running => ?_, fun e is => ?_, fun r is => ?_⟩
  · by_cases isConfig : k = d.config.key
    · subst isConfig
      exact new.1
    have calm := out.calm k (free k isConfig)
    exact (calm.stays (calm.back is)).2.2
  · have was := (bids r).1.mp is
    obtain ⟨home, cfg⟩ := books.home r was
    rw [((bids r).2 was).2, (epochs _).2 home]
    exact ⟨(epochs _).1.mpr home, cfg⟩
  · have was := (epochs e).1.mp is
    rw [(epochs e).2 was]
    exact (rewards _ (books.reward e was)).1
  · have was := (epochs e).1.mp is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e was
    have same : said d.committed rs = said d.c rs :=
      said_congr fun r member => ((bids r).2 ((exact_ r).mp member).1).2
    refine ⟨rs, nodup, fun r => ⟨fun member => ?_, fun h => ?_⟩, ?_, ?_⟩
    · obtain ⟨bid, at_⟩ := (exact_ r).mp member
      exact ⟨(bids r).1.mpr bid, by rw [((bids r).2 bid).2]; exact at_⟩
    · have bid := (bids r).1.mp h.1
      exact (exact_ r).mpr ⟨bid, (((bids r).2 bid).2) ▸ h.2⟩
    · rw [(epochs e).2 was, same]
      exact most
    · rw [(epochs e).2 was, same]
      exact all
  · by_cases isConfig : g = d.config.key
    · subst isConfig
      intro rs each
      have none : rs = [] := List.eq_nil_iff_forall_not_mem.mpr fun r member => by
        obtain ⟨bid, cfg, -, -⟩ := each.2 r member
        have was := (bids r).1.mp bid
        obtain ⟨home, same⟩ := books.home r was
        have reward := books.reward _ home
        rw [same, ← ((bids r).2 was).2, cfg] at reward
        exact noKind _ _ (by decide) reward
      rw [none]
      exact Nat.zero_le _
    have was := (out.reward (free g isConfig)).1.mp is
    refine owed_same books was (by rw [(rewards g was).2]) fun r h => ?_
    have bidBefore := (bids r).1.mp h.1
    have sameBid := ((bids r).2 bidBefore).2
    have home := (books.home r bidBefore).1
    have sameEpoch := (epochs _).2 home
    refine ⟨⟨bidBefore, sameBid ▸ h.2.1, home, ?_⟩, share_same sameBid sameEpoch⟩
    have settled := h.2.2.2
    rwa [sameBid, sameEpoch] at settled
  · have was := (epochs e).1.mp is
    rw [(epochs e).2 was] at open_ ⊢
    rw [(rewards _ (books.reward e was)).2]
    exact books.running e was open_
  · by_cases isConfig : g = d.config.key
    · subst isConfig
      refine absurd ?_ running
      unfold rewardAt
      rw [(init_record d ok bump bytes).2]
      exact record_zeros ..
    have was := (out.reward (free g isConfig)).1.mp is
    rw [(rewards g was).2] at running ⊢
    obtain ⟨isE, cfg, open_⟩ := books.current g was running
    rw [(epochs _).2 isE]
    exact ⟨(epochs _).1.mpr isE, cfg, open_⟩
  · have was := (epochs e).1.mp is
    rw [(epochs e).2 was]
    exact books.fits e was
  · have was := (bids r).1.mp is
    rw [((bids r).2 was).2, (epochs _).2 (books.home r was).1]
    exact books.stamped r was

/-- `Collect`: no account of the program changes but for lamports it does not lose. -/
theorem books_collect (d : Audit.Collect.Call) (ok : d.ok) (inv : Inv d.pid d.c)
    (books : Books d.pid d.c) (zeroed : Blank d.pid d.c d.committed) : Books d.pid d.committed := by
  refine books_calm books fun k => ?_
  by_cases own : (d.c.acctOrEmpty k).owner = d.pid
  case neg => exact calm_foreign own zeroed
  exact (collect_rest d ok inv k own).calm (books.live k)

/-- `StartEpoch`: a new epoch without bids for a reward that has no epoch running. -/
theorem books_start (d : Audit.StartEpoch.Call) (ok : d.ok) (books : Books d.pid d.c)
    (zeroed : Blank d.pid d.c d.committed) : Books d.pid d.committed := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have changes := StartEpoch.nothingElseChanges d ok
  have opened := StartEpoch.opensTheNextEpoch d ok
  have sells := StartEpoch.sellsOnlyWhatIsThere d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok changes.2.2.1.1).symm
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok opened.2.1).symm
  have configNew : IsReward d.committed d.pid d.config.key := by
    unfold IsReward
    rw [configNow]
    exact changes.2.2.1
  have epochNew : IsEpoch d.committed d.pid d.epoch.key := by
    unfold IsEpoch
    rw [epochNow]
    exact opened.2
  have epochIs : epochAt d.committed d.epoch.key = d.epoch.after := by
    unfold epochAt
    rw [epochNow]
    rfl
  have configIs : rewardAt d.committed d.config.key = d.config.after := by
    unfold rewardAt
    rw [configNow]
    rfl
  have configOld : IsReward d.c d.pid d.config.key := allowed.config.1
  have blank : IsRecord (d.c.acctOrEmpty d.epoch.key) d.pid Rec.Epoch.size 0 := allowed.blank
  have noEpoch : ¬ IsEpoch d.c d.pid d.epoch.key := fun is => absurd (one_kind blank is) (by decide)
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] := outside books zeroed fun k free own => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact start_rest d ok k free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → k ∉ [d.config.key, d.epoch.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  -- the bids are those of before
  have bids : ∀ r, IsBid d.committed d.pid r ↔ IsBid d.c d.pid r := fun r => by
    by_cases isConfig : r = d.config.key
    · subst isConfig
      exact ⟨fun is => absurd (one_kind configNew is) (by decide),
        fun is => absurd (one_kind configOld is) (by decide)⟩
    by_cases isEpoch : r = d.epoch.key
    · subst isEpoch
      exact ⟨fun is => absurd (one_kind epochNew is) (by decide),
        fun is => absurd (one_kind blank is) (by decide)⟩
    exact (out.bid (free r isConfig isEpoch)).1
  have bidSame : ∀ r, IsBid d.c d.pid r → bidAt d.committed r = bidAt d.c r := fun r is =>
    (out.bid (free r (fun h => absurd (one_kind configOld (h ▸ is)) (by decide))
      (fun h => absurd (one_kind blank (h ▸ is)) (by decide)))).2 is
  -- the epochs are those of before and the new one
  have epochs : ∀ e, e ≠ d.epoch.key → (IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e) ∧
      (IsEpoch d.c d.pid e → epochAt d.committed e = epochAt d.c e) := fun e isEpoch => by
    by_cases isConfig : e = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd (one_kind configNew is) (by decide),
        fun is => absurd (one_kind configOld is) (by decide)⟩,
        fun is => absurd (one_kind configOld is) (by decide)⟩
    exact out.epoch (free e isConfig isEpoch)
  have rewards : ∀ g, IsReward d.c d.pid g → IsReward d.committed d.pid g ∧
      (g ≠ d.config.key → rewardAt d.committed g = rewardAt d.c g) := fun g is => by
    by_cases isConfig : g = d.config.key
    · subst isConfig
      exact ⟨configNew, fun h => absurd rfl h⟩
    have isEpoch : g ≠ d.epoch.key := fun h => absurd (one_kind blank (h ▸ is)) (by decide)
    have at_ := out.reward (free g isConfig isEpoch)
    exact ⟨at_.1.mpr is, fun _ => at_.2 is⟩
  have noBids : ∀ r, IsBid d.c d.pid r → (bidAt d.c r).epochAcc ≠ d.epoch.key := fun r is same =>
    noEpoch (same ▸ (books.home r is).1)
  refine ⟨fun k is => ?_, fun r is => ?_, fun e is => ?_, fun e is => ?_, fun g is => ?_, fun e is open_ => ?_,
    fun g is running => ?_, fun e is => ?_, fun r is => ?_⟩
  · by_cases isConfig : k = d.config.key
    · subst isConfig
      rw [configNow]
      exact changes.2.2.1.1
    by_cases isEpoch : k = d.epoch.key
    · subst isEpoch
      rw [epochNow]
      exact opened.2.1
    have calm := out.calm k (free k isConfig isEpoch)
    exact (calm.stays (calm.back is)).2.2
  · have was := (bids r).mp is
    obtain ⟨home, cfg⟩ := books.home r was
    have other : (bidAt d.c r).epochAcc ≠ d.epoch.key := noBids r was
    rw [bidSame r was, (epochs _ other).2 home]
    exact ⟨(epochs _ other).1.mpr home, cfg⟩
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochIs, opened.1]
      exact configNew
    have was := (epochs e isEpoch).1.mp is
    rw [(epochs e isEpoch).2 was]
    exact (rewards _ (books.reward e was)).1
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      refine ⟨[], List.nodup_nil, fun r => ⟨fun h => (nomatch h), fun h => ?_⟩, Nat.zero_le _, fun _ => ?_⟩
      · have was := (bids r).mp h.1
        exact absurd ((bidSame r was) ▸ h.2) (noBids r was)
      · rw [epochIs, opened.1]
        rfl
    have was := (epochs e isEpoch).1.mp is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e was
    have same : said d.committed rs = said d.c rs := said_congr fun r member => bidSame r ((exact_ r).mp member).1
    refine ⟨rs, nodup, fun r => ⟨fun member => ?_, fun h => ?_⟩, ?_, ?_⟩
    · obtain ⟨bid, at_⟩ := (exact_ r).mp member
      exact ⟨(bids r).mpr bid, by rw [bidSame r bid]; exact at_⟩
    · have bid := (bids r).mp h.1
      exact (exact_ r).mpr ⟨bid, (bidSame r bid) ▸ h.2⟩
    · rw [(epochs e isEpoch).2 was, same]
      exact most
    · rw [(epochs e isEpoch).2 was, same]
      exact all
  · have was : IsReward d.c d.pid g := by
      by_cases isConfig : g = d.config.key
      · exact isConfig ▸ configOld
      by_cases isEpoch : g = d.epoch.key
      · exact absurd (isEpoch ▸ is) (other_kind epochNew (by decide))
      exact (out.reward (free g isConfig isEpoch)).1.mp is
    refine owed_same books was ?_ fun r h => ?_
    · by_cases isConfig : g = d.config.key
      · subst isConfig
        rw [configIs, changes.1]
        rfl
      rw [(rewards g was).2 isConfig]
    have bidBefore := (bids r).mp h.1
    have sameBid := bidSame r bidBefore
    have home := (books.home r bidBefore).1
    have other : (bidAt d.c r).epochAcc ≠ d.epoch.key := noBids r bidBefore
    have sameEpoch := (epochs _ other).2 home
    refine ⟨⟨bidBefore, sameBid ▸ h.2.1, home, ?_⟩, share_same sameBid sameEpoch⟩
    have settled := h.2.2.2
    rwa [sameBid, sameEpoch] at settled
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      have cfg : (epochAt d.committed d.epoch.key).cfg = d.config.key := by rw [epochIs, opened.1]
      rw [cfg, configIs]
      refine ⟨by rw [changes.1], fun zero => ?_, ?_⟩
      · have pot := sells.1
        rw [zero] at pot
        have := allowed.pot.2.2.2.1
        change 0 = d.pot at pot
        omega
      · rw [epochIs, opened.1]
        change 0 + (UInt64.ofNat d.virtBids).toNat < 2 ^ 64
        rw [Nat.zero_add]
        exact UInt64.toNat_lt _
    have was := (epochs e isEpoch).1.mp is
    rw [(epochs e isEpoch).2 was] at open_ ⊢
    obtain ⟨current, quote, room⟩ := books.running e was open_
    have other : (epochAt d.c e).cfg ≠ d.config.key := fun h => by
      rw [h] at quote
      exact quote allowed.config.2
    rw [(rewards _ (books.reward e was)).2 other]
    exact ⟨current, quote, room⟩
  · by_cases isConfig : g = d.config.key
    · subst isConfig
      have at_ : (rewardAt d.committed d.config.key).activeEpochAcc = d.epoch.key := by
        rw [configIs, changes.1]
      rw [at_]
      refine ⟨epochNew, ?_, ?_⟩
      · rw [epochIs, opened.1]
      · rw [epochIs, opened.1]
    have was : IsReward d.c d.pid g := by
      by_cases isEpoch : g = d.epoch.key
      · exact absurd (isEpoch ▸ is) (other_kind epochNew (by decide))
      exact (out.reward (free g isConfig isEpoch)).1.mp is
    rw [(rewards g was).2 isConfig] at running ⊢
    obtain ⟨isE, cfg, open_⟩ := books.current g was running
    have other : (rewardAt d.c g).activeEpochAcc ≠ d.epoch.key := fun h => noEpoch (h ▸ isE)
    rw [(epochs _ other).2 isE]
    exact ⟨(epochs _ other).1.mpr isE, cfg, open_⟩
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochIs, opened.1]
      change 0 + (UInt64.ofNat d.virtBids).toNat < 2 ^ 64
      rw [Nat.zero_add]
      exact UInt64.toNat_lt _
    have was := (epochs e isEpoch).1.mp is
    rw [(epochs e isEpoch).2 was]
    exact books.fits e was
  · have was := (bids r).mp is
    rw [bidSame r was, (epochs _ (noBids r was)).2 (books.home r was).1]
    exact books.stamped r was

/-- `SettleEpoch`: the running epoch is settled, and its reward has none running. -/
theorem books_settle (d : Audit.SettleEpoch.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId)
    (books : Books d.pid d.c) (zeroed : Blank d.pid d.c d.committed) : Books d.pid d.committed := by
  have allowed := SettleEpoch.onlyIf d ok
  have changes := SettleEpoch.nothingElseChanges d ok
  have settles := SettleEpoch.settlesTheEpoch d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new :=
    (d.after_survivor ok changes.2.2.1.1).symm
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok settles.2.2.1).symm
  have configNew : IsReward d.committed d.pid d.config.key := by
    unfold IsReward
    rw [configNow]
    exact changes.2.2.1
  have epochNew : IsEpoch d.committed d.pid d.epoch.key := by
    unfold IsEpoch
    rw [epochNow]
    exact settles.2.2
  have epochIs : epochAt d.committed d.epoch.key = d.epoch.after := by
    unfold epochAt
    rw [epochNow]
    rfl
  have configIs : rewardAt d.committed d.config.key = d.config.after := by
    unfold rewardAt
    rw [configNow]
    rfl
  have configOld : IsReward d.c d.pid d.config.key := allowed.config.1
  have epochOld : IsEpoch d.c d.pid d.epoch.key := allowed.epoch.1
  have before : epochAt d.c d.epoch.key = d.epoch.before := rfl
  have settled : (epochAt d.committed d.epoch.key).settled = 1 := by rw [epochIs, settles.1]
  have counted : (epochAt d.committed d.epoch.key).totalBids = (epochAt d.c d.epoch.key).totalBids := by
    rw [epochIs, settles.1, before]
  have cfg : (epochAt d.committed d.epoch.key).cfg = (epochAt d.c d.epoch.key).cfg := by
    rw [epochIs, settles.1, before]
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] := outside books zeroed fun k free own => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact settle_rest d ok program k own free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → k ∉ [d.config.key, d.epoch.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have bids : ∀ r, (IsBid d.committed d.pid r ↔ IsBid d.c d.pid r) ∧
      (IsBid d.c d.pid r → bidAt d.committed r = bidAt d.c r) := fun r => by
    by_cases isConfig : r = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind configNew (by decide)),
        fun is => absurd is (other_kind configOld (by decide))⟩, fun is => absurd is (other_kind configOld (by decide))⟩
    by_cases isEpoch : r = d.epoch.key
    · subst isEpoch
      exact ⟨⟨fun is => absurd is (other_kind epochNew (by decide)),
        fun is => absurd is (other_kind epochOld (by decide))⟩, fun is => absurd is (other_kind epochOld (by decide))⟩
    exact out.bid (free r isConfig isEpoch)
  have epochs : ∀ e, e ≠ d.epoch.key → (IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e) ∧
      (IsEpoch d.c d.pid e → epochAt d.committed e = epochAt d.c e) := fun e isEpoch => by
    by_cases isConfig : e = d.config.key
    · subst isConfig
      exact ⟨⟨fun is => absurd is (other_kind configNew (by decide)),
        fun is => absurd is (other_kind configOld (by decide))⟩, fun is => absurd is (other_kind configOld (by decide))⟩
    exact out.epoch (free e isConfig isEpoch)
  have epochsAll : ∀ e, IsEpoch d.committed d.pid e ↔ IsEpoch d.c d.pid e := fun e => by
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      exact ⟨fun _ => epochOld, fun _ => epochNew⟩
    exact (epochs e isEpoch).1
  have rewards : ∀ g, IsReward d.c d.pid g → IsReward d.committed d.pid g ∧
      (g ≠ d.config.key → rewardAt d.committed g = rewardAt d.c g) := fun g is => by
    by_cases isConfig : g = d.config.key
    · subst isConfig
      exact ⟨configNew, fun h => absurd rfl h⟩
    have isEpoch : g ≠ d.epoch.key := fun h => other_kind epochOld (by decide) (h ▸ is)
    have at_ := out.reward (free g isConfig isEpoch)
    exact ⟨at_.1.mpr is, fun _ => at_.2 is⟩
  have homeSame : ∀ e, IsEpoch d.c d.pid e → (epochAt d.committed e).cfg = (epochAt d.c e).cfg ∧
      (epochAt d.committed e).totalBids = (epochAt d.c e).totalBids := fun e is => by
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      exact ⟨cfg, counted⟩
    rw [(epochs e isEpoch).2 is]
    exact ⟨rfl, rfl⟩
  refine ⟨fun k is => ?_, fun r is => ?_, fun e is => ?_, fun e is => ?_, fun g is => ?_, fun e is open_ => ?_,
    fun g is running => ?_, fun e is => ?_, fun r is => ?_⟩
  · by_cases isConfig : k = d.config.key
    · subst isConfig
      exact configNew.1
    by_cases isEpoch : k = d.epoch.key
    · subst isEpoch
      exact epochNew.1
    have calm := out.calm k (free k isConfig isEpoch)
    exact (calm.stays (calm.back is)).2.2
  · have was := (bids r).1.mp is
    obtain ⟨home, same⟩ := books.home r was
    rw [(bids r).2 was, (homeSame _ home).1]
    exact ⟨(epochsAll _).mpr home, same⟩
  · have was := (epochsAll e).mp is
    rw [(homeSame e was).1]
    exact (rewards _ (books.reward e was)).1
  · have was := (epochsAll e).mp is
    obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e was
    have same : said d.committed rs = said d.c rs :=
      said_congr fun r member => (bids r).2 ((exact_ r).mp member).1
    refine ⟨rs, nodup, fun r => ⟨fun member => ?_, fun h => ?_⟩, ?_, fun open_ => ?_⟩
    · obtain ⟨bid, at_⟩ := (exact_ r).mp member
      exact ⟨(bids r).1.mpr bid, by rw [(bids r).2 bid]; exact at_⟩
    · have bid := (bids r).1.mp h.1
      exact (exact_ r).mpr ⟨bid, ((bids r).2 bid) ▸ h.2⟩
    · rw [(homeSame e was).2, same]
      exact most
    · by_cases isEpoch : e = d.epoch.key
      · subst isEpoch
        rw [settled] at open_
        exact absurd open_ (by decide)
      rw [(epochs e isEpoch).2 was] at open_
      rw [(homeSame e was).2, same]
      exact all open_
  · have was : IsReward d.c d.pid g := by
      by_cases isConfig : g = d.config.key
      · exact isConfig ▸ configOld
      by_cases isEpoch : g = d.epoch.key
      · exact absurd (isEpoch ▸ is) (other_kind epochNew (by decide))
      exact (out.reward (free g isConfig isEpoch)).1.mp is
    intro rs each
    have back : ∀ r, Payable d.committed d.pid g r → IsBid d.c d.pid r ∧ bidAt d.committed r = bidAt d.c r ∧
        (bidAt d.c r).cfg = g ∧ IsEpoch d.c d.pid (bidAt d.c r).epochAcc := fun r h => by
      have bidBefore := (bids r).1.mp h.1
      have sameBid := (bids r).2 bidBefore
      exact ⟨bidBefore, sameBid, sameBid ▸ h.2.1, (books.home r bidBefore).1⟩
    have older : ∀ r, Payable d.committed d.pid g r → (bidAt d.c r).epochAcc ≠ d.epoch.key →
        Payable d.c d.pid g r ∧ share d.committed r = share d.c r := fun r h ne => by
      obtain ⟨bidBefore, sameBid, cfg_, home⟩ := back r h
      have sameEpoch := (epochs _ ne).2 home
      refine ⟨⟨bidBefore, cfg_, home, ?_⟩, share_same sameBid sameEpoch⟩
      have settled_ := h.2.2.2
      rwa [sameBid, sameEpoch] at settled_
    by_cases isConfig : g = d.config.key
    case neg =>
      refine owed_same books was (by rw [(rewards g was).2 isConfig]) (fun r h => older r h fun same => ?_) rs each
      obtain ⟨bidBefore, -, cfg_, -⟩ := back r h
      have home := (books.home r bidBefore).2
      rw [same, before, allowed.epoch.2.1, cfg_] at home
      exact isConfig home.symm
    subst isConfig
    let p : Pubkey → Bool := fun r => decide ((bidAt d.c r).epochAcc = d.epoch.key)
    have old : owedTo d.committed (rs.filter fun r => !p r) ≤ d.config.before.pendingClaims.toNat := by
      have each_ : ∀ r ∈ rs.filter fun r => !p r, Payable d.c d.pid d.config.key r ∧
          share d.committed r = share d.c r := fun r member => by
        obtain ⟨listed, ne⟩ := List.mem_filter.mp member
        exact older r (each.2 r listed) fun same => by
          simp only [p, same, decide_true, Bool.not_true, Bool.false_eq_true] at ne
      have shares : owedTo d.committed (rs.filter fun r => !p r) = owedTo d.c (rs.filter fun r => !p r) := by
        unfold owedTo
        rw [List.map_congr_left fun r member => (each_ r member).2]
      rw [shares]
      exact books.owed _ was _ ⟨each.1.filter _, fun r member => (each_ r member).1⟩
    have new : owedTo d.committed (rs.filter p) ≤ d.paid := by
      have listed : ∀ r ∈ rs.filter p, IsBid d.c d.pid r ∧ bidAt d.committed r = bidAt d.c r ∧
          (bidAt d.c r).epochAcc = d.epoch.key := fun r member => by
        obtain ⟨member_, here⟩ := List.mem_filter.mp member
        obtain ⟨bidBefore, sameBid, -, -⟩ := back r (each.2 r member_)
        exact ⟨bidBefore, sameBid, of_decide_eq_true here⟩
      obtain ⟨all, -, exact_, most, -⟩ := books.counted _ epochOld
      have within : said d.c (rs.filter p) ≤ d.epoch.before.totalBids.toNat :=
        Nat.le_trans (said_le (each.1.filter _) fun r member =>
          (exact_ r).mpr ⟨(listed r member).1, (listed r member).2.2⟩) most
      have same : said d.committed (rs.filter p) = said d.c (rs.filter p) :=
        said_congr fun r member => (listed r member).2.1
      have bound := owed_epoch (c := d.committed) (e := d.epoch.key) (rs := rs.filter p)
        (fun r member => by rw [(listed r member).2.1]; exact (listed r member).2.2)
        (by rw [same, counted]; exact within)
      rw [epochIs, settles.1] at bound
      exact bound
    have pending : (rewardAt d.committed d.config.key).pendingClaims.toNat =
        d.config.before.pendingClaims.toNat + d.paid := by
      rw [configIs]
      exact (SettleEpoch.potIsShared d ok).2.1
    rw [owedTo_split d.committed rs p, pending]
    omega
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [settled] at open_
      exact absurd open_ (by decide)
    have was := (epochsAll e).mp is
    rw [(epochs e isEpoch).2 was] at open_ ⊢
    obtain ⟨current, quote, room⟩ := books.running e was open_
    have other : (epochAt d.c e).cfg ≠ d.config.key := fun h => by
      rw [h] at current
      exact isEpoch (current.symm.trans allowed.config.2.2)
    rw [(rewards _ (books.reward e was)).2 other]
    exact ⟨current, quote, room⟩
  · by_cases isConfig : g = d.config.key
    · subst isConfig
      refine absurd ?_ running
      rw [configIs, changes.1]
    have was : IsReward d.c d.pid g := by
      by_cases isEpoch : g = d.epoch.key
      · exact absurd (isEpoch ▸ is) (other_kind epochNew (by decide))
      exact (out.reward (free g isConfig isEpoch)).1.mp is
    rw [(rewards g was).2 isConfig] at running ⊢
    obtain ⟨isE, cfg_, open_⟩ := books.current g was running
    have other : (rewardAt d.c g).activeEpochAcc ≠ d.epoch.key := fun h => by
      rw [h, before, allowed.epoch.2.1] at cfg_
      exact isConfig cfg_.symm
    rw [(epochs _ other).2 isE]
    exact ⟨(epochs _ other).1.mpr isE, cfg_, open_⟩
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochIs, settles.1]
      exact books.fits _ epochOld
    have was := (epochsAll e).mp is
    rw [(epochs e isEpoch).2 was]
    exact books.fits e was
  · have was := (bids r).1.mp is
    have stamped := books.stamped r was
    rw [(bids r).2 was]
    by_cases isEpoch : (bidAt d.c r).epochAcc = d.epoch.key
    · rw [isEpoch] at stamped ⊢
      rw [epochIs, settles.1]
      exact stamped
    rw [(epochs _ isEpoch).2 (books.home r was).1]
    exact stamped

end Percolator.Reward.Proofs.History
