import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardLedgerInit
import Percolator.Reward.Proofs.RewardLedgerStart
import Percolator.Reward.Proofs.RewardLedgerBid
import Percolator.Reward.Proofs.RewardLedgerSettle

/-!
# Percolator.Reward.Proofs.RewardLedgerSteps

Reachable-state ledger induction (`RewardLedgerReachable`) and concrete Genesis non-vacuity
witness (`RewardLedgerReachableNV`) directly over REAL compiled `Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-! ### 1. Pure List & Sum Helpers -/

theorem list_le_sum_of_mem {α : Type} {f : α → Nat} :
    ∀ {l : List α} {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hMem
    · omega
    · have ih := list_le_sum_of_mem (f := f) hMem
      omega

theorem list_sum_map_eq_of_forall {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → (l.map f).sum = (l.map g).sum
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h x List.mem_cons_self, list_sum_map_eq_of_forall fun a ha => h a (List.mem_cons_of_mem x ha)]

theorem list_sum_erase_eq {α : Type} [BEq α] [LawfulBEq α] {f : α → Nat} :
    ∀ {l : List α} {a : α}, a ∈ l → (l.map f).sum = f a + ((l.erase a).map f).sum
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    cases hBeq : (x == a)
    · have hNe : x ≠ a := fun he => by
        subst he
        simp at hBeq
      have hMem : a ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hNe)
      simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have ih := list_sum_erase_eq (f := f) hMem
      omega
    · have hEq : x = a := eq_of_beq hBeq
      subst hEq
      simp [List.erase_cons_head]

theorem list_sum_update_nodup {α : Type} {f g : α → Nat} :
    ∀ {l : List α} {a : α}, l.Nodup → a ∈ l → (∀ x ∈ l, x ≠ a → g x = f x) →
      (l.map g).sum + f a = (l.map f).sum + g a
  | [], _, _, h, _ => nomatch h
  | x :: xs, a, hNd, hMem, hOther => by
    have ⟨hNotIn, hNdXs⟩ := List.nodup_cons.mp hNd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hMem with rfl | hInXs
    · have hEq : (xs.map g).sum = (xs.map f).sum :=
        list_sum_map_eq_of_forall fun y hy => hOther y (List.mem_cons_of_mem _ hy) (fun he => hNotIn (he ▸ hy))
      omega
    · have hNe : x ≠ a := fun he => hNotIn (he ▸ hInXs)
      have hx := hOther x List.mem_cons_self hNe
      have ih := list_sum_update_nodup (f := f) (g := g) hNdXs hInXs
        (fun y hy hne => hOther y (List.mem_cons_of_mem _ hy) hne)
      omega

theorem list_map_zero_of_sum_zero {α : Type} {f : α → Nat} :
    ∀ {l : List α}, (l.map f).sum = 0 → ∀ a ∈ l, f a = 0
  | [], _, _, h => nomatch h
  | x :: xs, h0, a, hMem => by
    simp only [List.map_cons, List.sum_cons] at h0
    rcases List.mem_cons.mp hMem with rfl | hIn
    · omega
    · exact list_map_zero_of_sum_zero (by omega) a hIn

theorem list_sum_zero_of_forall_zero {α : Type} {f : α → Nat} :
    ∀ {l : List α}, (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h x List.mem_cons_self, list_sum_zero_of_forall_zero fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem nodup_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α}, l.Nodup → (l.erase a).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, a, h => by
    have ⟨hNotIn, hNdXs⟩ := List.nodup_cons.mp h
    cases hBeq : (x == a)
    · simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨fun hIn => hNotIn (List.mem_of_mem_erase hIn), nodup_erase_of_nodup hNdXs⟩
    · have hEq : x = a := eq_of_beq hBeq
      subst hEq
      simpa [List.erase_cons_head] using hNdXs

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a b : α}
    (hb : b ∈ l) (hne : b ≠ a) : b ∈ l.erase a := by
  induction l with
  | nil => cases hb
  | cons x xs ih =>
    cases hBeq : (x == a)
    · simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hb with rfl | hIn
      · exact Or.inl rfl
      · exact Or.inr (ih hIn)
    · have hxa : x = a := eq_of_beq hBeq
      subst hxa
      simp only [List.erase_cons_head]
      exact (List.mem_cons.mp hb).resolve_left hne

theorem nodup_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.map_cons] at h
    have ⟨hNotIn, hNdXs⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hx => hNotIn (List.mem_map.mpr ⟨x, hx, rfl⟩), nodup_of_nodup_map f hNdXs⟩

theorem not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α}, l.Nodup → a ∉ l.erase a
  | [], _, _ => List.not_mem_nil
  | x :: xs, a, h => by
    have ⟨hNotIn, hNdXs⟩ := List.nodup_cons.mp h
    cases hBeq : (x == a)
    · have hNe : x ≠ a := fun he => by
        subst he
        simp at hBeq
      simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hNe, not_mem_erase_of_nodup hNdXs⟩
    · have hEq : x = a := eq_of_beq hBeq
      subst hEq
      simpa [List.erase_cons_head] using hNotIn

theorem tracked_mem_unique {tracked : List TrackedEpoch}
    (hNd : (tracked.map TrackedEpoch.epKey).Nodup) {te1 te2 : TrackedEpoch}
    (h1 : te1 ∈ tracked) (h2 : te2 ∈ tracked) (hEq : te1.epKey = te2.epKey) : te1 = te2 := by
  induction tracked with
  | nil => cases h1
  | cons x xs ih =>
    rw [List.map_cons] at hNd
    have ⟨hNotIn, hNdXs⟩ := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨te2, h2', hEq.symm⟩) hNotIn
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd (List.mem_map.mpr ⟨te1, h1', hEq⟩) hNotIn
      · exact ih hNdXs h1' h2'

/-! ### 2. Strengthened Inductive Invariant -/

/-- Internal induction strengthening of `RewardLedger` carrying `cfgKey ≠ quoteVault` and
    `165 ≤ quoteVault.data.size` so SPL token/mint accounts (`165`/`82`) never alias
    `RewardCfg` (`408`), `EpochState` (`112`), or `BidReceipt` (`120`). -/
def RewardLedgerStrong (c : Chain) (pid cfgKey : Pubkey) (tracked : List TrackedEpoch) : Prop :=
  RewardLedger c pid cfgKey tracked ∧
  ∃ cfg0, c.accts cfgKey = some cfg0 ∧
    cfgKey ≠ rewQuoteVault cfg0.data ∧
    165 ≤ (c.acctOrEmpty (rewQuoteVault cfg0.data)).data.size

theorem acctOrEmpty_eq_of_accts_eq {c c' : Chain} {k : Pubkey} (h : c'.accts k = c.accts k) :
    c'.acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [h]

theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

/-! ### 3. Step Preservation Lemmas (`Op 1`–`Op 4`) -/

theorem ledgerStrong_step_start {c c' : Chain} {pid cfgKey : Pubkey} {tracked : List TrackedEpoch}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hInv : RewardLedgerStrong c pid cfgKey tracked)
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardSplLive c ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hOk : rewardOk c pid ms sg ix = true) (hC' : c' = runReward c pid ms sg ix) :
    ∃ tracked', RewardLedgerStrong c' pid cfgKey tracked' := by
  subst hC'
  rcases hInv with ⟨⟨cfg0, hCfg0, hCfgOwn, hCfgSz, hMag0, hBm0, hMin0, hRLo, hRHi, hQVNeTE, hSolv0,
    hNdEp, hCfgNotEp, hQVNotEp, hNotRec, hEpOk, hActEx, hPendSum, hCov⟩,
    ⟨cfg0', hCfg0', hCfgNeQV, hQVSz⟩⟩
  cases hCfg0.symm.trans hCfg0'
  obtain ⟨epKey, cfg', ep', hNeCfgEp, hNeEpQV, hMag1Zero, hAct0, hCfgLk', hEpLk',
    hCfgOwn', hCfgSz', hMag', hBm', hMin', hRate', hQV', hTE', hPend', hActEp', hActPos', hSumEq,
    hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpQp', hEpTb', hEpCb', hEpCq', hFrame⟩ :=
    startEpoch_ledger_step S hLive.1 hPos hOp hHead hOk hCfg0 hCfgOwn hCfgSz hMin0 hRHi
  have hEpNotTracked : epKey ∉ tracked.map TrackedEpoch.epKey := by
    intro hIn
    obtain ⟨te, hTeIn, hTeKey⟩ := List.mem_map.mp hIn
    obtain ⟨e0, hELk, _, _, hEMag, _⟩ := hEpOk te hTeIn
    rw [← hTeKey, acctOrEmpty_of_some hELk] at hMag1Zero
    rw [hEMag] at hMag1Zero
    exact absurd hMag1Zero (by decide)
  have hRecNeEp : ∀ te ∈ tracked, ∀ rk ∈ te.liveRecs, rk ≠ epKey := by
    intro te hTeIn rk hRkIn hEq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hRecs, _⟩ := hEpOk te hTeIn
    obtain ⟨r0, hRLk, _, _, hRMag, _⟩ := hRecs rk hRkIn
    rw [← hEq, acctOrEmpty_of_some hRLk] at hMag1Zero
    change byteArrayReadU32 r0.data 0 = 0 at hMag1Zero
    change byteArrayReadU32 r0.data 0 = MAGIC_BID at hRMag
    rw [hRMag] at hMag1Zero
    exact absurd hMag1Zero (by decide)
  have hQVUnch : (runReward c pid ms sg ix).accts (rewQuoteVault cfg0.data) = c.accts (rewQuoteVault cfg0.data) :=
    hFrame _ hCfgNeQV.symm hNeEpQV.symm
  let newTe : TrackedEpoch := ⟨epKey, []⟩
  refine ⟨newTe :: tracked, ⟨⟨cfg', hCfgLk', hCfgOwn', hCfgSz', hMag'.trans hMag0,
    hBm' ▸ hBm0, hMin' ▸ hMin0, hRate' ▸ hRLo, hRate' ▸ hRHi,
    by
      rw [hQV', hTE']
      exact hQVNeTE,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨cfg', hCfgLk', hQV' ▸ hCfgNeQV, by
      rw [hQV', acctOrEmpty_eq_of_accts_eq hQVUnch]
      exact hQVSz⟩⟩⟩
  · rw [hQV', acctOrEmpty_eq_of_accts_eq hQVUnch, hPend']
    rw [hAct0] at hSolv0
    change (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat +
      (rewPendingClaims cfg0.data).toNat ≤ (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  · simp only [List.map_cons]
    exact List.nodup_cons.mpr ⟨hEpNotTracked, hNdEp⟩
  · simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨hNeCfgEp, hCfgNotEp⟩
  · rw [hQV']
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨hNeEpQV.symm, hQVNotEp⟩
  · intro te hTe
    rcases List.mem_cons.mp hTe with rfl | hIn
    · simp [newTe]
    · rw [hQV']
      exact hNotRec te hIn
  · intro te hTe
    rcases List.mem_cons.mp hTe with rfl | hIn
    · refine ⟨ep', hEpLk', hEpOwn', hEpSz', hEpMag', hEpCfg',
        (by
          rw [hEpSet']
          exact (by decide : (0 : UInt8) ≤ 1)),
        (by
          rw [hEpCb', hEpTb']
          exact (by decide : (0 : UInt64) ≤ 0)), ?_, List.nodup_nil,
        (fun _ h => False.elim (List.not_mem_nil h)), (by simp [newTe, hEpTb', hEpCb']),
        (fun h1 => by
          rw [hEpSet'] at h1
          cases h1),
        fun _ => ⟨hActEp'.symm, hActPos', hEpQp', hEpCb', hEpCq'⟩⟩
      -- Note: `totalBids + virtBids < 2^64` because `totalBids = 0`!
      rw [hEpTb']
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hLt := (epVirtBids ep'.data).toNat_lt
      omega
    · have hTeNeCfg : te.epKey ≠ cfgKey := fun he => hCfgNotEp (List.mem_map.mpr ⟨te, hIn, he⟩)
      have hTeNeEp : te.epKey ≠ epKey := fun he => hEpNotTracked (List.mem_map.mpr ⟨te, hIn, he⟩)
      have hTeUnch := hFrame te.epKey hTeNeCfg hTeNeEp
      obtain ⟨e0, hELk, hEOwn, hESz, hEMag, hECfg, hESetLe, hECbLe, hETbVb, hRNd, hRecs, hRSum, hSet1, hSet0⟩ :=
        hEpOk te hIn
      have hRkUnch : ∀ rk ∈ te.liveRecs, (runReward c pid ms sg ix).accts rk = c.accts rk := fun rk hRk =>
        hFrame rk (fun he => (hNotRec te hIn).1 (he ▸ hRk)) (hRecNeEp te hIn rk hRk)
      refine ⟨e0, hTeUnch.trans hELk, hEOwn, hESz, hEMag, hECfg, hESetLe, hECbLe, hETbVb, hRNd,
        fun rk hRk => by
          obtain ⟨r0, hRLk, hRest⟩ := hRecs rk hRk
          exact ⟨r0, (hRkUnch rk hRk).trans hRLk, hRest⟩,
        by
          rw [list_sum_map_eq_of_forall fun rk hRk => by rw [acctOrEmpty_eq_of_accts_eq (hRkUnch rk hRk)]]
          exact hRSum,
        fun h1 => by
          obtain ⟨hCqLe, hPaySum⟩ := hSet1 h1
          refine ⟨hCqLe, ?_⟩
          rw [list_sum_map_eq_of_forall fun rk hRk => by rw [acctOrEmpty_eq_of_accts_eq (hRkUnch rk hRk)]]
          exact hPaySum,
        fun h0 => absurd (hAct0 ▸ (hSet0 h0).2.1) (by decide)⟩
  · intro _
    refine ⟨newTe, List.mem_cons_self, hActEp'.symm, ?_⟩
    rw [acctOrEmpty_of_some hEpLk']
    exact hEpSet'
  · simp only [List.map_cons, List.sum_cons, newTe, acctOrEmpty_of_some hEpLk', hEpSet',
      show ((0 : UInt8) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hPend']
    have hEq : (tracked.map (fun te =>
        let e0 := ((runReward c pid ms sg ix).acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)).sum =
      (tracked.map (fun te =>
        let e0 := (c.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)).sum :=
      list_sum_map_eq_of_forall fun te hIn => by
        have hTeNeCfg : te.epKey ≠ cfgKey := fun he => hCfgNotEp (List.mem_map.mpr ⟨te, hIn, he⟩)
        have hTeNeEp : te.epKey ≠ epKey := fun he => hEpNotTracked (List.mem_map.mpr ⟨te, hIn, he⟩)
        rw [acctOrEmpty_eq_of_accts_eq (hFrame te.epKey hTeNeCfg hTeNeEp)]
    rw [hEq]
    exact hPendSum
  · intro k r0 hLk hOwn hSz hRMag hRCfg
    have hkNeCfg : k ≠ cfgKey := fun he => by
      rw [he, hCfgLk'] at hLk
      cases hLk
      rw [hCfgSz'] at hSz
      exact absurd hSz (by decide)
    have hkNeEp : k ≠ epKey := fun he => by
      rw [he, hEpLk'] at hLk
      cases hLk
      rw [hEpSz'] at hSz
      exact absurd hSz (by decide)
    rw [hFrame k hkNeCfg hkNeEp] at hLk
    obtain ⟨te, hTeIn, hEpEq, hRkIn⟩ := hCov k r0 hLk hOwn hSz hRMag hRCfg
    exact ⟨te, List.mem_cons_of_mem _ hTeIn, hEpEq, hRkIn⟩

theorem ledgerStrong_step_bid {c c' : Chain} {pid cfgKey : Pubkey} {tracked : List TrackedEpoch}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hInv : RewardLedgerStrong c pid cfgKey tracked)
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardSplLive c ms) (hNe2022 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hSrcNeQV : ms[4]?.map TxAccMeta.key ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data))
    (hOk : rewardOk c pid ms sg ix = true) (hC' : c' = runReward c pid ms sg ix) :
    ∃ tracked', RewardLedgerStrong c' pid cfgKey tracked' := by
  subst hC'
  rcases hInv with ⟨⟨cfg0, hCfg0, hCfgOwn, hCfgSz, hMag0, hBm0, hMin0, hRLo, hRHi, hQVNeTE, hSolv0,
    hNdEp, hCfgNotEp, hQVNotEp, hNotRec, hEpOk, hActEx, hPendSum, hCov⟩,
    ⟨cfg0', hCfg0', hCfgNeQV, hQVSz⟩⟩
  cases hCfg0.symm.trans hCfg0'
  obtain ⟨epKey, recKey, srcKey, escKey, ep', rec', amt,
    hNeCfgEp, hNeCfgRec, hNeCfgSrc, hNeCfgEsc, hNeEpRec, hSrcNeQV', hEscEq, hAmtPos,
    hActPos, hEpKeyEq, hEpSet0, hSrcSz0, hEscSz0, hRecPre, hRecOwnPre, hRecSzPre,
    hEpLk', hRecLk', hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpId', hEpQp', hEpVb',
    hEpCb', hEpCq', hEpTb', hTbVbLt', hRecOwn', hRecSz', hRMag', hRCfg', hREp', hRId', hRAmt', hRANW,
    hSrcPost165, hEscPost165, hFrame, _⟩ :=
    submitBid_ledger_step S hLive hNe2022 hPos hOp hHead hSrcNeQV hOk
  rw [acctOrEmpty_of_some hCfg0] at hSrcNeQV' hEscEq hActPos hEpKeyEq
  have hCfgUnch : (runReward c pid ms sg ix).accts cfgKey = some cfg0 :=
    (hFrame cfgKey hNeCfgEp hNeCfgRec hNeCfgSrc hNeCfgEsc).trans hCfg0
  have hQVNeEp : rewQuoteVault cfg0.data ≠ epKey := fun he => by
    have h1 := hActEx hActPos
    obtain ⟨te, hTeIn, hTeEq, _⟩ := h1
    exact hQVNotEp (List.mem_map.mpr ⟨te, hTeIn, hTeEq.trans (hEpKeyEq.symm.trans he.symm)⟩)
  have hQVNeRec : rewQuoteVault cfg0.data ≠ recKey := fun he => by
    rw [he, hRecSzPre] at hQVSz
    exact absurd hQVSz (by decide)
  have hQVUnch : (runReward c pid ms sg ix).accts (rewQuoteVault cfg0.data) = c.accts (rewQuoteVault cfg0.data) :=
    hFrame _ hQVNeEp hQVNeRec hSrcNeQV'.symm (hEscEq ▸ hQVNeTE)
  obtain ⟨teAct, hTeActIn, hTeActKey, _⟩ := hActEx hActPos
  have hTeActEq : teAct.epKey = epKey := hTeActKey.trans hEpKeyEq.symm
  -- Update ONLY `teAct`'s `liveRecs` (prepending `recKey` if it's a fresh receipt)
  let updTe : TrackedEpoch → TrackedEpoch := fun te =>
    if te.epKey = epKey then
      ⟨te.epKey, if recKey ∈ te.liveRecs then te.liveRecs else recKey :: te.liveRecs⟩
    else te
  let tracked' := tracked.map updTe
  have hMapEp : tracked'.map TrackedEpoch.epKey = tracked.map TrackedEpoch.epKey := by
    dsimp only [tracked']
    rw [List.map_map]
    congr 1
    funext te
    dsimp only [Function.comp, updTe]
    split
    · rfl
    · rfl
  -- Check membership of `recKey` in `teAct.liveRecs` vs `bidMagic = 0`
  have hRecInIff : recKey ∈ teAct.liveRecs ↔ bidMagic (c.acctOrEmpty recKey).data ≠ 0 := by
    constructor
    · intro hIn h0
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hRecs, _⟩ := hEpOk teAct hTeActIn
      obtain ⟨r0, hRLk, _, _, hRMag, _⟩ := hRecs recKey hIn
      rw [acctOrEmpty_of_some hRLk, hRMag] at h0
      exact absurd h0 (by decide)
    · intro hNz
      have hEx := hRecPre.resolve_left hNz
      have hRecSome : c.accts recKey = some (c.acctOrEmpty recKey) := by
        cases hL : c.accts recKey with
        | none =>
          have hEmpty : (c.acctOrEmpty recKey).data = ByteArray.empty := by simp [Chain.acctOrEmpty, hL]
          rw [hEmpty] at hNz
          exact absurd rfl hNz
        | some a =>
          simp [Chain.acctOrEmpty, hL]
      obtain ⟨te', hTe'In, hTe'Key, hRkIn⟩ :=
        hCov recKey (c.acctOrEmpty recKey) hRecSome hRecOwnPre hRecSzPre hEx.1 hEx.2.1
      have hEqTe : te' = teAct :=
        tracked_mem_unique hNdEp hTe'In hTeActIn (hTe'Key.trans (hEx.2.2.1.trans hTeActEq.symm))
      rwa [← hEqTe]
  have hOtherEpUnch : ∀ te ∈ tracked, te.epKey ≠ epKey →
      (runReward c pid ms sg ix).accts te.epKey = c.accts te.epKey := by
    intro te hTeIn hNe
    obtain ⟨e0, hELk, _, hESz, _⟩ := hEpOk te hTeIn
    have hNeRec : te.epKey ≠ recKey := fun he => by
      rw [← he, acctOrEmpty_of_some hELk, hESz] at hRecSzPre
      exact absurd hRecSzPre (by decide)
    have hNeSrc : te.epKey ≠ srcKey := fun he => by
      rw [← he, acctOrEmpty_of_some hELk, hESz] at hSrcSz0
      exact absurd hSrcSz0 (by decide)
    have hNeEsc : te.epKey ≠ escKey := fun he => by
      rw [← he, acctOrEmpty_of_some hELk, hESz] at hEscSz0
      exact absurd hEscSz0 (by decide)
    exact hFrame te.epKey hNe hNeRec hNeSrc hNeEsc
  have hOtherRecUnch : ∀ te ∈ tracked, ∀ rk ∈ te.liveRecs, rk ≠ recKey →
      (runReward c pid ms sg ix).accts rk = c.accts rk := by
    intro te hTeIn rk hRkIn hNeRec
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hRecs, _⟩ := hEpOk te hTeIn
    obtain ⟨r0, hRLk, _, hRSz, _⟩ := hRecs rk hRkIn
    have hNeEp : rk ≠ epKey := fun he => by
      obtain ⟨e0, hELk0, _, hESz0, _⟩ := hEpOk teAct hTeActIn
      rw [hTeActEq] at hELk0
      rw [he, hELk0] at hRLk
      cases hRLk
      rw [hESz0] at hRSz
      exact absurd hRSz (by decide)
    have hNeSrc : rk ≠ srcKey := fun he => by
      rw [← he, acctOrEmpty_of_some hRLk, hRSz] at hSrcSz0
      exact absurd hSrcSz0 (by decide)
    have hNeEsc : rk ≠ escKey := fun he => by
      rw [← he, acctOrEmpty_of_some hRLk, hRSz] at hEscSz0
      exact absurd hEscSz0 (by decide)
    exact hFrame rk hNeEp hNeRec hNeSrc hNeEsc
  refine ⟨tracked', ⟨⟨cfg0, hCfgUnch, hCfgOwn, hCfgSz, hMag0, hBm0, hMin0, hRLo, hRHi, hQVNeTE,
    by
      rw [acctOrEmpty_eq_of_accts_eq hQVUnch]
      exact hSolv0,
    hMapEp ▸ hNdEp, hMapEp ▸ hCfgNotEp, hMapEp ▸ hQVNotEp, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨cfg0, hCfgUnch, hCfgNeQV, by
      rw [acctOrEmpty_eq_of_accts_eq hQVUnch]
      exact hQVSz⟩⟩⟩
  · intro te' hTe'In
    obtain ⟨te, hTeIn, rfl⟩ := List.mem_map.mp hTe'In
    dsimp only [updTe]
    split
    · split
      · exact hNotRec te hTeIn
      · exact ⟨fun h => (List.mem_cons.mp h).elim hNeCfgRec (hNotRec te hTeIn).1,
          fun h => (List.mem_cons.mp h).elim hQVNeRec (hNotRec te hTeIn).2⟩
    · exact hNotRec te hTeIn
  · intro te' hTe'In
    obtain ⟨te, hTeIn, rfl⟩ := List.mem_map.mp hTe'In
    dsimp only [updTe]
    by_cases hIsAct : te.epKey = epKey
    · rw [ite_eq_left hIsAct]
      have hTeEqAct : te = teAct := tracked_mem_unique hNdEp hTeIn hTeActIn (hIsAct.trans hTeActEq.symm)
      rcases hTeEqAct with rfl
      obtain ⟨e0, hELk, hEOwn, hESz, hEMag, hECfg, hESetLe, hECbLe, _, hRNd, hRecs, hRSum, _, hSet0⟩ :=
        hEpOk te hTeActIn
      rw [hTeActEq] at hELk
      have hE0Eq : c.acctOrEmpty epKey = e0 := acctOrEmpty_of_some hELk
      rw [hE0Eq] at hEpOwn' hEpMag' hEpCfg' hEpSet' hEpId' hEpQp' hEpVb' hEpCb' hEpCq' hEpTb' hTbVbLt' hRId' hEpSet0
      have hTbNw : (epTotalBids e0.data).toNat + amt.toNat < 2 ^ 64 := by omega
      have hCbLe' : epClaimedBids ep'.data ≤ epTotalBids ep'.data := by
        rw [hEpCb', hEpTb']
        apply UInt64.le_iff_toNat_le.mpr
        rw [u64_add_toNat_noWrap hTbNw]
        have := UInt64.le_iff_toNat_le.mp hECbLe
        omega
      have hEpSet0' : epSettled ep'.data = 0 := hEpSet'.trans hEpSet0
      have hTbVbPost : (epTotalBids ep'.data).toNat + (epVirtBids ep'.data).toNat < 2 ^ 64 := by
        rw [hEpTb', hEpVb', u64_add_toNat_noWrap hTbNw]
        exact hTbVbLt'
      refine ⟨ep', hTeActEq ▸ hEpLk', hEpOwn'.trans hEOwn, hEpSz', hEpMag'.trans hEMag, hEpCfg'.trans hECfg,
        (by
          rw [hEpSet0']
          exact (by decide : (0 : UInt8) ≤ 1)), hCbLe', hTbVbPost, ?_, ?_, ?_,
        (fun h1 => by
          rw [hEpSet0'] at h1
          cases h1),
        fun _ => ⟨hTeActKey, hActPos, hEpQp'.trans (hSet0 hEpSet0).2.2.1,
          hEpCb'.trans (hSet0 hEpSet0).2.2.2.1, hEpCq'.trans (hSet0 hEpSet0).2.2.2.2⟩⟩
      · split
        · exact hRNd
        · exact List.nodup_cons.mpr ⟨by assumption, hRNd⟩
      · intro rk hRk
        by_cases hIn : recKey ∈ te.liveRecs
        · rw [ite_eq_left hIn] at hRk
          by_cases hEq : rk = recKey
          · subst hEq
            exact ⟨rec', hRecLk', hRecOwn', hRecSz', hRMag', hRCfg', hREp'.trans hTeActEq.symm, hRId'.trans hEpId'.symm⟩
          · obtain ⟨r0, hRLk, hRest⟩ := hRecs rk hRk
            exact ⟨r0, (hOtherRecUnch te hTeActIn rk hRk hEq).trans hRLk,
              hRest.1, hRest.2.1, hRest.2.2.1, hRest.2.2.2.1, hRest.2.2.2.2.1, hRest.2.2.2.2.2.trans hEpId'.symm⟩
        · rw [ite_eq_right hIn] at hRk
          rcases List.mem_cons.mp hRk with rfl | hRkOld
          · exact ⟨rec', hRecLk', hRecOwn', hRecSz', hRMag', hRCfg', hREp'.trans hTeActEq.symm, hRId'.trans hEpId'.symm⟩
          · have hNe : rk ≠ recKey := fun he => hIn (he ▸ hRkOld)
            obtain ⟨r0, hRLk, hRest⟩ := hRecs rk hRkOld
            exact ⟨r0, (hOtherRecUnch te hTeActIn rk hRkOld hNe).trans hRLk,
              hRest.1, hRest.2.1, hRest.2.2.1, hRest.2.2.2.1, hRest.2.2.2.2.1, hRest.2.2.2.2.2.trans hEpId'.symm⟩
      · have hRecAmtPost : (bidAmount ((runReward c pid ms sg ix).acctOrEmpty recKey).data).toNat =
            (if bidMagic (c.acctOrEmpty recKey).data = 0 then 0 else bidAmount (c.acctOrEmpty recKey).data).toNat +
              amt.toNat := by
          rw [acctOrEmpty_of_some hRecLk', hRAmt', u64_add_toNat_noWrap hRANW]
        by_cases hIn : recKey ∈ te.liveRecs
        · rw [ite_eq_left hIn]
          have hNz : bidMagic (c.acctOrEmpty recKey).data ≠ 0 := hRecInIff.mp hIn
          rw [ite_eq_right hNz] at hRecAmtPost
          have hSumUpd := list_sum_update_nodup (f := fun rk => (bidAmount (c.acctOrEmpty rk).data).toNat)
            (g := fun rk => (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat)
            hRNd hIn (fun rk hRk hNe => by rw [acctOrEmpty_eq_of_accts_eq (hOtherRecUnch te hTeActIn rk hRk hNe)])
          rw [hRSum] at hSumUpd
          dsimp only
          rw [hEpTb', hEpCb', u64_add_toNat_noWrap hTbNw]
          have := UInt64.le_iff_toNat_le.mp hECbLe
          omega
        · rw [ite_eq_right hIn]
          have hZ : bidMagic (c.acctOrEmpty recKey).data = 0 :=
            Classical.byContradiction fun hNz => hIn (hRecInIff.mpr hNz)
          rw [ite_eq_left hZ] at hRecAmtPost
          simp only [List.map_cons, List.sum_cons, hRecAmtPost]
          have hOldEq : (te.liveRecs.map (fun rk =>
              (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat)).sum =
            (te.liveRecs.map (fun rk => (bidAmount (c.acctOrEmpty rk).data).toNat)).sum :=
            list_sum_map_eq_of_forall fun rk hRk => by
              rw [acctOrEmpty_eq_of_accts_eq (hOtherRecUnch te hTeActIn rk hRk (fun he => hIn (he ▸ hRk)))]
          rw [hOldEq, hRSum, hEpTb', hEpCb', u64_add_toNat_noWrap hTbNw]
          have h0 : (0 : UInt64).toNat = 0 := rfl
          have := UInt64.le_iff_toNat_le.mp hECbLe
          omega
    · rw [ite_eq_right hIsAct]
      obtain ⟨e0, hELk, hEOwn, hESz, hEMag, hECfg, hESetLe, hECbLe, hETbVb, hRNd, hRecs, hRSum, hSet1, hSet0⟩ :=
        hEpOk te hTeIn
      have hRkNeRec : ∀ rk ∈ te.liveRecs, rk ≠ recKey := fun rk hRk he => by
        obtain ⟨r0, hRLk, _, _, hRMag, _, hREp, _⟩ := hRecs rk hRk
        rw [he] at hRLk
        have hNz : bidMagic (c.acctOrEmpty recKey).data ≠ 0 := by
          rw [acctOrEmpty_of_some hRLk, hRMag]
          decide
        have hEx := hRecPre.resolve_left hNz
        rw [acctOrEmpty_of_some hRLk, hREp] at hEx
        exact hIsAct hEx.2.2.1
      refine ⟨e0, (hOtherEpUnch te hTeIn hIsAct).trans hELk, hEOwn, hESz, hEMag, hECfg,
        hESetLe, hECbLe, hETbVb, hRNd,
        fun rk hRk => by
          obtain ⟨r0, hRLk, hRest⟩ := hRecs rk hRk
          exact ⟨r0, (hOtherRecUnch te hTeIn rk hRk (hRkNeRec rk hRk)).trans hRLk, hRest⟩,
        by
          rw [list_sum_map_eq_of_forall fun rk hRk => by
            rw [acctOrEmpty_eq_of_accts_eq (hOtherRecUnch te hTeIn rk hRk (hRkNeRec rk hRk))]]
          exact hRSum,
        fun h1 => by
          obtain ⟨hCqLe, hPaySum⟩ := hSet1 h1
          refine ⟨hCqLe, ?_⟩
          rw [list_sum_map_eq_of_forall fun rk hRk => by
            rw [acctOrEmpty_eq_of_accts_eq (hOtherRecUnch te hTeIn rk hRk (hRkNeRec rk hRk))]]
          exact hPaySum,
        hSet0⟩
  · intro _
    refine ⟨updTe teAct, List.mem_map.mpr ⟨teAct, hTeActIn, rfl⟩, ?_, ?_⟩
    · dsimp only [updTe]
      rw [ite_eq_left hTeActEq]
      exact hTeActKey
    · dsimp only [updTe]
      rw [ite_eq_left hTeActEq]
      dsimp only
      rw [hTeActEq, acctOrEmpty_of_some hEpLk', hEpSet', hEpSet0]
  · dsimp only [tracked']
    rw [List.map_map]
    have hEq : (tracked.map ((fun te =>
        let e0 := ((runReward c pid ms sg ix).acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) ∘ updTe)).sum =
      (tracked.map (fun te =>
        let e0 := (c.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)).sum :=
      list_sum_map_eq_of_forall fun te hTeIn => by
        have hUpdKey : (updTe te).epKey = te.epKey := by
          dsimp only [updTe]
          split
          · rfl
          · rfl
        show (let e0 := ((runReward c pid ms sg ix).acctOrEmpty (updTe te).epKey).data
          if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) =
          (let e0 := (c.acctOrEmpty te.epKey).data
          if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)
        rw [hUpdKey]
        by_cases hIsAct : te.epKey = epKey
        · dsimp only
          rw [hIsAct, acctOrEmpty_of_some hEpLk', hEpSet', hEpSet0]
          rfl
        · rw [acctOrEmpty_eq_of_accts_eq (hOtherEpUnch te hTeIn hIsAct)]
    rw [hEq]
    exact hPendSum
  · intro k r0 hLk hOwn hSz hRMag hRCfg
    by_cases hkRec : k = recKey
    · subst hkRec
      rw [hRecLk'] at hLk
      cases hLk
      refine ⟨updTe teAct, List.mem_map.mpr ⟨teAct, hTeActIn, rfl⟩, ?_, ?_⟩
      · dsimp only [updTe]
        rw [ite_eq_left hTeActEq]
        exact hTeActEq.trans hREp'.symm
      · dsimp only [updTe]
        rw [ite_eq_left hTeActEq]
        dsimp only
        split
        · assumption
        · exact List.mem_cons_self
    · have hkNeEp : k ≠ epKey := fun he => by
        rw [he, hEpLk'] at hLk
        cases hLk
        rw [hEpSz'] at hSz
        exact absurd hSz (by decide)
      have hkNeSrc : k ≠ srcKey := fun he => by
        have h165 := hSrcPost165 r0 (he ▸ hLk)
        rw [h165] at hSz
        exact absurd hSz (by decide)
      have hkNeEsc : k ≠ escKey := fun he => by
        have h165 := hEscPost165 r0 (he ▸ hLk)
        rw [h165] at hSz
        exact absurd hSz (by decide)
      rw [hFrame k hkNeEp hkRec hkNeSrc hkNeEsc] at hLk
      obtain ⟨te, hTeIn, hEpEq, hRkIn⟩ := hCov k r0 hLk hOwn hSz hRMag hRCfg
      refine ⟨updTe te, List.mem_map.mpr ⟨te, hTeIn, rfl⟩, ?_, ?_⟩
      · dsimp only [updTe]
        split
        · exact hEpEq
        · exact hEpEq
      · dsimp only [updTe]
        split
        · split
          · exact hRkIn
          · exact List.mem_cons_of_mem _ hRkIn
        · exact hRkIn

theorem batchPayoutNat_le_quotePot {Q b B Bv : Nat} (hb : b ≤ B) :
    batchPayoutNat Q b B Bv ≤ Q := by
  unfold batchPayoutNat
  by_cases h0 : B + Bv = 0
  · rw [ite_eq_left h0]
    exact Nat.zero_le Q
  · rw [ite_eq_right h0]
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (B + Bv) Q]
      exact Nat.mul_le_mul_left Q (by omega))

theorem ledgerStrong_step_settle {c c' : Chain} {pid cfgKey : Pubkey} {tracked : List TrackedEpoch}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hInv : RewardLedgerStrong c pid cfgKey tracked)
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardSplLive c ms) (hNe2022 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hNe4 : ms[4]?.map TxAccMeta.key ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data))
    (hNe6 : ms[6]?.map TxAccMeta.key ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data))
    (hOk : rewardOk c pid ms sg ix = true) (hC' : c' = runReward c pid ms sg ix) :
    ∃ tracked', RewardLedgerStrong c' pid cfgKey tracked' := by
  subst hC'
  rcases hInv with ⟨⟨cfg0, hCfg0, hCfgOwn, hCfgSz, hMag0, hBm0, hMin0, hRLo, hRHi, hQVNeTE, hSolv0,
    hNdEp, hCfgNotEp, hQVNotEp, hNotRec, hEpOk, hActEx, hPendSum, hCov⟩,
    ⟨cfg0', hCfg0', hCfgNeQV, hQVSz⟩⟩
  cases hCfg0.symm.trans hCfg0'
  have hActEpNeQV : 0 < rewActiveQuote cfg0.data →
      rewActiveEpochAcc cfg0.data ≠ rewQuoteVault cfg0.data := by
    intro hActPos hEq
    obtain ⟨te, hTeIn, hTeEq, _⟩ := hActEx hActPos
    exact hQVNotEp (List.mem_map.mpr ⟨te, hTeIn, hTeEq.trans hEq⟩)
  obtain ⟨epKey, cfg', ep', hNeCfgEp, hEpKeyEq, hActPos, hSet0, hCfgLk', hEpLk',
    hCfgOwn', hCfgSz', hMag', hBm', hMin', hQV', hTE', hAct0', hRLo', hRHi',
    hQpEq, hQpLe, hRollEq, hPendEq, hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpId',
    hEpQp', hEpVb', hEpTb', hEpCb', hEpCq', hQVUnch, hFramePre, hFramePost, _⟩ :=
    settleEpoch_ledger_step S hLive hNe2022 hPos hOp hHead hNe4 hNe6 hOk hCfg0 hCfgOwn hCfgSz
      hRLo hRHi hQVNeTE hCfgNeQV hActEpNeQV
  obtain ⟨teAct, hTeActIn, hTeActKey, _⟩ := hActEx hActPos
  have hTeActEq : teAct.epKey = epKey := hTeActKey.trans hEpKeyEq.symm
  obtain ⟨eAct, hEActLk, hEActOwn, hEActSz, hEActMag, hEActCfg, _, hEActCbLe, hEActTbVb,
    hEActRNd, hEActRecs, hEActRSum, _, hEActSet0⟩ := hEpOk teAct hTeActIn
  have hEAct0 : c.acctOrEmpty epKey = eAct := by
    rw [← hTeActEq]
    exact acctOrEmpty_of_some hEActLk
  have hEActSet0' : epSettled eAct.data = 0 := hEAct0 ▸ hSet0
  obtain ⟨_, _, hActQpEq, hActCb0, hActCq0⟩ := hEActSet0 hEActSet0'
  have hOtherEpUnch : ∀ te ∈ tracked, te.epKey ≠ epKey →
      (runReward c pid ms sg ix).accts te.epKey = c.accts te.epKey := by
    intro te hTeIn hNe
    obtain ⟨e0, hELk, _, hESz, _⟩ := hEpOk te hTeIn
    have hTeNeCfg : te.epKey ≠ cfgKey := fun he => hCfgNotEp (List.mem_map.mpr ⟨te, hTeIn, he⟩)
    exact hFramePre te.epKey hTeNeCfg hNe (by
      rw [acctOrEmpty_of_some hELk, hESz]
      exact ⟨by decide, by decide⟩)
  have hAllRecUnch : ∀ te ∈ tracked, ∀ rk ∈ te.liveRecs,
      (runReward c pid ms sg ix).accts rk = c.accts rk := by
    intro te hTeIn rk hRkIn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hRecs, _⟩ := hEpOk te hTeIn
    obtain ⟨r0, hRLk, _, hRSz, _⟩ := hRecs rk hRkIn
    have hRkNeCfg : rk ≠ cfgKey := fun he => (hNotRec te hTeIn).1 (he ▸ hRkIn)
    have hRkNeEp : rk ≠ epKey := fun he => by
      rw [he, ← hTeActEq, hEActLk] at hRLk
      cases hRLk
      rw [hEActSz] at hRSz
      exact absurd hRSz (by decide)
    exact hFramePre rk hRkNeCfg hRkNeEp (by
      rw [acctOrEmpty_of_some hRLk, hRSz]
      exact ⟨by decide, by decide⟩)
  refine ⟨tracked, ⟨⟨cfg', hCfgLk', hCfgOwn', hCfgSz', hMag'.trans hMag0,
    hBm' ▸ hBm0, hMin' ▸ hMin0, hRLo', hRHi',
    by
      rw [hQV', hTE']
      exact hQVNeTE,
    ?_, hNdEp, hCfgNotEp, hQV' ▸ hQVNotEp,
    fun te hTe => hQV' ▸ hNotRec te hTe, ?_, ?_, ?_, ?_⟩,
    ⟨cfg', hCfgLk', hQV' ▸ hCfgNeQV, by
      rw [hQV', acctOrEmpty_eq_of_accts_eq hQVUnch]
      exact hQVSz⟩⟩⟩
  · rw [hQV', acctOrEmpty_eq_of_accts_eq hQVUnch, hAct0', hRollEq, hPendEq, hEAct0, hActQpEq]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [hEAct0, hActQpEq] at hQpLe
    omega
  · intro te hTeIn
    by_cases hIsAct : te.epKey = epKey
    · have hTeEq : te = teAct := tracked_mem_unique hNdEp hTeIn hTeActIn (hIsAct.trans hTeActEq.symm)
      rcases hTeEq with rfl
      rw [hEAct0] at hEpOwn' hEpMag' hEpCfg' hEpId' hEpQp' hEpVb' hEpTb' hEpCb' hEpCq' hQpEq hQpLe
      refine ⟨ep', hTeActEq ▸ hEpLk', hEpOwn'.trans hEActOwn, hEpSz', hEpMag'.trans hEActMag,
        hEpCfg'.trans hEActCfg,
        by
          rw [hEpSet']
          exact (by decide : (1 : UInt8) ≤ 1),
        by
          rw [hEpCb', hEpTb']
          exact hEActCbLe,
        by
          rw [hEpTb', hEpVb']
          exact hEActTbVb,
        hEActRNd,
        fun rk hRk => by
          obtain ⟨r0, hRLk, hRest⟩ := hEActRecs rk hRk
          exact ⟨r0, (hAllRecUnch te hTeActIn rk hRk).trans hRLk,
            hRest.1, hRest.2.1, hRest.2.2.1, hRest.2.2.2.1, hRest.2.2.2.2.1, hRest.2.2.2.2.2.trans hEpId'.symm⟩,
        by
          rw [list_sum_map_eq_of_forall fun rk hRk => by
            rw [acctOrEmpty_eq_of_accts_eq (hAllRecUnch te hTeActIn rk hRk)]]
          rw [hEpTb', hEpCb']
          exact hEActRSum,
        fun _ => ?_,
        fun h0 => by
          rw [hEpSet'] at h0
          cases h0⟩
      have hCq0' : epClaimedQuote ep'.data = 0 := hEpCq'.trans hActCq0
      refine ⟨by
        rw [hCq0']
        exact Nat.zero_le _, ?_⟩
      rw [hCq0', hEpQp', hEpTb', hEpVb', hQpEq]
      rw [list_sum_map_eq_of_forall (f := fun rk =>
            batchPayoutNat (epQuotePot eAct.data).toNat
              (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat
              (epTotalBids eAct.data).toNat (epVirtBids eAct.data).toNat)
          (g := fun rk =>
            batchPayoutNat (epQuotePot eAct.data).toNat
              (bidAmount (c.acctOrEmpty rk).data).toNat
              (epTotalBids eAct.data).toNat (epVirtBids eAct.data).toNat)
          fun rk hRk => by rw [acctOrEmpty_eq_of_accts_eq (hAllRecUnch te hTeActIn rk hRk)]]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      let bids : List Nat := te.liveRecs.map (fun rk => (bidAmount (c.acctOrEmpty rk).data).toNat)
      have hBidsSum : bids.sum = (epTotalBids eAct.data).toNat := by
        dsimp only [bids]
        rw [hEActRSum, hActCb0]
        omega
      have hCons := (settleEpochClearingAndConservation_proved.2.1
        (epQuotePot eAct.data).toNat (epVirtBids eAct.data).toNat bids).1
      rw [hBidsSum] at hCons
      have hMapEq : (bids.map (fun b => batchPayoutNat (epQuotePot eAct.data).toNat b
          (epTotalBids eAct.data).toNat (epVirtBids eAct.data).toNat)).sum =
        (te.liveRecs.map (fun rk => batchPayoutNat (epQuotePot eAct.data).toNat
          (bidAmount (c.acctOrEmpty rk).data).toNat (epTotalBids eAct.data).toNat
          (epVirtBids eAct.data).toNat)).sum := by
        dsimp only [bids]
        rw [List.map_map]
        rfl
      rw [hMapEq] at hCons
      omega
    · obtain ⟨e0, hELk, hEOwn, hESz, hEMag, hECfg, hESetLe, hECbLe, hETbVb, hRNd, hRecs, hRSum, hSet1, hSet0'⟩ :=
        hEpOk te hTeIn
      refine ⟨e0, (hOtherEpUnch te hTeIn hIsAct).trans hELk, hEOwn, hESz, hEMag, hECfg,
        hESetLe, hECbLe, hETbVb, hRNd,
        fun rk hRk => by
          obtain ⟨r0, hRLk, hRest⟩ := hRecs rk hRk
          exact ⟨r0, (hAllRecUnch te hTeIn rk hRk).trans hRLk, hRest⟩,
        by
          rw [list_sum_map_eq_of_forall fun rk hRk => by
            rw [acctOrEmpty_eq_of_accts_eq (hAllRecUnch te hTeIn rk hRk)]]
          exact hRSum,
        fun h1 => by
          obtain ⟨hCqLe, hPaySum⟩ := hSet1 h1
          refine ⟨hCqLe, ?_⟩
          rw [list_sum_map_eq_of_forall fun rk hRk => by
            rw [acctOrEmpty_eq_of_accts_eq (hAllRecUnch te hTeIn rk hRk)]]
          exact hPaySum,
        fun h0 => absurd ((hSet0' h0).1.trans hEpKeyEq.symm) hIsAct⟩
  · intro hPos'
    rw [hAct0'] at hPos'
    exact absurd hPos' (by decide)
  · have hSumUpd := list_sum_update_nodup
      (f := fun te =>
        let e0 := (c.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)
      (g := fun te =>
        let e0 := ((runReward c pid ms sg ix).acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)
      (nodup_of_nodup_map TrackedEpoch.epKey hNdEp) hTeActIn
      (fun te hTeIn hNe => by
        have hKeyNe : te.epKey ≠ epKey := fun he =>
          hNe (tracked_mem_unique hNdEp hTeIn hTeActIn (he.trans hTeActEq.symm))
        rw [acctOrEmpty_eq_of_accts_eq (hOtherEpUnch te hTeIn hKeyNe)])
    have hPreAct : (let e0 := (c.acctOrEmpty teAct.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) = 0 := by
      dsimp only
      rw [hTeActEq, hEAct0, hEActSet0']
      rfl
    have hPostAct : (let e0 := ((runReward c pid ms sg ix).acctOrEmpty teAct.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) =
        (epQuotePaid ep'.data).toNat := by
      dsimp only
      rw [hTeActEq, acctOrEmpty_of_some hEpLk', hEpSet', hEpCq', hEAct0, hActCq0]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      simp only [show ((1 : UInt8) == 1) = true from rfl, ↓reduceIte]
      omega
    rw [hPreAct, hPostAct] at hSumUpd
    omega
  · intro k r0 hLk hOwn hSz hRMag hRCfg
    have hkNeCfg : k ≠ cfgKey := fun he => by
      rw [he, hCfgLk'] at hLk
      cases hLk
      rw [hCfgSz'] at hSz
      exact absurd hSz (by decide)
    have hkNeEp : k ≠ epKey := fun he => by
      rw [he, hEpLk'] at hLk
      cases hLk
      rw [hEpSz'] at hSz
      exact absurd hSz (by decide)
    have hUnch := hFramePost k r0 hkNeCfg hkNeEp hLk (by
      rw [hSz]
      decide) (by
      rw [hSz]
      decide)
    rw [hUnch] at hLk
    exact hCov k r0 hLk hOwn hSz hRMag hRCfg


end Percolator.Reward.Proofs
