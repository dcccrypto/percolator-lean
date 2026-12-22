import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.UInt64ArithAuto
import Percolator.Reward.Proofs.RewardHelpers

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

theorem list_ge9 {α : Type} {xs : List α} (h : 9 ≤ xs.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 rest, xs = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: rest := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rest, rfl⟩


theorem claimQuote_effects_spec {cfg ep rec bidder : AccountView} {totBids bidAmt pay : UInt64}
    {s0 sPost : SvmState} {tail : SolanaM Unit}
    (_hCLo : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat) (hCHi : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (_hELo : ACC_MEM_LO.toNat ≤ (dataPtr ep).toNat) (hEHi : (dataPtr ep).toNat + 112 < 2 ^ 64)
    (hRLo : ACC_MEM_LO.toNat ≤ rec.toNat) (hRHi : rec.toNat + 88 + 120 < 2 ^ 64)
    (_hBLo : ACC_MEM_LO.toNat ≤ bidder.toNat) (hBHi : bidder.toNat + 88 < 2 ^ 64)
    (hDisjCE : spansDisjoint (dataPtr cfg) 408 (dataPtr ep) 112)
    (hDisjCR : spansDisjoint (dataPtr cfg) 408 rec 208)
    (hDisjCB : spansDisjoint (dataPtr cfg) 408 bidder 88)
    (hDisjER : spansDisjoint (dataPtr ep) 112 rec 208)
    (hDisjEB : spansDisjoint (dataPtr ep) 112 bidder 88)
    (hDisjRB : spansDisjoint rec 208 bidder 88)
    (hEff : (do
      CPI.zeroWords (dataPtr rec) 0 (BidOff.size >>> 3)
      storeU32 (dataPtr rec) BidOff.magic MAGIC_CLOSED
      let recLam ← AccountView.lamports rec
      let bidLam ← AccountView.lamports bidder
      AccountView.setLamports bidder (← LeanSVM.checkedAdd64 bidLam recLam)
      AccountView.setLamports rec 0
      let newClaimedBids ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr ep) EpochOff.claimedBids) bidAmt
      SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
      storeU64 (dataPtr ep) EpochOff.claimedBids newClaimedBids
      if pay > 0 then
        let newClaimed ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr ep) EpochOff.claimedQuote) pay
        let quotePaid  ← loadU64 (dataPtr ep) EpochOff.quotePaid
        SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
        storeU64 (dataPtr ep) EpochOff.claimedQuote newClaimed
        let newPend ← LeanSVM.checkedSub64 (← loadU64 (dataPtr cfg) RewOff.pendingClaims) pay Err.arithmeticOverflow
        storeU64 (dataPtr cfg) RewOff.pendingClaims newPend
      if totBids > 0 && newClaimedBids == totBids then
        let curClaimedQ ← loadU64 (dataPtr ep) EpochOff.claimedQuote
        let quotePaid   ← loadU64 (dataPtr ep) EpochOff.quotePaid
        let dust        ← LeanSVM.checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
        if dust > 0 then
          let newPend ← LeanSVM.checkedSub64 (← loadU64 (dataPtr cfg) RewOff.pendingClaims) dust Err.arithmeticOverflow
          let newRoll ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.rolloverQuote) dust
          storeU64 (dataPtr cfg) RewOff.pendingClaims newPend
          storeU64 (dataPtr cfg) RewOff.rolloverQuote newRoll
          storeU64 (dataPtr ep) EpochOff.claimedQuote quotePaid
      tail) s0 = .ok () sPost) :
    ∃ sEff,
      sEff.cpiHandler = s0.cpiHandler ∧ sEff.callerProgramId = s0.callerProgramId ∧
      sEff.slot = s0.slot ∧ sEff.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sEff.stackSp = s0.stackSp ∧
      MemStackOr s0 sEff (fun x =>
        inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x ∨
        inSpan (dataPtr rec) 120 x ∨ inSpan (rec + ABI.accLamportsOffset) 8 x ∨
        inSpan (bidder + ABI.accLamportsOffset) 8 x) ∧
      sEff.readU64 (rec + ABI.accLamportsOffset) = 0 ∧
      sEff.readU64 (bidder + ABI.accLamportsOffset) =
        s0.readU64 (bidder + ABI.accLamportsOffset) + s0.readU64 (rec + ABI.accLamportsOffset) ∧
      (s0.readU64 (bidder + ABI.accLamportsOffset)).toNat +
        (s0.readU64 (rec + ABI.accLamportsOffset)).toNat < 2 ^ 64 ∧
      sEff.readU64 (dataPtr ep + EpochOff.claimedBids) =
        s0.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt ∧
      (s0.readU64 (dataPtr ep + EpochOff.claimedBids)).toNat + bidAmt.toNat < 2 ^ 64 ∧
      sEff.readU64 (dataPtr ep + EpochOff.claimedBids) ≤ totBids ∧
      (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat ≤
        (sEff.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat ∧
      (sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat =
        (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat +
          ((sEff.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat -
            ((s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat)) ∧
      (0 < totBids ∧ sEff.readU64 (dataPtr ep + EpochOff.claimedBids) = totBids →
        sEff.readU64 (dataPtr ep + EpochOff.claimedQuote) = s0.readU64 (dataPtr ep + EpochOff.quotePaid) ∧
        (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat ≤
          (s0.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat ∧
        (sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat =
          (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat +
            ((s0.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat -
              ((s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat))) ∧
      (totBids = 0 ∨ sEff.readU64 (dataPtr ep + EpochOff.claimedBids) ≠ totBids →
        sEff.readU64 (dataPtr ep + EpochOff.claimedQuote) =
          s0.readU64 (dataPtr ep + EpochOff.claimedQuote) + pay ∧
        sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
          s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)) ∧
      (sEff.readU64 (dataPtr cfg + RewOff.pendingClaims)).toNat +
        (sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pay.toNat =
        (s0.readU64 (dataPtr cfg + RewOff.pendingClaims)).toNat +
          (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat ∧
      tail sEff = .ok () sPost := by
  have hEffBody := hEff
  have hDR : (dataPtr rec).toNat = rec.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hR72 : (rec + ABI.accLamportsOffset).toNat = rec.toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hB72 : (bidder + ABI.accLamportsOffset).toNat = bidder.toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hC368 : (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 :=
    u64_add_toNat_noWrap (by
          change (dataPtr cfg).toNat + 368 < 2 ^ 64
          omega)
  have hC376 : (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 :=
    u64_add_toNat_noWrap (by
          change (dataPtr cfg).toNat + 376 < 2 ^ 64
          omega)
  have hE72 : (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 :=
    u64_add_toNat_noWrap (by
          change (dataPtr ep).toNat + 72 < 2 ^ 64
          omega)
  have hE96 : (dataPtr ep + EpochOff.claimedBids).toNat = (dataPtr ep).toNat + 104 :=
    u64_add_toNat_noWrap (by
          change (dataPtr ep).toNat + 104 < 2 ^ 64
          omega)
  have hE104 : (dataPtr ep + EpochOff.claimedQuote).toNat = (dataPtr ep).toNat + 96 :=
    u64_add_toNat_noWrap (by
          change (dataPtr ep).toNat + 96 < 2 ^ 64
          omega)
  unfold spansDisjoint at hDisjCE hDisjCR hDisjCB hDisjER hDisjEB hDisjRB
  change (dataPtr cfg).toNat + 408 ≤ (dataPtr ep).toNat ∨ (dataPtr ep).toNat + 112 ≤ (dataPtr cfg).toNat at hDisjCE
  change (dataPtr cfg).toNat + 408 ≤ rec.toNat ∨ rec.toNat + 208 ≤ (dataPtr cfg).toNat at hDisjCR
  change (dataPtr cfg).toNat + 408 ≤ bidder.toNat ∨ bidder.toNat + 88 ≤ (dataPtr cfg).toNat at hDisjCB
  change (dataPtr ep).toNat + 112 ≤ rec.toNat ∨ rec.toNat + 208 ≤ (dataPtr ep).toNat at hDisjER
  change (dataPtr ep).toNat + 112 ≤ bidder.toNat ∨ bidder.toNat + 88 ≤ (dataPtr ep).toNat at hDisjEB
  change rec.toNat + 208 ≤ bidder.toNat ∨ bidder.toNat + 88 ≤ rec.toNat at hDisjRB
  have hWU64Out (st : SvmState) (p q val : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
      (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
      (st.writeU64 p val).readU64 q = st.readU64 q :=
    readU64_eq_of_memEqRange hq (fun x hx =>
      mem_writeU64_outside_span st p x val hp (fun hin => by
        unfold inSpan at hx hin
        change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at hx
        change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 at hin
        omega))
  have hWU32Out (st : SvmState) (p q : UInt64) (val : UInt32) (hp : p.toNat + 4 ≤ 2 ^ 64)
      (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 4 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
      (st.writeU32 p val).readU64 q = st.readU64 q :=
    readU64_eq_of_memEqRange hq (fun x hx =>
      mem_writeU32_outside_span st p x val hp (fun hin => by
        unfold inSpan at hx hin
        change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at hx
        change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 4 at hin
        omega))
  have hChkAdd {a b r : UInt64} {u v : SvmState} (h : LeanSVM.checkedAdd64 a b u = .ok r v) :
      r = a + b ∧ a.toNat + b.toNat < 2 ^ 64 ∧ v = u := by
    unfold LeanSVM.checkedAdd64 at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, w, hR, hP⟩
    have hRE := require_ok_elim hR
    rw [hRE.2] at hP
    cases hP
    have hGe : a.toNat ≤ (a + b).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hRE.1)
    have haLt := a.toNat_lt
    have hbLt := b.toNat_lt
    have hNW : a.toNat + b.toNat < 2 ^ 64 := Classical.byContradiction fun hGe64 => by
      have hMod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hGe64), Nat.mod_eq_of_lt (by omega)]
      have hAdd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
      omega
    exact ⟨rfl, hNW, rfl⟩
  have hChkSub {a b err r : UInt64} {u v : SvmState} (h : LeanSVM.checkedSub64 a b err u = .ok r v) :
      r = a - b ∧ b ≤ a ∧ v = u := by
    unfold LeanSVM.checkedSub64 at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, w, hR, hP⟩
    have hRE := require_ok_elim hR
    rw [hRE.2] at hP
    cases hP
    exact ⟨rfl, of_decide_eq_true hRE.1, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hEffBody with ⟨_, s1, hZw, hEff1⟩
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hZwSpan := zeroWords_span (base := dataPtr rec) (sz := BidOff.size)
    ⟨by omega, by
      change (dataPtr rec).toNat + 120 < 2 ^ 64
      omega⟩ (by decide) hZw
  have hZwMeta := zeroWords_preservesMeta hZw
  rcases (bind_ok_iff _ _ _ _ _).mp hEff1 with ⟨_, s2, hMagW, hEff2⟩
  have hs2 : s2 = s1.writeU32 (dataPtr rec + BidOff.magic) MAGIC_CLOSED := storeU32_ok_elim hMagW
  rcases (bind_ok_iff _ _ _ _ _).mp hEff2 with ⟨recLam, _, hLdRL, hEff3⟩
  cases hLdRL
  rcases (bind_ok_iff _ _ _ _ _).mp hEff3 with ⟨bidLam, _, hLdBL, hEff4⟩
  cases hLdBL
  rcases (bind_ok_iff _ _ _ _ _).mp hEff4 with ⟨sumLam, s3, hAddLam, hEff5⟩
  obtain ⟨hSumEq, hLamNW, hS3Eq⟩ := hChkAdd hAddLam
  subst hSumEq
  rw [hS3Eq] at hEff5
  rcases (bind_ok_iff _ _ _ _ _).mp hEff5 with ⟨_, s4, hSetBL, hEff6⟩
  have hs4 : s4 = s2.writeU64 (bidder + ABI.accLamportsOffset)
      (s2.readU64 (bidder + ABI.accLamportsOffset) + s2.readU64 (rec + ABI.accLamportsOffset)) :=
    storeU64_ok_elim hSetBL
  rcases (bind_ok_iff _ _ _ _ _).mp hEff6 with ⟨_, s5, hSetRL, hEff7⟩
  have hs5 : s5 = s4.writeU64 (rec + ABI.accLamportsOffset) 0 := storeU64_ok_elim hSetRL
  rcases (bind_ok_iff _ _ _ _ _).mp hEff7 with ⟨curCB, _, hLdCB, hEff8⟩
  cases hLdCB
  rcases (bind_ok_iff _ _ _ _ _).mp hEff8 with ⟨newCB, s6, hAddCB, hEff9⟩
  obtain ⟨hNCBEq, hCBNW, hS6Eq⟩ := hChkAdd hAddCB
  subst hNCBEq
  rw [hS6Eq] at hEff9
  rcases (bind_ok_iff _ _ _ _ _).mp hEff9 with ⟨_, s7, hReqCB, hEff10⟩
  have hReqCBE := require_ok_elim hReqCB
  have hCBLe : s5.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt ≤ totBids :=
    of_decide_eq_true hReqCBE.1
  rw [hReqCBE.2] at hEff10
  rcases (bind_ok_iff _ _ _ _ _).mp hEff10 with ⟨_, s8, hStCB, hEff11⟩
  have hs8 : s8 = s5.writeU64 (dataPtr ep + EpochOff.claimedBids)
      (s5.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt) := storeU64_ok_elim hStCB
  have hS2Eq {q : Ptr} (hq : q.toNat + 8 ≤ 2 ^ 64)
      (hOut : (dataPtr rec).toNat + 120 ≤ q.toNat ∨ q.toNat + 8 ≤ (dataPtr rec).toNat) :
      s2.readU64 q = s0.readU64 q := by
    have hM0 : dataPtr rec + BidOff.magic = dataPtr rec := UInt64.add_zero _
    rw [hs2, hM0, hWU32Out _ _ _ _ (by omega) hq (by omega)]
    exact readU64_eq_of_memEqRange hq (fun x hx => hZwSpan.2.1 x (fun hin => by
      unfold inSpan at hx hin
      change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at hx
      change (dataPtr rec).toNat ≤ x.toNat ∧ x.toNat < (dataPtr rec).toNat + 120 at hin
      omega))
  have hRL2 : s2.readU64 (rec + ABI.accLamportsOffset) = s0.readU64 (rec + ABI.accLamportsOffset) :=
    hS2Eq (by omega) (by omega)
  have hBL2 : s2.readU64 (bidder + ABI.accLamportsOffset) = s0.readU64 (bidder + ABI.accLamportsOffset) :=
    hS2Eq (by omega) (by omega)
  have hS5EqC {q : Ptr} (hq : q.toNat + 8 ≤ 2 ^ 64)
      (hOutR : rec.toNat + 208 ≤ q.toNat ∨ q.toNat + 8 ≤ rec.toNat)
      (hOutB : bidder.toNat + 88 ≤ q.toNat ∨ q.toNat + 8 ≤ bidder.toNat) :
      s5.readU64 q = s0.readU64 q := by
    rw [hs5, hWU64Out _ _ _ _ (by omega) hq (by omega),
      hs4, hWU64Out _ _ _ _ (by omega) hq (by omega)]
    exact hS2Eq hq (by omega)
  have hCB5 : s5.readU64 (dataPtr ep + EpochOff.claimedBids) = s0.readU64 (dataPtr ep + EpochOff.claimedBids) :=
    hS5EqC (by omega) (by omega) (by omega)
  have hPend8 : s8.readU64 (dataPtr cfg + RewOff.pendingClaims) = s0.readU64 (dataPtr cfg + RewOff.pendingClaims) := by
    rw [hs8, hWU64Out _ _ _ _ (by omega) (by omega) (by omega)]
    exact hS5EqC (by omega) (by omega) (by omega)
  have hRoll8 : s8.readU64 (dataPtr cfg + RewOff.rolloverQuote) = s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) := by
    rw [hs8, hWU64Out _ _ _ _ (by omega) (by omega) (by omega)]
    exact hS5EqC (by omega) (by omega) (by omega)
  have hRL8 : s8.readU64 (rec + ABI.accLamportsOffset) = 0 := by
    rw [hs8, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hs5, readU64_writeU64_same']
  have hBL8 : s8.readU64 (bidder + ABI.accLamportsOffset) =
      s0.readU64 (bidder + ABI.accLamportsOffset) + s0.readU64 (rec + ABI.accLamportsOffset) := by
    rw [hs8, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
      hs5, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
      hs4, readU64_writeU64_same', hBL2, hRL2]
  have hCB8 : s8.readU64 (dataPtr ep + EpochOff.claimedBids) =
      s0.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt := by
    rw [hs8, readU64_writeU64_same', hCB5]
  have hFr8 : MemStackOr s0 s8 (fun x =>
      inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x ∨
      inSpan (dataPtr rec) 120 x ∨ inSpan (rec + ABI.accLamportsOffset) 8 x ∨
      inSpan (bidder + ABI.accLamportsOffset) 8 x) := by
    intro x hx
    have hNotE : ¬ inSpan (dataPtr ep) 112 x := fun h => hx (Or.inr (Or.inr (Or.inl h)))
    have hNotR : ¬ inSpan (dataPtr rec) 120 x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotRL : ¬ inSpan (rec + ABI.accLamportsOffset) 8 x :=
      fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hNotBL : ¬ inSpan (bidder + ABI.accLamportsOffset) 8 x :=
      fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    have hM0 : dataPtr rec + BidOff.magic = dataPtr rec := UInt64.add_zero _
    rw [hs8, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hNotE (by
      unfold inSpan at hin ⊢
      change (dataPtr ep).toNat ≤ x.toNat ∧ x.toNat < (dataPtr ep).toNat + 112
      change (dataPtr ep + EpochOff.claimedBids).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr ep + EpochOff.claimedBids).toNat + 8 at hin
      omega)),
      hs5, mem_writeU64_outside_span _ _ _ _ (by omega) hNotRL,
      hs4, mem_writeU64_outside_span _ _ _ _ (by omega) hNotBL,
      hs2, hM0, mem_writeU32_outside_span _ _ _ _ (by omega) (fun hin => hNotR (by
        unfold inSpan at hin ⊢
        change (dataPtr rec).toNat ≤ x.toNat ∧ x.toNat < (dataPtr rec).toNat + 120
        change (dataPtr rec).toNat ≤ x.toNat ∧ x.toNat < (dataPtr rec).toNat + 4 at hin
        omega))]
    exact hZwSpan.2.1 x hNotR
  have hMeta8 : s8.cpiHandler = s0.cpiHandler ∧ s8.callerProgramId = s0.callerProgramId ∧
      s8.slot = s0.slot ∧ s8.callerSlotPrivileges = s0.callerSlotPrivileges ∧ s8.stackSp = s0.stackSp := by
    rw [hs8, hs5, hs4, hs2]
    exact hZwMeta
  have hCQ8 : s8.readU64 (dataPtr ep + EpochOff.claimedQuote) = s0.readU64 (dataPtr ep + EpochOff.claimedQuote) := by
    rw [hs8, hWU64Out _ _ _ _ (by omega) (by omega) (by omega)]
    exact hS5EqC (by omega) (by omega) (by omega)
  have hQP8 : s8.readU64 (dataPtr ep + EpochOff.quotePaid) = s0.readU64 (dataPtr ep + EpochOff.quotePaid) := by
    rw [hs8, hWU64Out _ _ _ _ (by omega) (by omega) (by omega)]
    exact hS5EqC (by omega) (by omega) (by omega)
  have hBrSplit : ∃ s9,
      s9.cpiHandler = s8.cpiHandler ∧ s9.callerProgramId = s8.callerProgramId ∧
      s9.slot = s8.slot ∧ s9.callerSlotPrivileges = s8.callerSlotPrivileges ∧ s9.stackSp = s8.stackSp ∧
      MemStackOr s8 s9 (fun x => inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) ∧
      s9.readU64 (rec + ABI.accLamportsOffset) = 0 ∧
      s9.readU64 (bidder + ABI.accLamportsOffset) =
        s0.readU64 (bidder + ABI.accLamportsOffset) + s0.readU64 (rec + ABI.accLamportsOffset) ∧
      s9.readU64 (dataPtr ep + EpochOff.claimedBids) = s0.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt ∧
      s9.readU64 (dataPtr ep + EpochOff.claimedQuote) = s0.readU64 (dataPtr ep + EpochOff.claimedQuote) + pay ∧
      (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat < 2 ^ 64 ∧
      s9.readU64 (dataPtr ep + EpochOff.quotePaid) = s0.readU64 (dataPtr ep + EpochOff.quotePaid) ∧
      s9.readU64 (dataPtr cfg + RewOff.pendingClaims) = s0.readU64 (dataPtr cfg + RewOff.pendingClaims) - pay ∧
      pay ≤ s0.readU64 (dataPtr cfg + RewOff.pendingClaims) ∧
      s9.readU64 (dataPtr cfg + RewOff.rolloverQuote) = s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) ∧
      (do
        if totBids > 0 && s5.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt == totBids then
          let curClaimedQ ← loadU64 (dataPtr ep) EpochOff.claimedQuote
          let quotePaid   ← loadU64 (dataPtr ep) EpochOff.quotePaid
          let dust        ← LeanSVM.checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if dust > 0 then
            let newPend ← LeanSVM.checkedSub64
              (← loadU64 (dataPtr cfg) RewOff.pendingClaims) dust Err.arithmeticOverflow
            let newRoll ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.rolloverQuote) dust
            storeU64 (dataPtr cfg) RewOff.pendingClaims newPend
            storeU64 (dataPtr cfg) RewOff.rolloverQuote newRoll
            storeU64 (dataPtr ep) EpochOff.claimedQuote quotePaid
        tail) s9 = .ok () sPost := by
    by_cases hPayPos : pay > 0
    · rw [ite_eq_left hPayPos] at hEff11
      rcases (bind_ok_iff _ _ _ _ _).mp hEff11 with ⟨_, _, hLd1, hBr1⟩
      cases hLd1
      rcases (bind_ok_iff _ _ _ _ _).mp hBr1 with ⟨newCQ, u1, hAddCQ, hBr1⟩
      obtain ⟨hNCQ, hCQNW, hU1⟩ := hChkAdd hAddCQ
      subst hNCQ
      rw [hU1] at hBr1
      rcases (bind_ok_iff _ _ _ _ _).mp hBr1 with ⟨_, _, hLd2, hBr1⟩
      cases hLd2
      rcases (bind_ok_iff _ _ _ _ _).mp hBr1 with ⟨_, u2, hReqCQ, hBr1⟩
      rw [(require_ok_elim hReqCQ).2] at hBr1
      rcases (bind_ok_iff _ _ _ _ _).mp hBr1 with ⟨_, u3, hStCQ, hBr1⟩
      have hu3 : u3 = s8.writeU64 (dataPtr ep + EpochOff.claimedQuote)
          (s8.readU64 (dataPtr ep + EpochOff.claimedQuote) + pay) := storeU64_ok_elim hStCQ
      rcases (bind_ok_iff _ _ _ _ _).mp hBr1 with ⟨curP, _, hLdP, hBr1⟩
      cases hLdP
      rcases (bind_ok_iff _ _ _ _ _).mp hBr1 with ⟨newP, u4, hSubP, hBr1⟩
      obtain ⟨hNP, hPayLeP, hU4⟩ := hChkSub hSubP
      subst hNP
      rw [hU4] at hBr1
      rcases (bind_ok_iff _ _ _ _ _).mp hBr1 with ⟨_, s9, hStP, hBr2⟩
      have hs9 : s9 = u3.writeU64 (dataPtr cfg + RewOff.pendingClaims)
          (u3.readU64 (dataPtr cfg + RewOff.pendingClaims) - pay) := storeU64_ok_elim hStP
      have hPU3 : u3.readU64 (dataPtr cfg + RewOff.pendingClaims) =
          s0.readU64 (dataPtr cfg + RewOff.pendingClaims) := by
        rw [hu3, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hPend8]
      refine ⟨s9, (by
        rw [hs9, hu3]
        rfl), (by
        rw [hs9, hu3]
        rfl), (by
        rw [hs9, hu3]
        rfl), (by
        rw [hs9, hu3]
        rfl), (by
        rw [hs9, hu3]
        rfl), ?_, ?_, ?_, ?_, ?_, hCQ8 ▸ hCQNW, ?_, ?_, hPU3 ▸ hPayLeP, ?_, hBr2⟩
      · intro x hx
        have hNotC : ¬ inSpan (dataPtr cfg) 408 x := fun h => hx (Or.inr (Or.inl h))
        have hNotE : ¬ inSpan (dataPtr ep) 112 x := fun h => hx (Or.inr (Or.inr h))
        rw [hs9, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hNotC (by
          unfold inSpan at hin ⊢
          change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408
          change (dataPtr cfg + RewOff.pendingClaims).toNat ≤ x.toNat ∧
            x.toNat < (dataPtr cfg + RewOff.pendingClaims).toNat + 8 at hin
          omega)),
          hu3, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hNotE (by
            unfold inSpan at hin ⊢
            change (dataPtr ep).toNat ≤ x.toNat ∧ x.toNat < (dataPtr ep).toNat + 112
            change (dataPtr ep + EpochOff.claimedQuote).toNat ≤ x.toNat ∧
              x.toNat < (dataPtr ep + EpochOff.claimedQuote).toNat + 8 at hin
            omega))]
      · rw [hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
          hu3, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hRL8]
      · rw [hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
          hu3, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hBL8]
      · rw [hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
          hu3, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hCB8]
      · rw [hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hu3, readU64_writeU64_same', hCQ8]
      · rw [hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
          hu3, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hQP8]
      · rw [hs9, readU64_writeU64_same', hPU3]
      · rw [hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
          hu3, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hRoll8]
    · rw [ite_eq_right hPayPos] at hEff11
      have hPay0 : pay = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hp =>
        hPayPos (UInt64.lt_iff_toNat_lt.mpr hp))
      rw [hPay0, UInt64.sub_zero, UInt64.add_zero]
      exact ⟨s8, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hRL8, hBL8, hCB8, hCQ8,
        (by
          have := (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat_lt
          change (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + 0 < 2 ^ 64
          omega),
        hQP8, hPend8, UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), hRoll8, hEff11⟩
  obtain ⟨s9, hS9H, hS9P, hS9Sl, hS9Pr, hS9Sp, hS9Fr, hS9RL, hS9BL, hS9CB,
    hS9CQ, hCQNW, hS9QP, hS9Pend, hPayLeP, hS9Roll, hBr2⟩ := hBrSplit
  have hCQAddN : (s0.readU64 (dataPtr ep + EpochOff.claimedQuote) + pay).toNat =
      (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hCQNW]
  have hPendSubN : (s0.readU64 (dataPtr cfg + RewOff.pendingClaims) - pay).toNat =
      (s0.readU64 (dataPtr cfg + RewOff.pendingClaims)).toNat - pay.toNat :=
    UInt64.toNat_sub_of_le _ _ hPayLeP
  have hPayLePN := UInt64.le_iff_toNat_le.mp hPayLeP
  have hFinal : ∃ sEff,
      sEff.cpiHandler = s9.cpiHandler ∧ sEff.callerProgramId = s9.callerProgramId ∧
      sEff.slot = s9.slot ∧ sEff.callerSlotPrivileges = s9.callerSlotPrivileges ∧ sEff.stackSp = s9.stackSp ∧
      MemStackOr s9 sEff (fun x => inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) ∧
      sEff.readU64 (rec + ABI.accLamportsOffset) = 0 ∧
      sEff.readU64 (bidder + ABI.accLamportsOffset) =
        s0.readU64 (bidder + ABI.accLamportsOffset) + s0.readU64 (rec + ABI.accLamportsOffset) ∧
      sEff.readU64 (dataPtr ep + EpochOff.claimedBids) = s0.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt ∧
      (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat ≤
        (sEff.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat ∧
      (sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat =
        (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat +
          ((sEff.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat -
            ((s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat)) ∧
      (0 < totBids ∧ sEff.readU64 (dataPtr ep + EpochOff.claimedBids) = totBids →
        sEff.readU64 (dataPtr ep + EpochOff.claimedQuote) = s0.readU64 (dataPtr ep + EpochOff.quotePaid) ∧
        (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat ≤
          (s0.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat ∧
        (sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat =
          (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat +
            ((s0.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat -
              ((s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat))) ∧
      (totBids = 0 ∨ sEff.readU64 (dataPtr ep + EpochOff.claimedBids) ≠ totBids →
        sEff.readU64 (dataPtr ep + EpochOff.claimedQuote) =
          s0.readU64 (dataPtr ep + EpochOff.claimedQuote) + pay ∧
        sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
          s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)) ∧
      (sEff.readU64 (dataPtr cfg + RewOff.pendingClaims)).toNat +
        (sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pay.toNat =
        (s0.readU64 (dataPtr cfg + RewOff.pendingClaims)).toNat +
          (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat ∧
      tail sEff = .ok () sPost := by
    by_cases hLast :
        (decide (totBids > 0) && (s5.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt == totBids)) = true
    · rw [ite_eq_left hLast] at hBr2
      have hLastParts : 0 < totBids ∧ s0.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt = totBids := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLast
        exact ⟨hLast.1, hCB5 ▸ hLast.2⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨curCQ, _, hLd1, hBr2⟩
      cases hLd1
      rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨qpVal, _, hLd2, hBr2⟩
      cases hLd2
      rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨dust, u1, hSubD, hBr2⟩
      obtain ⟨hDustEq, hCQLeQP, hU1⟩ := hChkSub hSubD
      subst hDustEq
      rw [hU1] at hBr2
      have hCQLeQPN : (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat ≤
          (s0.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat := by
        have hN := UInt64.le_iff_toNat_le.mp hCQLeQP
        rw [hS9CQ, hS9QP, hCQAddN] at hN
        exact hN
      have hDustN : (s9.readU64 (dataPtr ep + EpochOff.quotePaid) -
          s9.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat =
          (s0.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat -
            ((s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat) := by
        rw [UInt64.toNat_sub_of_le _ _ hCQLeQP, hS9QP, hS9CQ, hCQAddN]
      by_cases hDustPos : s9.readU64 (dataPtr ep + EpochOff.quotePaid) -
          s9.readU64 (dataPtr ep + EpochOff.claimedQuote) > 0
      · rw [ite_eq_left hDustPos] at hBr2
        rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨_, _, hLdP, hBr2⟩
        cases hLdP
        rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨newP, u2, hSubP, hBr2⟩
        obtain ⟨hNP, hDustLeP, hU2⟩ := hChkSub hSubP
        subst hNP
        rw [hU2] at hBr2
        rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨_, _, hLdR, hBr2⟩
        cases hLdR
        rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨newR, u3, hAddR, hBr2⟩
        obtain ⟨hNR, hRollNW, hU3⟩ := hChkAdd hAddR
        subst hNR
        rw [hU3] at hBr2
        rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨_, u4, hStP, hBr2⟩
        have hu4 : u4 = s9.writeU64 (dataPtr cfg + RewOff.pendingClaims)
            (s9.readU64 (dataPtr cfg + RewOff.pendingClaims) -
              (s9.readU64 (dataPtr ep + EpochOff.quotePaid) -
                s9.readU64 (dataPtr ep + EpochOff.claimedQuote))) := storeU64_ok_elim hStP
        rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨_, u5, hStR, hBr2⟩
        have hu5 : u5 = u4.writeU64 (dataPtr cfg + RewOff.rolloverQuote)
            (s9.readU64 (dataPtr cfg + RewOff.rolloverQuote) +
              (s9.readU64 (dataPtr ep + EpochOff.quotePaid) -
                s9.readU64 (dataPtr ep + EpochOff.claimedQuote))) := storeU64_ok_elim hStR
        rcases (bind_ok_iff _ _ _ _ _).mp hBr2 with ⟨_, sEff, hStCQ, hTailOk⟩
        have hsE : sEff = u5.writeU64 (dataPtr ep + EpochOff.claimedQuote)
            (s9.readU64 (dataPtr ep + EpochOff.quotePaid)) := storeU64_ok_elim hStCQ
        have hEffCQ : sEff.readU64 (dataPtr ep + EpochOff.claimedQuote) =
            s0.readU64 (dataPtr ep + EpochOff.quotePaid) := by
          rw [hsE, readU64_writeU64_same', hS9QP]
        have hEffRoll : sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
            s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) +
              (s9.readU64 (dataPtr ep + EpochOff.quotePaid) -
                s9.readU64 (dataPtr ep + EpochOff.claimedQuote)) := by
          rw [hsE, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu5, readU64_writeU64_same', hS9Roll]
        have hEffPend : sEff.readU64 (dataPtr cfg + RewOff.pendingClaims) =
            (s0.readU64 (dataPtr cfg + RewOff.pendingClaims) - pay) -
              (s9.readU64 (dataPtr ep + EpochOff.quotePaid) -
                s9.readU64 (dataPtr ep + EpochOff.claimedQuote)) := by
          rw [hsE, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu5, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu4, readU64_writeU64_same', hS9Pend]
        have hEffRollN : (sEff.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat =
            (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat +
              ((s0.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat -
                ((s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat)) := by
          rw [hEffRoll, UInt64.toNat_add, Nat.mod_eq_of_lt (hS9Roll ▸ hRollNW), hDustN]
        have hEffCB : sEff.readU64 (dataPtr ep + EpochOff.claimedBids) =
            s0.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt := by
          rw [hsE, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu5, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu4, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hS9CB]
        refine ⟨sEff, (by
          rw [hsE, hu5, hu4]
          rfl), (by
          rw [hsE, hu5, hu4]
          rfl), (by
          rw [hsE, hu5, hu4]
          rfl), (by
          rw [hsE, hu5, hu4]
          rfl), (by
          rw [hsE, hu5, hu4]
          rfl), ?_, ?_, ?_, hEffCB, (by
            rw [hEffCQ]
            exact hCQLeQPN), (by
            rw [hEffCQ]
            exact hEffRollN),
          fun _ => ⟨hEffCQ, hCQLeQPN, hEffRollN⟩,
          fun hNotL => by
            rcases hNotL with hT0 | hNeT
            · have := UInt64.lt_iff_toNat_lt.mp hLastParts.1
              rw [hT0] at this
              exact absurd this (by decide)
            · exact absurd (hEffCB.trans hLastParts.2) hNeT,
          ?_, hTailOk⟩
        · intro x hx
          have hNotC : ¬ inSpan (dataPtr cfg) 408 x := fun h => hx (Or.inr (Or.inl h))
          have hNotE : ¬ inSpan (dataPtr ep) 112 x := fun h => hx (Or.inr (Or.inr h))
          rw [hsE, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hNotE (by
            unfold inSpan at hin ⊢
            change (dataPtr ep).toNat ≤ x.toNat ∧ x.toNat < (dataPtr ep).toNat + 112
            change (dataPtr ep + EpochOff.claimedQuote).toNat ≤ x.toNat ∧
              x.toNat < (dataPtr ep + EpochOff.claimedQuote).toNat + 8 at hin
            omega)),
            hu5, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hNotC (by
              unfold inSpan at hin ⊢
              change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408
              change (dataPtr cfg + RewOff.rolloverQuote).toNat ≤ x.toNat ∧
                x.toNat < (dataPtr cfg + RewOff.rolloverQuote).toNat + 8 at hin
              omega)),
            hu4, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hNotC (by
              unfold inSpan at hin ⊢
              change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408
              change (dataPtr cfg + RewOff.pendingClaims).toNat ≤ x.toNat ∧
                x.toNat < (dataPtr cfg + RewOff.pendingClaims).toNat + 8 at hin
              omega))]
        · rw [hsE, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu5, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu4, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hS9RL]
        · rw [hsE, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu5, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
            hu4, hWU64Out _ _ _ _ (by omega) (by omega) (by omega), hS9BL]
        · have hDustLeP' : s9.readU64 (dataPtr ep + EpochOff.quotePaid) -
              s9.readU64 (dataPtr ep + EpochOff.claimedQuote) ≤
              s0.readU64 (dataPtr cfg + RewOff.pendingClaims) - pay := by
            rw [← hS9Pend]
            exact hDustLeP
          have hDustLePN := UInt64.le_iff_toNat_le.mp hDustLeP'
          rw [hPendSubN, hDustN] at hDustLePN
          rw [hEffPend, UInt64.toNat_sub_of_le _ _ hDustLeP', hPendSubN, hDustN, hEffRollN]
          have hA : ∀ p r q c d : Nat, q ≤ p → d ≤ p - q → (p - q - d) + (r + d) + q = p + r := by
            intro p r q c d h1 h2
            omega
          exact hA _ _ _ 0 _ hPayLePN hDustLePN
      · rw [ite_eq_right hDustPos] at hBr2
        have hDust0 : s9.readU64 (dataPtr ep + EpochOff.quotePaid) -
            s9.readU64 (dataPtr ep + EpochOff.claimedQuote) = 0 :=
          UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hp =>
            hDustPos (UInt64.lt_iff_toNat_lt.mpr hp))
        have hCQE : s9.readU64 (dataPtr ep + EpochOff.claimedQuote) =
            s0.readU64 (dataPtr ep + EpochOff.quotePaid) := by
          have hSub0 : (s9.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat -
              (s9.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat = 0 := by
            rw [← UInt64.toNat_sub_of_le _ _ hCQLeQP, hDust0]
            rfl
          have hLeN := UInt64.le_iff_toNat_le.mp hCQLeQP
          rw [← hS9QP]
          exact UInt64.toNat_inj.mp (by omega)
        have hQPEqN : (s0.readU64 (dataPtr ep + EpochOff.quotePaid)).toNat =
            (s0.readU64 (dataPtr ep + EpochOff.claimedQuote)).toNat + pay.toNat := by
          rw [← hCQE, hS9CQ, hCQAddN]
        refine ⟨s9, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hS9RL, hS9BL, hS9CB,
          (by
            rw [hS9CQ, hCQAddN]
            exact Nat.le_refl _),
          (by
            rw [hS9Roll, hS9CQ, hCQAddN, Nat.sub_self, Nat.add_zero]),
          fun _ => ⟨hCQE, hCQLeQPN, by
            rw [hS9Roll, hQPEqN, Nat.sub_self, Nat.add_zero]⟩,
          fun hNotL => by
            rcases hNotL with hT0 | hNeT
            · have := UInt64.lt_iff_toNat_lt.mp hLastParts.1
              rw [hT0] at this
              exact absurd this (by decide)
            · exact absurd (hS9CB.trans hLastParts.2) hNeT,
          (by
            rw [hS9Pend, hS9Roll, hPendSubN]
            have hA : ∀ p r q : Nat, q ≤ p → (p - q) + r + q = p + r := by
              intro p r q h1
              omega
            exact hA _ _ _ hPayLePN), hBr2⟩
    · rw [ite_eq_right hLast] at hBr2
      have hNotLast : totBids = 0 ∨ s0.readU64 (dataPtr ep + EpochOff.claimedBids) + bidAmt ≠ totBids := by
        by_cases hT0 : totBids = 0
        · exact Or.inl hT0
        · right
          intro hEq
          have hPosT : totBids > 0 := UInt64.lt_iff_toNat_lt.mpr
            (Nat.pos_of_ne_zero fun hz => hT0 (UInt64.toNat_inj.mp hz))
          exact hLast (by simp [hPosT, hCB5, hEq])
      refine ⟨s9, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hS9RL, hS9BL, hS9CB,
        (by
          rw [hS9CQ, hCQAddN]
          exact Nat.le_refl _),
        (by
          rw [hS9Roll, hS9CQ, hCQAddN, Nat.sub_self, Nat.add_zero]),
        (fun hL => by
          rcases hNotLast with hT0 | hNeT
          · have := UInt64.lt_iff_toNat_lt.mp hL.1
            rw [hT0] at this
            exact absurd this (by decide)
          · exact absurd (hS9CB.symm.trans hL.2) hNeT),
        fun _ => ⟨hS9CQ, hS9Roll⟩,
        (by
          rw [hS9Pend, hS9Roll, hPendSubN]
          have hA : ∀ p r q : Nat, q ≤ p → (p - q) + r + q = p + r := by
            intro p r q h1
            omega
          exact hA _ _ _ hPayLePN), hBr2⟩
  obtain ⟨sEff, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14, hTailOk⟩ := hFinal
  refine ⟨sEff, hF1.trans (hS9H.trans hMeta8.1),
    hF2.trans (hS9P.trans hMeta8.2.1),
    hF3.trans (hS9Sl.trans hMeta8.2.2.1),
    hF4.trans (hS9Pr.trans hMeta8.2.2.2.1),
    hF5.trans (hS9Sp.trans hMeta8.2.2.2.2), ?_,
    hF7, hF8, ?_, hF9, ?_, ?_, hF10, hF11, hF12, hF13, hF14, hTailOk⟩
  · intro x hx
    have hCE : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) := by
      rintro (h1 | h2 | h3)
      · exact hx (Or.inl h1)
      · exact hx (Or.inr (Or.inl h2))
      · exact hx (Or.inr (Or.inr (Or.inl h3)))
    exact (hF6 x hCE).trans ((hS9Fr x hCE).trans (hFr8 x hx))
  · rw [hBL2, hRL2] at hLamNW
    exact hLamNW
  · rw [hCB5] at hCBNW
    exact hCBNW
  · rw [hF9, ← hCB5]
    exact hCBLe

theorem claimQuote_prefix_extract {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) {sPost : SvmState}
    (hRun : handleClaimQuote ACC_MEM_LO S.slots.sPre = .ok () sPost) :
    9 ≤ ms.length ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 3 + ABI.accIsSignerOffset) ≠ 0 ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 2 + ABI.accIsWritableOffset) ≠ 0 ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 3 + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 2)) ≠
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) ∧
    S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = RewOff.size ∧
    S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = EpochOff.size ∧
    S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) = BidOff.size ∧
    S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) = 1 ∧
    S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) = MAGIC_BID ∧
    readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) =
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) ∧
    readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) =
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 1)) ∧
    readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) =
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) ∧
    S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.epochId) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId) ∧
    readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault) ∧
    readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 7)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteMint) ∧
    readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) ≠
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 6)) ∧
    ∃ sEff : SvmState,
      let qPot := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot)
      let virtBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)
      let totBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)
      let bidAmt := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount)
      let epId := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId)
      let pay := UInt64.ofNat (batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat)
      StackRoom sEff 449 ∧ sEff.cpiHandler = defaultCpiHandler ∧
      sEff.callerProgramId = S.slots.sPre.callerProgramId ∧ sEff.slot = S.slots.sPre.slot ∧
      sEff.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
      MemStackOr S.slots.sPre sEff (fun x =>
        inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x ∨
        inSpan (dataPtr (S.slots.slotPtr 2)) 120 x ∨
        inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨
        inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      sEff.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0 ∧
      sEff.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) +
          S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) ∧
      (S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset)).toNat +
        (S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset)).toNat < 2 ^ 64 ∧
      sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) + bidAmt ∧
      (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids)).toNat +
        bidAmt.toNat < 2 ^ 64 ∧
      sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) ≤ totBids ∧
      (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote)).toNat + pay.toNat ≤
        (sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote)).toNat ∧
      (sEff.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)).toNat =
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)).toNat +
          ((sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote)).toNat -
            ((S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote)).toNat +
              pay.toNat)) ∧
      (0 < totBids ∧ sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) = totBids →
        sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) ∧
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote)).toNat + pay.toNat ≤
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid)).toNat ∧
        (sEff.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)).toNat =
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)).toNat +
            ((S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid)).toNat -
              ((S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote)).toNat +
                pay.toNat))) ∧
      (totBids = 0 ∨ sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) ≠ totBids →
        sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) + pay ∧
        sEff.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)) ∧
      (sEff.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims)).toNat +
        (sEff.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)).toNat + pay.toNat =
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims)).toNat +
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)).toNat ∧
      (do
        if pay > 0 then
          let qDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.quoteDecimals
          let bump ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump
          CPI.tokenTransferCheckedSigned (S.slots.slotPtr 8) (S.slots.slotPtr 5) (S.slots.slotPtr 7)
            (S.slots.slotPtr 6) (S.slots.slotPtr 4) pay qDec
            TAG_REW_AUTH (keyPtr (S.slots.slotPtr 0)) bump
        log64 EVT_CLAIM_QUOTE epId bidAmt pay
          (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote)) sEff = .ok () sPost := by
  have hParseS := (TxForward.fwd_parseIxOnly S.slots).run
  have peelReq {cnd : Bool} {err : UInt64} {f : Unit → SolanaM Unit} {u v : SvmState}
      (h : (SolanaM.require cnd err >>= f) u = .ok () v) : cnd = true ∧ f () u = .ok () v := by
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, w, hw, hf⟩
    have hE := require_ok_elim hw
    rw [hE.2] at hf
    exact ⟨hE.1, hf⟩
  have peelNc {p : AccountView} {f : AccountView → SolanaM Unit} {u v : SvmState}
      (h : (AccountView.nextCursor p >>= f) u = .ok () v) :
      ∃ q, AccountView.nextCursor p u = .ok q u ∧ f q u = .ok () v := by
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨q, w, hw, hf⟩
    have hW := nextCursor_state_eq hw
    rw [hW] at hw hf
    exact ⟨q, hw, hf⟩
  have peelNd {p : AccountView} {f : Unit → SolanaM Unit} {u v : SvmState}
      (h : (RewardModule.requireNonDup p >>= f) u = .ok () v) : f () u = .ok () v := by
    unfold RewardModule.requireNonDup AccountView.requireNonDup rawLoadU8 at h
    simp only [bind_assoc] at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, hLd, hr2⟩
    cases hLd
    exact (peelReq hr2).2
  have peelPkEq {a b : Ptr} {err : UInt64} {f : Unit → SolanaM Unit} {u v : SvmState}
      (h : (pubkeyEq a b >>= fun r => SolanaM.require r err >>= f) u = .ok () v) :
      readPubkey u a = readPubkey u b ∧ f () u = .ok () v := by
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨r, w, hw, hf⟩
    have hP := (pubkeyEq_ok_iff a b r u w).mp hw
    rw [hP.2] at hf
    obtain ⟨hr, hf'⟩ := peelReq hf
    rw [hr] at hP
    exact ⟨of_decide_eq_true hP.1.symm, hf'⟩
  have peelPkNe {a b : Ptr} {err : UInt64} {f : Unit → SolanaM Unit} {u v : SvmState}
      (h : (pubkeyEq a b >>= fun r => SolanaM.require (!r) err >>= f) u = .ok () v) :
      readPubkey u a ≠ readPubkey u b ∧ f () u = .ok () v := by
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨r, w, hw, hf⟩
    have hP := (pubkeyEq_ok_iff a b r u w).mp hw
    rw [hP.2] at hf
    obtain ⟨hr, hf'⟩ := peelReq hf
    have hrF : r = false := by
      cases r
      · rfl
      · cases hr
    rw [hrF] at hP
    exact ⟨of_decide_eq_false hP.1.symm, hf'⟩
  have peelReqKey {a b : Ptr} {err : UInt64} {f : Unit → SolanaM Unit} {u v : SvmState}
      (h : (requireKeyEq a b err >>= f) u = .ok () v) :
      readPubkey u a = readPubkey u b ∧ f () u = .ok () v := by
    unfold requireKeyEq at h
    simp only [bind_assoc] at h
    exact peelPkEq h
  unfold handleClaimQuote at hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨⟨n, cfg0, _, prog0⟩, s0, hp, hr⟩
  have hEq0 := hp.symm.trans hParseS
  cases hEq0
  obtain ⟨hGe9, hr⟩ := peelReq hr
  have hLen9 : 9 ≤ ms.length := by
    have hGe : (9 : UInt64).toNat ≤ (UInt64.ofNat ms.length).toNat :=
      UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe9)
    rw [UInt64.toNat_ofNat'] at hGe
    exact Nat.le_trans hGe (Nat.mod_le _ _)
  obtain ⟨q1, hq1, hr⟩ := peelNc hr
  have hq1E := slotPtr_of_nextCursor S (by omega) hq1
  subst hq1E
  obtain ⟨q2, hq2, hr⟩ := peelNc hr
  have hq2E := slotPtr_of_nextCursor S (by omega) hq2
  subst hq2E
  obtain ⟨q3, hq3, hr⟩ := peelNc hr
  have hq3E := slotPtr_of_nextCursor S (by omega) hq3
  subst hq3E
  obtain ⟨q4, hq4, hr⟩ := peelNc hr
  have hq4E := slotPtr_of_nextCursor S (by omega) hq4
  subst hq4E
  obtain ⟨q5, hq5, hr⟩ := peelNc hr
  have hq5E := slotPtr_of_nextCursor S (by omega) hq5
  subst hq5E
  obtain ⟨q6, hq6, hr⟩ := peelNc hr
  have hq6E := slotPtr_of_nextCursor S (by omega) hq6
  subst hq6E
  obtain ⟨q7, hq7, hr⟩ := peelNc hr
  have hq7E := slotPtr_of_nextCursor S (by omega) hq7
  subst hq7E
  obtain ⟨q8, hq8, hr⟩ := peelNc hr
  have hq8E := slotPtr_of_nextCursor S (by omega) hq8
  subst hq8E
  have hr := peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd hr))))))))
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨bSig, _, hLdSig, hr⟩
  cases hLdSig
  obtain ⟨hSigT, hr⟩ := peelReq hr
  have hSig3 : S.slots.sPre.readU8 (S.slots.slotPtr 3 + ABI.accIsSignerOffset) ≠ 0 := bne_iff_ne.mp hSigT
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨bW0, _, hLdW0, hr⟩
  cases hLdW0
  obtain ⟨hW0T, hr⟩ := peelReq hr
  have hW0 : S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 := bne_iff_ne.mp hW0T
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨bW1, _, hLdW1, hr⟩
  cases hLdW1
  obtain ⟨hW1T, hr⟩ := peelReq hr
  have hW1 : S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 := bne_iff_ne.mp hW1T
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨bW2, _, hLdW2, hr⟩
  cases hLdW2
  obtain ⟨hW2T, hr⟩ := peelReq hr
  have hW2 : S.slots.sPre.readU8 (S.slots.slotPtr 2 + ABI.accIsWritableOffset) ≠ 0 := bne_iff_ne.mp hW2T
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨bW3, _, hLdW3, hr⟩
  cases hLdW3
  obtain ⟨hW3T, hr⟩ := peelReq hr
  have hW3 : S.slots.sPre.readU8 (S.slots.slotPtr 3 + ABI.accIsWritableOffset) ≠ 0 := bne_iff_ne.mp hW3T
  obtain ⟨hNe23, hr⟩ := peelPkNe hr
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨_, sCfg, hChkCfg, hr⟩
  have ⟨hDL0, hSCfg⟩ : S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = RewOff.size ∧
      sCfg = S.slots.sPre := by
    unfold checkRewardCfg at hChkCfg
    rcases (bind_ok_iff _ _ _ _ _).mp hChkCfg with ⟨r0, w0, h0, hChkCfg⟩
    rw [((pubkeyEq_ok_iff _ _ r0 _ w0).mp h0).2] at hChkCfg
    obtain ⟨_, hChkCfg⟩ := peelReq hChkCfg
    rcases (bind_ok_iff _ _ _ _ _).mp hChkCfg with ⟨dl0, _, hLd0, hChkCfg⟩
    cases hLd0
    obtain ⟨hDl0, hChkCfg⟩ := peelReq hChkCfg
    rcases (bind_ok_iff _ _ _ _ _).mp hChkCfg with ⟨_, _, hLdM, hChkCfg⟩
    cases hLdM
    exact ⟨beq_iff_eq.mp hDl0, (require_ok_elim hChkCfg).2⟩
  rw [hSCfg] at hr
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨_, sEp, hChkEp, hr⟩
  have ⟨hDL1, hSEp⟩ : S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = EpochOff.size ∧
      sEp = S.slots.sPre := by
    unfold checkEpochAcc at hChkEp
    rcases (bind_ok_iff _ _ _ _ _).mp hChkEp with ⟨r1, w1, h1, hChkEp⟩
    rw [((pubkeyEq_ok_iff _ _ r1 _ w1).mp h1).2] at hChkEp
    obtain ⟨_, hChkEp⟩ := peelReq hChkEp
    rcases (bind_ok_iff _ _ _ _ _).mp hChkEp with ⟨dl1, _, hLd1, hChkEp⟩
    cases hLd1
    obtain ⟨hDl1, hChkEp⟩ := peelReq hChkEp
    rcases (bind_ok_iff _ _ _ _ _).mp hChkEp with ⟨_, _, hLdM, hChkEp⟩
    cases hLdM
    obtain ⟨_, hChkEp⟩ := peelReq hChkEp
    rcases (bind_ok_iff _ _ _ _ _).mp hChkEp with ⟨r2, w2, h2, hChkEp⟩
    rw [((pubkeyEq_ok_iff _ _ r2 _ w2).mp h2).2] at hChkEp
    exact ⟨beq_iff_eq.mp hDl1, (require_ok_elim hChkEp).2⟩
  rw [hSEp] at hr
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨st1, _, hLdSt1, hr⟩
  cases hLdSt1
  obtain ⟨hSet1T, hr⟩ := peelReq hr
  have hSet1 : S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) = 1 :=
    beq_iff_eq.mp hSet1T
  obtain ⟨_, hr⟩ := peelPkEq hr
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨dl2, _, hLdDL2, hr⟩
  cases hLdDL2
  obtain ⟨hDL2T, hr⟩ := peelReq hr
  have hDL2 : S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) = BidOff.size :=
    beq_iff_eq.mp hDL2T
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨m2, _, hLdM2, hr⟩
  cases hLdM2
  obtain ⟨hM2T, hr⟩ := peelReq hr
  have hMag2 : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) = MAGIC_BID :=
    beq_iff_eq.mp hM2T
  obtain ⟨hBidCfg, hr⟩ := peelPkEq hr
  obtain ⟨hBidEp, hr⟩ := peelPkEq hr
  obtain ⟨hBidBid, hr⟩ := peelPkEq hr
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨epIdV, _, hLdEpId, hr⟩
  cases hLdEpId
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨rEpId, _, hLdREpId, hr⟩
  cases hLdREpId
  obtain ⟨hEpIdT, hr⟩ := peelReq hr
  have hBidEpId : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.epochId) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId) := beq_iff_eq.mp hEpIdT
  obtain ⟨hVaultEq, hr⟩ := peelPkEq hr
  obtain ⟨hMintEq, hr⟩ := peelPkEq hr
  obtain ⟨hNe56, hr⟩ := peelPkNe hr
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨_, sTok, hTokChk, hr⟩
  have hSTok : sTok = S.slots.sPre :=
    ((LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff _ _ _ _).mp hTokChk).1
  rw [hSTok] at hr
  obtain ⟨_, hr⟩ := peelReqKey hr
  obtain ⟨_, hr⟩ := peelReqKey hr
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨_, _, hLdQP, hr⟩
  cases hLdQP
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨_, _, hLdVB, hr⟩
  cases hLdVB
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨_, _, hLdTB, hr⟩
  cases hLdTB
  rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨_, _, hLdBA, hr⟩
  cases hLdBA
  let qPot := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot)
  let virtBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)
  let totBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)
  let bidAmt := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount)
  let payExp := UInt64.ofNat (batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat)
  have hPaySplit : ∃ (pay : UInt64) (sPay : SvmState),
      (pay = payExp ∨ (pay = 0 ∧ (bidAmt = 0 ∨ totBids = 0))) ∧
      StackRoom sPay 449 ∧ sPay.cpiHandler = defaultCpiHandler ∧
      sPay.callerProgramId = S.slots.sPre.callerProgramId ∧ sPay.slot = S.slots.sPre.slot ∧
      sPay.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
      MemStackOr S.slots.sPre sPay (fun _ => False) ∧
      (do
        CPI.zeroWords (dataPtr (S.slots.slotPtr 2)) 0 (BidOff.size >>> 3)
        storeU32 (dataPtr (S.slots.slotPtr 2)) BidOff.magic MAGIC_CLOSED
        let recLam ← AccountView.lamports (S.slots.slotPtr 2)
        let bidLam ← AccountView.lamports (S.slots.slotPtr 3)
        AccountView.setLamports (S.slots.slotPtr 3) (← LeanSVM.checkedAdd64 bidLam recLam)
        AccountView.setLamports (S.slots.slotPtr 2) 0
        let newClaimedBids ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedBids) bidAmt
        SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
        storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedBids newClaimedBids
        if pay > 0 then
          let newClaimed ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote) pay
          let quotePaid  ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid
          SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
          storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote newClaimed
          let newPend ← LeanSVM.checkedSub64
            (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) pay Err.arithmeticOverflow
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
        if totBids > 0 && newClaimedBids == totBids then
          let curClaimedQ ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote
          let quotePaid   ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid
          let dust        ← LeanSVM.checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if dust > 0 then
            let newPend ← LeanSVM.checkedSub64
              (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) dust Err.arithmeticOverflow
            let newRoll ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote) dust
            storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
            storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote newRoll
            storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote quotePaid
        if pay > 0 then
          let qDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.quoteDecimals
          let bump ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump
          CPI.tokenTransferCheckedSigned (S.slots.slotPtr 8) (S.slots.slotPtr 5) (S.slots.slotPtr 7)
            (S.slots.slotPtr 6) (S.slots.slotPtr 4) pay qDec
            TAG_REW_AUTH (keyPtr (S.slots.slotPtr 0)) bump
        log64 EVT_CLAIM_QUOTE (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId))
          bidAmt pay (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote)) sPay = .ok () sPost := by
    by_cases hPosBT : (decide (bidAmt > 0) && decide (totBids > 0)) = true
    · rw [ite_eq_left hPosBT] at hr
      have hBPos : 0 < bidAmt.toNat :=
        UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hPosBT).1)
      have hTPos : 0 < totBids.toNat :=
        UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hPosBT).2)
      rcases (bind_ok_iff _ _ _ _ _).mp hr with ⟨denom, sD, hAddD, hr1⟩
      have ⟨hDenEq, hDenNW, hSD⟩ : denom = totBids + virtBids ∧
          totBids.toNat + virtBids.toNat < 2 ^ 64 ∧ sD = S.slots.sPre := by
        unfold LeanSVM.checkedAdd64 at hAddD
        rcases (bind_ok_iff _ _ _ _ _).mp hAddD with ⟨_, w, hR, hP⟩
        have hRE := require_ok_elim hR
        rw [hRE.2] at hP
        cases hP
        have hGe : totBids.toNat ≤ (totBids + virtBids).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hRE.1)
        have htLt := totBids.toNat_lt
        have hvLt := virtBids.toNat_lt
        have hNW : totBids.toNat + virtBids.toNat < 2 ^ 64 := Classical.byContradiction fun hGe64 => by
          have hMod : (totBids.toNat + virtBids.toNat) % 2 ^ 64 = totBids.toNat + virtBids.toNat - 2 ^ 64 := by
            rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hGe64), Nat.mod_eq_of_lt (by omega)]
          have hAdd : (totBids + virtBids).toNat = (totBids.toNat + virtBids.toNat) % 2 ^ 64 :=
            UInt64.toNat_add totBids virtBids
          omega
        exact ⟨rfl, hNW, rfl⟩
      subst hDenEq
      rw [hSD] at hr1
      rcases (bind_ok_iff _ _ _ _ _).mp hr1 with ⟨pay, sPay, hMd, hRest⟩
      have hMdNat := LeanSVM.Verify.UInt64ArithAuto.mulDiv64_nat (by
        change 8 ≤ STACK_MEM_HI.toNat
        decide) hMd
      have hMdFr := mulDiv64_memStackOr (k := 449) (by
        refine ⟨by
          change 449 + 8 ≤ STACK_MEM_HI.toNat
          decide, Nat.le_refl _⟩) hMd
      have hMdSt := MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hMd
      have hPayEq : pay = payExp := by
        apply UInt64.toNat_inj.mp
        dsimp only [payExp]
        unfold batchPayoutNat
        have hNe0 : totBids.toNat + virtBids.toNat ≠ 0 := by omega
        rw [ite_eq_right hNe0, UInt64.toNat_ofNat', hMdNat.1, u64_add_toNat_noWrap hDenNW]
        exact (Nat.mod_eq_of_lt (by
              rw [← u64_add_toNat_noWrap hDenNW]
              exact hMdNat.2.1)).symm
      have hMetaEq : sPay.cpiHandler = defaultCpiHandler ∧
          sPay.callerProgramId = S.slots.sPre.callerProgramId ∧
          sPay.slot = S.slots.sPre.slot ∧
          sPay.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by
        rcases hMdSt with rfl | rfl
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨pay, sPay, Or.inl hPayEq, hMdFr.2, hMetaEq.1, hMetaEq.2.1, hMetaEq.2.2.1,
        hMetaEq.2.2.2, hMdFr.1, hRest⟩
    · rw [ite_eq_right hPosBT] at hr
      have hZero : bidAmt = 0 ∨ totBids = 0 := by
        by_cases hb : bidAmt > 0
        · right
          by_cases ht : totBids > 0
          · exfalso
            exact hPosBT (by
                  rw [Bool.and_eq_true]
                  exact ⟨decide_eq_true hb, decide_eq_true ht⟩)
          · exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hp => ht (UInt64.lt_iff_toNat_lt.mpr hp))
        · left
          exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hp => hb (UInt64.lt_iff_toNat_lt.mpr hp))
      exact ⟨0, S.slots.sPre, Or.inr ⟨rfl, hZero⟩,
        ⟨by
            change 449 ≤ STACK_MEM_HI.toNat
            decide, Nat.le_refl _⟩,
        rfl, rfl, rfl, rfl, fun _ _ => rfl, hr⟩
  obtain ⟨pay, sPay, hPayOr, hPaySp, hPayHand, hPayProg, hPaySlot, hPayPriv, hPayFr, hRestEff⟩ := hPaySplit
  have hPaySpec : (pay = payExp ∨ (pay = 0 ∧ (bidAmt = 0 ∨ totBids = 0))) ∧
      StackRoom sPay 449 ∧ sPay.cpiHandler = defaultCpiHandler ∧
      sPay.callerProgramId = S.slots.sPre.callerProgramId ∧ sPay.slot = S.slots.sPre.slot ∧
      sPay.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
      MemStackOr S.slots.sPre sPay (fun _ => False) :=
    ⟨hPayOr, hPaySp, hPayHand, hPayProg, hPaySlot, hPayPriv, hPayFr⟩
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo3
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := by
    have hN := congrArg UInt64.toNat (f0.dataLen.symm.trans hDL0)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
    exact hN
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
    have hN := congrArg UInt64.toNat (f1.dataLen.symm.trans hDL1)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
    exact hN
  have hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120 := by
    have hN := congrArg UInt64.toNat (f2.dataLen.symm.trans hDL2)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
    exact hN
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hSlotDisj {i j : Fin ms.length} (hne : i ≠ j) {wi wj : UInt64}
      (hi : wi.toNat ≤ 88 + (S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)
      (hj : wj.toNat ≤ 88 + (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) :
      spansDisjoint (S.slots.slotPtr i.val) wi (S.slots.slotPtr j.val) wj :=
    S.slotSpanDisjoint hne hi hj
  have hD01 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have h := S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by
          intro h
          cases h)
      (oi := 0) (wi := 408) (oj := 0) (wj := 112) (by
            rw [hSz0]
            decide) (by
            rw [hSz1]
            decide)
    simpa only [UInt64.add_zero] using h
  have hS02 := hSlotDisj (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by
        intro h
        cases h)
    (wi := 496) (wj := 208) (by
          rw [hSz0]
          decide) (by
          rw [hSz2]
          decide)
  have hS03 := hSlotDisj (i := ⟨0, by omega⟩) (j := ⟨3, by omega⟩) (by
        intro h
        cases h)
    (wi := 496) (wj := 88) (by
          rw [hSz0]
          decide) (by
          change 88 ≤ 88 + _ + _
          omega)
  have hS12 := hSlotDisj (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by
        intro h
        cases h)
    (wi := 200) (wj := 208) (by
          rw [hSz1]
          decide) (by
          rw [hSz2]
          decide)
  have hS13 := hSlotDisj (i := ⟨1, by omega⟩) (j := ⟨3, by omega⟩) (by
        intro h
        cases h)
    (wi := 200) (wj := 88) (by
          rw [hSz1]
          decide) (by
          change 88 ≤ 88 + _ + _
          omega)
  have hS23 := hSlotDisj (i := ⟨2, by omega⟩) (j := ⟨3, by omega⟩) (by
        intro h
        cases h)
    (wi := 208) (wj := 88) (by
          rw [hSz2]
          decide) (by
          change 88 ≤ 88 + _ + _
          omega)
  have hD02 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (S.slots.slotPtr 2) 208 := by
    unfold spansDisjoint at hS02 ⊢
    change (S.slots.slotPtr 0).toNat + 496 ≤ (S.slots.slotPtr 2).toNat ∨
      (S.slots.slotPtr 2).toNat + 208 ≤ (S.slots.slotPtr 0).toNat at hS02
    change (dataPtr (S.slots.slotPtr 0)).toNat + 408 ≤ (S.slots.slotPtr 2).toNat ∨
      (S.slots.slotPtr 2).toNat + 208 ≤ (dataPtr (S.slots.slotPtr 0)).toNat
    omega
  have hD03 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (S.slots.slotPtr 3) 88 := by
    unfold spansDisjoint at hS03 ⊢
    change (S.slots.slotPtr 0).toNat + 496 ≤ (S.slots.slotPtr 3).toNat ∨
      (S.slots.slotPtr 3).toNat + 88 ≤ (S.slots.slotPtr 0).toNat at hS03
    change (dataPtr (S.slots.slotPtr 0)).toNat + 408 ≤ (S.slots.slotPtr 3).toNat ∨
      (S.slots.slotPtr 3).toNat + 88 ≤ (dataPtr (S.slots.slotPtr 0)).toNat
    omega
  have hD12 : spansDisjoint (dataPtr (S.slots.slotPtr 1)) 112 (S.slots.slotPtr 2) 208 := by
    unfold spansDisjoint at hS12 ⊢
    change (S.slots.slotPtr 1).toNat + 200 ≤ (S.slots.slotPtr 2).toNat ∨
      (S.slots.slotPtr 2).toNat + 208 ≤ (S.slots.slotPtr 1).toNat at hS12
    change (dataPtr (S.slots.slotPtr 1)).toNat + 112 ≤ (S.slots.slotPtr 2).toNat ∨
      (S.slots.slotPtr 2).toNat + 208 ≤ (dataPtr (S.slots.slotPtr 1)).toNat
    omega
  have hD13 : spansDisjoint (dataPtr (S.slots.slotPtr 1)) 112 (S.slots.slotPtr 3) 88 := by
    unfold spansDisjoint at hS13 ⊢
    change (S.slots.slotPtr 1).toNat + 200 ≤ (S.slots.slotPtr 3).toNat ∨
      (S.slots.slotPtr 3).toNat + 88 ≤ (S.slots.slotPtr 1).toNat at hS13
    change (dataPtr (S.slots.slotPtr 1)).toNat + 112 ≤ (S.slots.slotPtr 3).toNat ∨
      (S.slots.slotPtr 3).toNat + 88 ≤ (dataPtr (S.slots.slotPtr 1)).toNat
    omega
  obtain ⟨sEff, hEHand, hEProg, hESlot, hEPriv, hESp, hEFr, hERL0, hEBL, hELamNW, hECB, hECBNW,
    hECBLe, hECQMono, hERollDust, hELastSpec, hENotLastSpec, hECons, hTailRun⟩ :=
    claimQuote_effects_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hD01 hD02 hD03 hD12 hD13 hS23 hRestEff
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPayRd64 {p : Ptr} (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
      sPay.readU64 p = S.slots.sPre.readU64 p :=
    readU64_eq_of_memEqRange hNW (fun x hx => hPaySpec.2.2.2.2.2.2 x (fun h => by
      unfold inSpan at hx
      rcases h with hLt | hF
      · omega
      · exact hF.elim))
  have hPayRL : sPay.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) := by
    have h72 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    exact hPayRd64 (by omega) (by omega)
  have hPayBL : sPay.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) := by
    have h72 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    exact hPayRd64 (by omega) (by omega)
  have hPayCB : sPay.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) := by
    have h104 : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat =
        (dataPtr (S.slots.slotPtr 1)).toNat + 104 :=
      u64_add_toNat_noWrap (by
            change (dataPtr (S.slots.slotPtr 1)).toNat + 104 < 2 ^ 64
            omega)
    exact hPayRd64 (by omega) (by omega)
  have hPayCQ : sPay.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) := by
    have h96 : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat =
        (dataPtr (S.slots.slotPtr 1)).toNat + 96 :=
      u64_add_toNat_noWrap (by
            change (dataPtr (S.slots.slotPtr 1)).toNat + 96 < 2 ^ 64
            omega)
    exact hPayRd64 (by omega) (by omega)
  have hPayQP : sPay.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) := by
    have h72 : (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid).toNat =
        (dataPtr (S.slots.slotPtr 1)).toNat + 72 :=
      u64_add_toNat_noWrap (by
            change (dataPtr (S.slots.slotPtr 1)).toNat + 72 < 2 ^ 64
            omega)
    exact hPayRd64 (by omega) (by omega)
  have hPayPend : sPay.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) := by
    have h376 : (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 376 :=
      u64_add_toNat_noWrap (by
            change (dataPtr (S.slots.slotPtr 0)).toNat + 376 < 2 ^ 64
            omega)
    exact hPayRd64 (by omega) (by omega)
  have hPayRoll : sPay.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) := by
    have h368 : (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 368 :=
      u64_add_toNat_noWrap (by
            change (dataPtr (S.slots.slotPtr 0)).toNat + 368 < 2 ^ 64
            omega)
    exact hPayRd64 (by omega) (by omega)
  rw [hPayBL, hPayRL] at hEBL hELamNW
  rw [hPayCB] at hECB hECBNW
  rw [hPayCQ] at hECQMono hERollDust hELastSpec hENotLastSpec
  rw [hPayQP] at hELastSpec
  rw [hPayPend, hPayRoll] at hECons
  rw [hPayRoll] at hERollDust hELastSpec hENotLastSpec
  have hPayEq : pay = payExp := by
    rcases hPaySpec.1 with hEq | ⟨rfl, hZero⟩
    · exact hEq
    · apply UInt64.toNat_inj.mp
      dsimp only [payExp]
      unfold batchPayoutNat
      by_cases hDen0 : totBids.toNat + virtBids.toNat = 0
      · rw [ite_eq_left hDen0]
        rfl
      · rw [ite_eq_right hDen0]
        have hBid0 : bidAmt.toNat = 0 := by
          rcases hZero with hb | ht
          · simp [hb]
          · have hLe := UInt64.le_iff_toNat_le.mp hECBLe
            rw [hECB, u64_add_toNat_noWrap hECBNW, ht] at hLe
            change _ + bidAmt.toNat ≤ 0 at hLe
            omega
        simp [hBid0]
  subst hPayEq
  refine ⟨hLen9, hSig3, hW0, hW1, hW2, hW3, hNe23, hDL0, hDL1, hDL2, hSet1, hMag2,
    hBidCfg, hBidEp, hBidBid, hBidEpId, hVaultEq, hMintEq, hNe56, sEff,
    (by
      unfold StackRoom
      rw [hESp]
      exact hPaySpec.2.1), hEHand.trans hPaySpec.2.2.1,
    hEProg.trans hPaySpec.2.2.2.1, hESlot.trans hPaySpec.2.2.2.2.1,
    hEPriv.trans hPaySpec.2.2.2.2.2.1, ?_, hERL0, hEBL, hELamNW, hECB, hECBNW, hECBLe,
    hECQMono, hERollDust, hELastSpec, hENotLastSpec, hECons, hTailRun⟩
  intro x hx
  exact (hEFr x hx).trans (hPaySpec.2.2.2.2.2.2 x (fun h => by
    rcases h with hLt | hF
    · exact hx (Or.inl hLt)
    · exact hF.elim))

theorem claimQuoteRejectsUnauthorizedOrUnsettled_proved : ClaimQuoteRejectsUnauthorizedOrUnsettled := by
  refine ⟨?_, ?_⟩
  · intro c pid cfg ep rec bidder rest sg ix ms S hPos hOp hBad
    apply reward_fail_of_not_ok
    intro sPost hDisp
    have hRun : handleClaimQuote ACC_MEM_LO S.slots.sPre = .ok () sPost := by
      have hD := dispatch_eq_handler S hPos
      rw [hOp] at hD
      change Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost at hDisp
      rw [hD] at hDisp
      exact hDisp
    obtain ⟨hLen9, hSig3, _, _, _, _, _, _, hDL1, hDL2, hSet1, hMag2, _, _, hBidBid, -⟩ :=
      claimQuote_prefix_extract S hRun
    have f1 := S.facts 1 (by omega)
    have f2 := S.facts 2 (by omega)
    have f3 := S.facts 3 (by omega)
    have hK1 : S.slots.key ⟨1, by omega⟩ = ep.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, ms]
    have hK2 : S.slots.key ⟨2, by omega⟩ = rec.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, ms]
    have hK3 : S.slots.key ⟨3, by omega⟩ = bidder.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, ms]
    have hAc1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty ep.key := by
      show c.acctOrEmpty (S.slots.key ⟨1, by omega⟩) = c.acctOrEmpty ep.key
      rw [hK1]
    have hAc2 : S.slots.acct ⟨2, by omega⟩ = c.acctOrEmpty rec.key := by
      show c.acctOrEmpty (S.slots.key ⟨2, by omega⟩) = c.acctOrEmpty rec.key
      rw [hK2]
    have hLt1 : (S.slots.acct ⟨1, by omega⟩).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hLt2 : (S.slots.acct ⟨2, by omega⟩).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
      have hN := congrArg UInt64.toNat (f1.dataLen.symm.trans hDL1)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt1] at hN
      exact hN
    have hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120 := by
      have hN := congrArg UInt64.toNat (f2.dataLen.symm.trans hDL2)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt2] at hN
      exact hN
    rcases hBad with hNoSig | hUnset | hBadMag | hBadBid
    · exact hNoSig (hK3 ▸ f3.signer.mp hSig3)
    · have hEq := (f1.readU8 EpochOff.settled (by
          rw [hSz1]
          decide)).symm.trans hSet1
      rw [hAc1] at hEq
      exact hUnset hEq
    · have hEq := (f2.readU32 BidOff.magic (by
          rw [hSz2]
          decide)).symm.trans hMag2
      rw [hAc2] at hEq
      exact hBadMag hEq
    · have hEq := (f2.readPubkey BidOff.bidder (by
          rw [hSz2]
          decide)).symm.trans (hBidBid.trans (f3.key.trans hK3))
      rw [hAc2] at hEq
      exact hBadBid hEq
  · intro c pid cfg ep rec bidder auth qVault dstTok qMint qTok rest sg ix ms hB hPos hOp hAlias
    apply reward_fail_of_not_ok
    intro sPost hDisp
    have hv := hB.valid_input pid
    have hLenS : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
    have hMs9 : 9 ≤ ms.length := by simp [ms]
    have hB2 := hB.2.2
    have hIxLt : ix.size < 2 ^ 64 := by omega
    have hIxGe1 : UInt64.ofNat ix.size ≥ 1 := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
      exact hPos
    have hOpMem : (serializeTx c ms sg ix pid).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 4 := by
      have h := serializeTx_ix_byte c ms sg ix pid hB.2.2 hPos
      exact h.trans hOp
    have hRun : handleClaimQuote ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
      unfold Percolator.RewardModule.dispatch at hDisp
      rw [bind_ok hv.parseIxOnly_valid] at hDisp
      dsimp only at hDisp
      rw [bind_ok (require_succeeds _ _ _ (decide_eq_true hIxGe1))] at hDisp
      have hLd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0
          (serializeTx c ms sg ix pid) = .ok 4 (serializeTx c ms sg ix pid) := by
        change SvmStep.ok ((serializeTx c ms sg ix pid).readU8 _) _ = _
        rw [hOpMem]
      rw [bind_ok hLd] at hDisp
      exact hDisp
    unfold handleClaimQuote RewardModule.requireNonDup at hRun
    rw [bind_ok hv.parseIxOnly_valid] at hRun
    dsimp only at hRun
    rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, sR, hReqN, hRun⟩
    rw [(require_ok_elim hReqN).2] at hRun
    have hNc (k : Nat) (hk : k < ms.length) :
        AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)
          (serializeTx c ms sg ix pid) =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (k + 1)) (serializeTx c ms sg ix pid) :=
      hv.nextCursor_at (by omega)
    rw [bind_ok (hNc 0 (by omega)), bind_ok (hNc 1 (by omega)), bind_ok (hNc 2 (by omega)),
      bind_ok (hNc 3 (by omega)), bind_ok (hNc 4 (by omega)), bind_ok (hNc 5 (by omega)),
      bind_ok (hNc 6 (by omega)), bind_ok (hNc 7 (by omega))] at hRun
    have peelNd {k : Nat} (hk : k < ms.length) {f : Unit → SolanaM Unit}
        (h : (AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)
            PErr.aliasedAccounts >>= f) (serializeTx c ms sg ix pid) = .ok () sPost) :
        ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false ∧ f () (serializeTx c ms sg ix pid) = .ok () sPost := by
      rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, w, hNd, hf⟩
      obtain ⟨hMk, hW⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp hNd
      rw [hW] at hf
      exact ⟨nonDup_of_marker_on_validInput hv (by omega) hMk, hf⟩
    obtain ⟨_, hRun⟩ := peelNd (k := 0) (by omega) hRun
    obtain ⟨_, hRun⟩ := peelNd (k := 1) (by omega) hRun
    obtain ⟨hNd2, hRun⟩ := peelNd (k := 2) (by omega) hRun
    obtain ⟨hNd3, hRun⟩ := peelNd (k := 3) (by omega) hRun
    obtain ⟨_, hRun⟩ := peelNd (k := 4) (by omega) hRun
    obtain ⟨hNd5, hRun⟩ := peelNd (k := 5) (by omega) hRun
    obtain ⟨hNd6, _⟩ := peelNd (k := 6) (by omega) hRun
    rcases hAlias with h23 | h56
    · exact txAccSpecs_nonDup_key_ne c ms sg (by omega : 3 < ms.length) (by omega : 2 < ms.length)
        (by decide) hNd3 hNd2 h23.symm
    · exact txAccSpecs_nonDup_key_ne c ms sg (by omega : 6 < ms.length) (by omega : 5 < ms.length)
        (by decide) hNd6 hNd5 h56.symm


end Percolator.Reward.Proofs
