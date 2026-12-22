import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Reward.Proofs.RewardCpiHelpers
import Percolator.Reward.Proofs.RewardClaimCore

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

theorem claimQuote_tail_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hLive : RewardSplLive c ms) (hLen9 : 9 ≤ ms.length)
    {sEff sPost : SvmState} {epId bidAmt pay : UInt64}
    (hSpEff : StackRoom sEff 449) (hHandEff : sEff.cpiHandler = defaultCpiHandler)
    (hPrivEff : sEff.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408)
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120)
    (hNe56 : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) ≠
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 6)))
    (hFrPreEff : MemStackOr S.slots.sPre sEff (fun x =>
      inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x ∨
      inSpan (dataPtr (S.slots.slotPtr 2)) 120 x ∨
      inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨
      inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x))
    (hTail : (do
      if pay > 0 then
        let qDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.quoteDecimals
        let bump ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump
        CPI.tokenTransferCheckedSigned (S.slots.slotPtr 8) (S.slots.slotPtr 5) (S.slots.slotPtr 7)
          (S.slots.slotPtr 6) (S.slots.slotPtr 4) pay qDec
          TAG_REW_AUTH (keyPtr (S.slots.slotPtr 0)) bump
      log64 EVT_CLAIM_QUOTE epId bidAmt pay
        (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote)) sEff = .ok () sPost) :
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [0, 1, 2, 3, 5, 6] x →
      sPost.mem x = S.slots.sPre.mem x) ∧
    (∀ i : Fin 4, ∀ x, inSlotFull (S.slots.slotPtr i.val) (S.slots.acct ⟨i.val, by omega⟩).data.size x →
      sPost.mem x = sEff.mem x) ∧
    (S.slots.key ⟨8, by omega⟩ = splTokenProgId → 0 < pay →
      (∃ v', (commitTx c ms sg sPost).accts (S.slots.key ⟨5, by omega⟩) = some v' ∧
        pay.toNat ≤ (S.slots.acct ⟨5, by omega⟩).splAmount.toNat ∧
        v'.splAmount = (S.slots.acct ⟨5, by omega⟩).splAmount - pay) ∧
      (∃ dst', (commitTx c ms sg sPost).accts (S.slots.key ⟨6, by omega⟩) = some dst' ∧
        (S.slots.acct ⟨6, by omega⟩).splAmount.toNat + pay.toNat < 2 ^ 64 ∧
        dst'.splAmount = (S.slots.acct ⟨6, by omega⟩).splAmount + pay)) := by
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hEffDirty03 : MemStackOr S.slots.sPre sEff (S.slots.inDirtySlots [0, 1, 2, 3]) := by
    intro x hx
    apply hFrPreEff x
    rintro (hLt | h0 | h1 | h2 | h2L | h3L)
    · exact hx (Or.inl hLt)
    · apply hx (Or.inr ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩, ?_⟩)
      have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
      dsimp only at hInfo0 ⊢
      have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
        u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      unfold inSlotFull inSpanNat
      unfold inSpan at h0
      change (dataPtr (S.slots.slotPtr 0)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 0)).toNat + 408 at h0
      omega
    · apply hx (Or.inr ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, ?_⟩)
      have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
      dsimp only at hInfo1 ⊢
      have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
        u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      unfold inSlotFull inSpanNat
      unfold inSpan at h1
      change (dataPtr (S.slots.slotPtr 1)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 1)).toNat + 112 at h1
      omega
    · apply hx (Or.inr ⟨⟨2, by omega⟩, by simp, S.nonDup ⟨2, by omega⟩, ?_⟩)
      have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
      dsimp only at hInfo2 ⊢
      have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
        u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      unfold inSlotFull inSpanNat
      unfold inSpan at h2
      change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120 at h2
      omega
    · apply hx (Or.inr ⟨⟨2, by omega⟩, by simp, S.nonDup ⟨2, by omega⟩, ?_⟩)
      have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
      dsimp only at hInfo2 ⊢
      have hL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      unfold inSlotFull inSpanNat
      unfold inSpan at h2L
      change (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8 at h2L
      omega
    · apply hx (Or.inr ⟨⟨3, by omega⟩, by simp, S.nonDup ⟨3, by omega⟩, ?_⟩)
      have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
      dsimp only at hInfo3 ⊢
      have hL3 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      unfold inSlotFull inSpanNat
      unfold inSpan at h3L
      change (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat + 8 at h3L
      omega
  have hEffEqSlot {j : Nat} (hj4 : 4 ≤ j) (hjLt : j < ms.length) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hjLt⟩).data.size x →
        sEff.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hInfoJ := S.slots.slot_info (S.nonDup ⟨j, hjLt⟩)
    dsimp only at hInfoJ
    apply hEffDirty03 x
    rintro (hLt | ⟨slot, hMemD, hNd, hIn⟩)
    · unfold inSlotFull inSpanNat at hx
      omega
    · have hNe : slot.val ≠ j := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemD
        omega
      exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
        slot.isLt hjLt hNe (S.slots.hNonDup slot hNd) (S.slots.hNonDup ⟨j, hjLt⟩ (S.nonDup ⟨j, hjLt⟩)) hx hIn
  by_cases hPayPos : pay > 0
  · rw [ite_eq_left hPayPos] at hTail
    rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨qDec, _, hLdDec, hTail1⟩
    cases hLdDec
    rcases (bind_ok_iff _ _ _ _ _).mp hTail1 with ⟨bump, _, hLdBump, hTail2⟩
    cases hLdBump
    rcases (bind_ok_iff _ _ _ _ _).mp hTail2 with ⟨_, sCpi, hTcs, hTail3⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hTail3 with ⟨_, _, hLdCQ, hLog⟩
    cases hLdCQ
    have hLogMem : sPost.mem = sCpi.mem := by
      unfold log64 at hLog
      cases hLog
      rfl
    have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
    have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
    have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
    have hInfo6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
    have hInfo7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
    have hInfo8 := S.slots.slot_info (S.nonDup ⟨8, by omega⟩)
    dsimp only at hInfo0 hInfo4 hInfo5 hInfo6 hInfo7 hInfo8
    have hTokSplEff : readPubkey sEff (keyPtr (S.slots.slotPtr 8)) = splTokenProgId :=
      tokenTransferCheckedSigned_default_spl hHandEff (by
            have := hSpEff.1
            omega) hSpEff.2
        hInfo8.1 (by omega) hTcs
    have hRdEffPre {j : Nat} (hj4 : 4 ≤ j) (hjLt : j < ms.length) {p : Ptr}
        (hp1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
        (hp2 : p.toNat + 8 ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hjLt⟩).data.size) :
        sEff.readU64 p = S.slots.sPre.readU64 p := by
      have hInfoJ := S.slots.slot_info (S.nonDup ⟨j, hjLt⟩)
      dsimp only at hInfoJ
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hEffEqSlot hj4 hjLt x (by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 at hx
        omega))
    have hPkEffPre {j : Nat} (hj4 : 4 ≤ j) (hjLt : j < ms.length) {p : Ptr}
        (hp1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
        (hp2 : p.toNat + 32 ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hjLt⟩).data.size) :
        readPubkey sEff p = readPubkey S.slots.sPre p := by
      have hInfoJ := S.slots.slot_info (S.nonDup ⟨j, hjLt⟩)
      dsimp only at hInfoJ
      have hW (off : UInt64) (ho : off.toNat + 8 ≤ 32) : sEff.readU64 (p + off) = S.slots.sPre.readU64 (p + off) := by
        have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        exact hRdEffPre hj4 hjLt (by omega) (by omega)
      unfold readPubkey
      have h0 := hW 0 (by decide)
      rw [UInt64.add_zero] at h0
      rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
    have hK5Pre : (keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hK6Pre : (keyPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hK0Pre : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hDL5Eff : sEff.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) := by
      have h80 : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      exact hRdEffPre (j := 5) (by decide) (by omega) (by omega) (by omega)
    have hDL6Eff : sEff.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) := by
      have h80 : (S.slots.slotPtr 6 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 6).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      exact hRdEffPre (j := 6) (by decide) (by omega) (by omega) (by omega)
    have hDL5Eq : (sEff.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat =
        (S.slots.acct ⟨5, by omega⟩).data.size := by
      rw [hDL5Eff, (S.facts 5 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hDL6Eq : (sEff.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset)).toNat =
        (S.slots.acct ⟨6, by omega⟩).data.size := by
      rw [hDL6Eff, (S.facts 6 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hDisj56 : spansDisjoint (S.slots.slotPtr 5) 253 (S.slots.slotPtr 6) 253 :=
      S.slotSpanDisjoint (i := ⟨5, by omega⟩) (j := ⟨6, by omega⟩) (by
            intro h
            cases h)
        (by
              change 253 ≤ 88 + _ + 10240
              omega) (by
              change 253 ≤ 88 + _ + 10240
              omega)
    have hDist56 : accKey sEff (S.slots.slotPtr 5) ≠ accKey sEff (S.slots.slotPtr 6) := by
      unfold accKey
      rw [hPkEffPre (j := 5) (by decide) (by omega) (by omega) (by omega),
        hPkEffPre (j := 6) (by decide) (by omega) (by omega) (by omega)]
      exact hNe56
    have hTcsSpec := tokenTransferCheckedSigned_general_ok_spec
      (defaultCpiHandler_satisfies_cpiPolicyAgave pid) hHandEff hSpEff.1 hSpEff.2
      hInfo8.1 (by omega) hTokSplEff
      hInfo5.1 (by
            rw [hDL5Eq]
            omega) hInfo6.1 (by
            rw [hDL6Eq]
            omega)
      hInfo7.1 (by omega) hInfo4.1 (by omega) (by omega) (by omega) hDist56 hDisj56 hTcs
    rcases hTcsSpec with ⟨_, _, _, _, hPayLe5, hAddLt6, hBal5, hBal6, _, _, hDL5Post, hDL6Post,
      _, _, _, _, _, _, _, _, _, _, _, _, hWr5Eff, hWr6Eff, _, hCpiFr, _, hOwn5Eff, hOwn6Eff,
      hDL5Eff165, hDL6Eff165, _, _, hLamTrans⟩
    have hSz5 : (S.slots.acct ⟨5, by omega⟩).data.size = 165 := by
      rw [← hDL5Eq, hDL5Eff165]
      rfl
    have hSz6 : (S.slots.acct ⟨6, by omega⟩).data.size = 165 := by
      rw [← hDL6Eq, hDL6Eff165]
      rfl
    have hD5 : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hD6 : (dataPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hCpiOut {x : Ptr} (hLo : ACC_MEM_LO.toNat ≤ x.toNat)
        (hOut5 : ¬ inSlotFull (S.slots.slotPtr 5) (S.slots.acct ⟨5, by omega⟩).data.size x)
        (hOut6 : ¬ inSlotFull (S.slots.slotPtr 6) (S.slots.acct ⟨6, by omega⟩).data.size x) :
        sPost.mem x = sEff.mem x := by
      rw [congrFun hLogMem x]
      apply hCpiFr x hLo
      unfold SplTransferFootprintGen
      rintro (h1 | h2 | h3 | h4)
      · apply hOut5
        unfold inSlotFull inSpanNat
        unfold inSpan at h1
        have hA : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        change (dataPtr (S.slots.slotPtr 5) + 64).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 5) + 64).toNat + 65 at h1
        omega
      · apply hOut6
        unfold inSlotFull inSpanNat
        unfold inSpan at h2
        have hA : (dataPtr (S.slots.slotPtr 6) + 64).toNat = (dataPtr (S.slots.slotPtr 6)).toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        change (dataPtr (S.slots.slotPtr 6) + 64).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 6) + 64).toNat + 8 at h2
        omega
      · apply hOut5
        unfold inSlotFull inSpanNat
        unfold inSpan at h3
        have hA : (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 5).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        change (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat + 8 at h3
        omega
      · apply hOut6
        unfold inSlotFull inSpanNat
        unfold inSpan at h4
        have hA : (S.slots.slotPtr 6 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 6).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        change (S.slots.slotPtr 6 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr 6 + ABI.accLamportsOffset).toNat + 8 at h4
        omega
    refine ⟨?_, ?_, ?_⟩
    · intro x hGeAcc hx
      have hNot5 : ¬ inSlotFull (S.slots.slotPtr 5) (S.slots.acct ⟨5, by omega⟩).data.size x := fun h =>
        hx ⟨⟨5, by omega⟩, by simp, S.nonDup ⟨5, by omega⟩, h⟩
      have hNot6 : ¬ inSlotFull (S.slots.slotPtr 6) (S.slots.acct ⟨6, by omega⟩).data.size x := fun h =>
        hx ⟨⟨6, by omega⟩, by simp, S.nonDup ⟨6, by omega⟩, h⟩
      have hNot03 : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ S.slots.inDirtySlots [0, 1, 2, 3] x) := by
        rintro (hLt | ⟨slot, hMemD, hNd, hIn⟩)
        · omega
        · exact hx ⟨slot, by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemD ⊢
            rcases hMemD with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h))), hNd, hIn⟩
      exact (hCpiOut hGeAcc hNot5 hNot6).trans (hEffDirty03 x hNot03)
    · intro i x hx
      have hInfoI := S.slots.slot_info (S.nonDup ⟨i.val, by omega⟩)
      dsimp only at hInfoI
      have hLoI : ACC_MEM_LO.toNat ≤ x.toNat := by
        unfold inSlotFull inSpanNat at hx
        omega
      have hOut5 : ¬ inSlotFull (S.slots.slotPtr 5) (S.slots.acct ⟨5, by omega⟩).data.size x := fun h5 =>
        slot_inSlotFull_disjoint S (i := i.val) (j := 5) (by omega) (by omega) (by omega) hx h5
      have hOut6 : ¬ inSlotFull (S.slots.slotPtr 6) (S.slots.acct ⟨6, by omega⟩).data.size x := fun h6 =>
        slot_inSlotFull_disjoint S (i := i.val) (j := 6) (by omega) (by omega) (by omega) hx h6
      exact hCpiOut hLoI hOut5 hOut6
    · intro _ _
      have hWr5 : metaIsWritable ms (S.slots.key ⟨5, by omega⟩) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hPrivEff
          (j := 5) (by omega) (S.slots.hNonDup ⟨5, by omega⟩ (S.nonDup ⟨5, by omega⟩))).mp hWr5Eff
      have hWr6 : metaIsWritable ms (S.slots.key ⟨6, by omega⟩) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hPrivEff
          (j := 6) (by omega) (S.slots.hNonDup ⟨6, by omega⟩ (S.nonDup ⟨6, by omega⟩))).mp hWr6Eff
      have hBal5Pre : splBalance sEff (S.slots.slotPtr 5) = (S.slots.acct ⟨5, by omega⟩).splAmount := by
        unfold splBalance ChainAcct.splAmount
        have h64 : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        rw [hRdEffPre (j := 5) (by decide) (by omega) (p := dataPtr (S.slots.slotPtr 5) + 64) (by omega) (by omega)]
        exact (S.facts 5 (by omega)).readU64 64 (by
              rw [hSz5]
              decide)
      have hBal6Pre : splBalance sEff (S.slots.slotPtr 6) = (S.slots.acct ⟨6, by omega⟩).splAmount := by
        unfold splBalance ChainAcct.splAmount
        have h64 : (dataPtr (S.slots.slotPtr 6) + 64).toNat = (dataPtr (S.slots.slotPtr 6)).toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        rw [hRdEffPre (j := 6) (by decide) (by omega) (p := dataPtr (S.slots.slotPtr 6) + 64) (by omega) (by omega)]
        exact (S.facts 6 (by omega)).readU64 64 (by
              rw [hSz6]
              decide)
      have hLam5Pre : sEff.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) =
          (S.slots.acct ⟨5, by omega⟩).lamports := by
        have h72 : (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 5).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        rw [hRdEffPre (j := 5) (by decide) (by omega) (by omega) (by omega)]
        exact (S.facts 5 (by omega)).lamports
      have hLam6Pre : sEff.readU64 (S.slots.slotPtr 6 + ABI.accLamportsOffset) =
          (S.slots.acct ⟨6, by omega⟩).lamports := by
        have h72 : (S.slots.slotPtr 6 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 6).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        rw [hRdEffPre (j := 6) (by decide) (by omega) (by omega) (by omega)]
        exact (S.facts 6 (by omega)).lamports
      have hOwn5Pre : (S.slots.acct ⟨5, by omega⟩).owner = splTokenProgId := by
        have hO : (ownerPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 40 :=
          u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        have hEq := hPkEffPre (j := 5) (by decide) (by omega) (p := ownerPtr (S.slots.slotPtr 5)) (by omega) (by omega)
        unfold accOwner at hOwn5Eff
        rw [hEq] at hOwn5Eff
        exact (S.facts 5 (by omega)).owner.symm.trans hOwn5Eff
      have hNat5Pre : sEff.readU32 (dataPtr (S.slots.slotPtr 5) + 109) =
          (S.slots.acct ⟨5, by omega⟩).splIsNative := by
        have h109 : (dataPtr (S.slots.slotPtr 5) + 109).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 109 :=
          u64_add_ofNat_toNat_noWrap (k := 109) (by omega)
        have hEq : sEff.readU32 (dataPtr (S.slots.slotPtr 5) + 109) =
            S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 5) + 109) := by
          unfold SvmState.readU32
          have hB (k : UInt64) (hk : k.toNat < 4) :
              sEff.mem (dataPtr (S.slots.slotPtr 5) + 109 + k) =
                S.slots.sPre.mem (dataPtr (S.slots.slotPtr 5) + 109 + k) := by
            have hA : (dataPtr (S.slots.slotPtr 5) + 109 + k).toNat =
                (dataPtr (S.slots.slotPtr 5) + 109).toNat + k.toNat :=
              u64_add_toNat_noWrap (by omega)
            exact hEffEqSlot (j := 5) (by decide) (by omega) _ (by
                  unfold inSlotFull inSpanNat
                  omega)
          have h0 := hB 0 (by decide)
          rw [UInt64.add_zero] at h0
          rw [h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]
        rw [hEq]
        exact (S.facts 5 (by omega)).readU32 109 (by
              rw [hSz5]
              decide)
      have hLam5Nz : sPost.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) ≠ 0 := by
        have hRdPost : sPost.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) =
            sCpi.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) := by
          rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hLogMem]
        rw [hRdPost]
        unfold SplTransferLamports TransferLamports at hLamTrans
        rw [hNat5Pre, hLam5Pre] at hLamTrans
        have hLam5Old : (S.slots.acct ⟨5, by omega⟩).lamports ≠ 0 :=
          live_of_size_ne_zero hLive.1 hWr5 (by
                change (S.slots.acct ⟨5, by omega⟩).data.size ≠ 0
                omega)
        by_cases hNat0 : (S.slots.acct ⟨5, by omega⟩).splIsNative = 0
        · rw [ite_eq_left hNat0] at hLamTrans
          intro hZ
          have h1 := hLamTrans.1
          rw [hZ] at h1
          exact hLam5Old (UInt64.toNat_inj.mp (by omega))
        · rw [ite_eq_right hNat0] at hLamTrans
          have hSplLt : (S.slots.acct ⟨5, by omega⟩).splAmount < (S.slots.acct ⟨5, by omega⟩).lamports := by
            cases hAc : c.accts (S.slots.key ⟨5, by omega⟩) with
            | none =>
              have hSz := hSz5
              simp [TxSlotBundle.acct, Chain.acctOrEmpty, hAc] at hSz
            | some a =>
              have hEqA : S.slots.acct ⟨5, by omega⟩ = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hAc]
              rw [hEqA] at hOwn5Pre hSz5 hNat0 ⊢
              exact hLive.2 _ hWr5 a hAc hOwn5Pre hSz5 hNat0
          rw [hBal5Pre] at hPayLe5
          have hLtNat := UInt64.lt_iff_toNat_lt.mp hSplLt
          intro hZ
          have h1 := hLamTrans.1
          rw [hZ] at h1
          change 0 + pay.toNat = (S.slots.acct ⟨5, by omega⟩).lamports.toNat at h1
          omega
      have hLam6Nz : sPost.readU64 (S.slots.slotPtr 6 + ABI.accLamportsOffset) ≠ 0 := by
        have hRdPost : sPost.readU64 (S.slots.slotPtr 6 + ABI.accLamportsOffset) =
            sCpi.readU64 (S.slots.slotPtr 6 + ABI.accLamportsOffset) := by
          rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hLogMem]
        rw [hRdPost]
        unfold SplTransferLamports TransferLamports at hLamTrans
        rw [hLam6Pre] at hLamTrans
        have hLam6Old : (S.slots.acct ⟨6, by omega⟩).lamports ≠ 0 :=
          live_of_size_ne_zero hLive.1 hWr6 (by
                change (S.slots.acct ⟨6, by omega⟩).data.size ≠ 0
                omega)
        have hPos6 : 0 < (S.slots.acct ⟨6, by omega⟩).lamports.toNat :=
          Nat.pos_of_ne_zero fun hz => hLam6Old (UInt64.toNat_inj.mp hz)
        intro hZ
        have hD := hLamTrans.2
        rw [hZ] at hD
        change 0 = (S.slots.acct ⟨6, by omega⟩).lamports.toNat + _ at hD
        omega
      have hLk5 := commitTx_slot_live c ms sg sPost hWr5 (j := 5) (by omega) rfl
        (S.slots.hNonDup ⟨5, by omega⟩ (S.nonDup ⟨5, by omega⟩)) hLam5Nz
      have hLk6 := commitTx_slot_live c ms sg sPost hWr6 (j := 6) (by omega) rfl
        (S.slots.hNonDup ⟨6, by omega⟩ (S.nonDup ⟨6, by omega⟩)) hLam6Nz
      have hPostRd64 (p : Ptr) : sPost.readU64 p = sCpi.readU64 p := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hLogMem]
      refine ⟨⟨_, hLk5, (by
        rw [← hBal5Pre]
        exact hPayLe5), ?_⟩,
        ⟨_, hLk6, (by
        rw [← hBal6Pre]
        exact hAddLt6), ?_⟩⟩
      · unfold ChainAcct.splAmount readChainAcctFromSlot
        dsimp only
        change byteArrayReadU64 (readByteArray sPost (dataPtr (S.slots.slotPtr 5))
          (sPost.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat) 64 = _
        rw [hPostRd64 (S.slots.slotPtr 5 + ABI.accDataLenOffset), hDL5Post]
        change byteArrayReadU64 (readByteArray sPost (dataPtr (S.slots.slotPtr 5)) 165) 64 = _
        rw [byteArrayReadU64_readByteArray sPost (dataPtr (S.slots.slotPtr 5)) 165 64 (by decide) (by omega),
          show UInt64.ofNat 64 = 64 from rfl, hPostRd64]
        exact hBal5.trans (by
              rw [hBal5Pre]
              rfl)
      · unfold ChainAcct.splAmount readChainAcctFromSlot
        dsimp only
        change byteArrayReadU64 (readByteArray sPost (dataPtr (S.slots.slotPtr 6))
          (sPost.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset)).toNat) 64 = _
        rw [hPostRd64 (S.slots.slotPtr 6 + ABI.accDataLenOffset), hDL6Post]
        change byteArrayReadU64 (readByteArray sPost (dataPtr (S.slots.slotPtr 6)) 165) 64 = _
        rw [byteArrayReadU64_readByteArray sPost (dataPtr (S.slots.slotPtr 6)) 165 64 (by decide) (by omega),
          show UInt64.ofNat 64 = 64 from rfl, hPostRd64]
        exact hBal6.trans (by
              rw [hBal6Pre]
              rfl)
  · rw [ite_eq_right hPayPos] at hTail
    rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨_, _, hLdCQ, hLog⟩
    cases hLdCQ
    have hLogMem : sPost.mem = sEff.mem := by
      unfold log64 at hLog
      cases hLog
      rfl
    refine ⟨?_, fun _ x _ => congrFun hLogMem x, fun _ hPos => absurd hPos hPayPos⟩
    intro x hGeAcc hx
    rw [congrFun hLogMem x]
    apply hEffDirty03 x
    rintro (hLt | ⟨slot, hMemD, hNd, hIn⟩)
    · omega
    · exact hx ⟨slot, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemD ⊢
        rcases hMemD with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h))), hNd, hIn⟩

theorem claimQuote_hdr_unchanged {c : Chain} {pid : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 9 ≤ ms.length)
    (hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408)
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120)
    {sEff sPost : SvmState}
    (hFrPreEff : MemStackOr S.slots.sPre sEff (fun x =>
      inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨
      inSpan (dataPtr (S.slots.slotPtr 1)) 112 x ∨
      inSpan (dataPtr (S.slots.slotPtr 2)) 120 x ∨
      inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨
      inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x))
    (hPostEff03 : ∀ i : Fin 4, ∀ x,
      inSlotFull (S.slots.slotPtr i.val) (S.slots.acct ⟨i.val, by omega⟩).data.size x →
      sPost.mem x = sEff.mem x)
    (i : Fin 2) : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr i.val) 88 := by
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hInfoI := S.slots.slot_info (S.nonDup ⟨i.val, by omega⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo3 hInfoI
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hL3 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  intro x hx
  unfold inSpan at hx
  change (S.slots.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr i.val).toNat + 88 at hx
  have hInI : inSlotFull (S.slots.slotPtr i.val) (S.slots.acct ⟨i.val, by omega⟩).data.size x := by
    unfold inSlotFull inSpanNat
    omega
  have hPostE := hPostEff03 ⟨i.val, by omega⟩ x hInI
  have hEffPre : sEff.mem x = S.slots.sPre.mem x := by
    apply hFrPreEff x
    rintro (hLt | h0 | h1 | h2 | h2L | h3L)
    · omega
    · unfold inSpan at h0
      change (dataPtr (S.slots.slotPtr 0)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 0)).toNat + 408 at h0
      have hIn0 : inSlotFull (S.slots.slotPtr 0) (S.slots.acct ⟨0, by omega⟩).data.size x := by
        unfold inSlotFull inSpanNat
        omega
      by_cases hi0 : i.val = 0
      · rw [hi0] at hx
        omega
      · exact slot_inSlotFull_disjoint S (i := i.val) (j := 0) (by omega) (by omega) hi0 hInI hIn0
    · unfold inSpan at h1
      change (dataPtr (S.slots.slotPtr 1)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 1)).toNat + 112 at h1
      have hIn1 : inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x := by
        unfold inSlotFull inSpanNat
        omega
      by_cases hi1 : i.val = 1
      · rw [hi1] at hx
        omega
      · exact slot_inSlotFull_disjoint S (i := i.val) (j := 1) (by omega) (by omega) hi1 hInI hIn1
    · unfold inSpan at h2
      change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120 at h2
      have hIn2 : inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := by
        unfold inSlotFull inSpanNat
        omega
      exact slot_inSlotFull_disjoint S (i := i.val) (j := 2) (by omega) (by omega) (by omega) hInI hIn2
    · unfold inSpan at h2L
      change (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8 at h2L
      have hIn2 : inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := by
        unfold inSlotFull inSpanNat
        omega
      exact slot_inSlotFull_disjoint S (i := i.val) (j := 2) (by omega) (by omega) (by omega) hInI hIn2
    · unfold inSpan at h3L
      change (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat + 8 at h3L
      have hIn3 : inSlotFull (S.slots.slotPtr 3) (S.slots.acct ⟨3, by omega⟩).data.size x := by
        unfold inSlotFull inSpanNat
        omega
      exact slot_inSlotFull_disjoint S (i := i.val) (j := 3) (by omega) (by omega) (by omega) hInI hIn3
  exact (hPostE.trans hEffPre).symm

theorem claimQuotePayoutAndReceiptClose_proved : ClaimQuotePayoutAndReceiptClose := by
  intro c pid ms sg ix S hLive hNe2022 hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  have hRun : handleClaimQuote ACC_MEM_LO S.slots.sPre = .ok () sPost := by
    have hD := dispatch_eq_handler S hPos
    rw [hOp] at hD
    change Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost at hDisp
    rw [hD] at hDisp
    exact hDisp
  have hCommitEq : runReward c pid ms sg ix = commitTx c ms sg sPost := by
    unfold runReward executeChainTxn
    dsimp only
    rw [hDisp]
  obtain ⟨hLen9, hSig3, hW0, hW1, hW2, hW3, _hNe23, hDL0, hDL1, hDL2, hSet1, hMag2,
    hBidCfg, hBidEp, hBidBid, hBidEpId, hVaultEq, hMintEq, hNe56, sEff,
    hSpEff, hHandEff, _, _, hPrivEff, hFrPreEff, hRL0, hBL, hLamNW, hCB, hCBNW, hCBLe,
    hCQMono, hRollDust, hLastSpec, hNotLastSpec, hCons, hTail⟩ :=
    claimQuote_prefix_extract S hRun
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, rest, hMs⟩ := list_ge9 hLen9
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f5 := S.facts 5 (by omega)
  have f6 := S.facts 6 (by omega)
  have f7 := S.facts 7 (by omega)
  have hK0 : S.slots.key ⟨0, by omega⟩ = m0.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK1 : S.slots.key ⟨1, by omega⟩ = m1.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK2 : S.slots.key ⟨2, by omega⟩ = m2.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK3 : S.slots.key ⟨3, by omega⟩ = m3.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK5 : S.slots.key ⟨5, by omega⟩ = m5.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK6 : S.slots.key ⟨6, by omega⟩ = m6.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK7 : S.slots.key ⟨7, by omega⟩ = m7.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK8 : S.slots.key ⟨8, by omega⟩ = m8.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hAc0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty m0.key := by
    show c.acctOrEmpty (S.slots.key ⟨0, by omega⟩) = c.acctOrEmpty m0.key
    rw [hK0]
  have hAc1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty m1.key := by
    show c.acctOrEmpty (S.slots.key ⟨1, by omega⟩) = c.acctOrEmpty m1.key
    rw [hK1]
  have hAc2 : S.slots.acct ⟨2, by omega⟩ = c.acctOrEmpty m2.key := by
    show c.acctOrEmpty (S.slots.key ⟨2, by omega⟩) = c.acctOrEmpty m2.key
    rw [hK2]
  have hAc3 : S.slots.acct ⟨3, by omega⟩ = c.acctOrEmpty m3.key := by
    show c.acctOrEmpty (S.slots.key ⟨3, by omega⟩) = c.acctOrEmpty m3.key
    rw [hK3]
  have hAc5 : S.slots.acct ⟨5, by omega⟩ = c.acctOrEmpty m5.key := by
    show c.acctOrEmpty (S.slots.key ⟨5, by omega⟩) = c.acctOrEmpty m5.key
    rw [hK5]
  have hAc6 : S.slots.acct ⟨6, by omega⟩ = c.acctOrEmpty m6.key := by
    show c.acctOrEmpty (S.slots.key ⟨6, by omega⟩) = c.acctOrEmpty m6.key
    rw [hK6]
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo3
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
  obtain ⟨hMemDirty, hPostEff03, hSpl⟩ := claimQuote_tail_spec S hLive hLen9
    hSpEff hHandEff hPrivEff hSz0 hSz1 hSz2 hNe56 hFrPreEff hTail
  have hPostRd64 {i : Nat} (hi : i < 4) {p : Ptr}
      (hp1 : (S.slots.slotPtr i).toNat ≤ p.toNat)
      (hp2 : p.toNat + 8 ≤ (S.slots.slotPtr i).toNat + 88 + (S.slots.acct ⟨i, by omega⟩).data.size) :
      sPost.readU64 p = sEff.readU64 p := by
    have hInfoI := S.slots.slot_info (S.nonDup ⟨i, by omega⟩)
    dsimp only at hInfoI
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hPostEff03 ⟨i, hi⟩ x (by
      unfold inSlotFull inSpanNat
      unfold inSpan at hx
      dsimp only
      change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 at hx
      omega))
  have hW0S : WritableSlot S.slots ⟨0, by omega⟩ := ⟨S.nonDup ⟨0, by omega⟩, f0.writable.mp hW0⟩
  have hW1S : WritableSlot S.slots ⟨1, by omega⟩ := ⟨S.nonDup ⟨1, by omega⟩, f1.writable.mp hW1⟩
  have hW2S : WritableSlot S.slots ⟨2, by omega⟩ := ⟨S.nonDup ⟨2, by omega⟩, f2.writable.mp hW2⟩
  have hW3S : WritableSlot S.slots ⟨3, by omega⟩ := ⟨S.nonDup ⟨3, by omega⟩, f3.writable.mp hW3⟩
  have hLive0 : (S.slots.acct ⟨0, by omega⟩).lamports ≠ 0 := by
    rw [hAc0]
    exact live_of_size_ne_zero hLive.1 (hK0 ▸ hW0S.2) (by
          rw [← hAc0, hSz0]
          decide)
  have hLive1 : (S.slots.acct ⟨1, by omega⟩).lamports ≠ 0 := by
    rw [hAc1]
    exact live_of_size_ne_zero hLive.1 (hK1 ▸ hW1S.2) (by
          rw [← hAc1, hSz1]
          decide)
  have hLive2 : (S.slots.acct ⟨2, by omega⟩).lamports ≠ 0 := by
    rw [hAc2]
    exact live_of_size_ne_zero hLive.1 (hK2 ▸ hW2S.2) (by
          rw [← hAc2, hSz2]
          decide)
  have rb0 := (readback_of_header hW0S hLive0
    (claimQuote_hdr_unchanged S hLen9 hSz0 hSz1 hSz2 hFrPreEff hPostEff03 ⟨0, by decide⟩)).1
  have rb1 := (readback_of_header hW1S hLive1
    (claimQuote_hdr_unchanged S hLen9 hSz0 hSz1 hSz2 hFrPreEff hPostEff03 ⟨1, by decide⟩)).1
  have hL2Post : sPost.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0 := by
    have h72 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    exact (hPostRd64 (i := 2) (by decide) (by omega) (by omega)).trans hRL0
  have hReap2 : (commitTx c ms sg sPost).accts m2.key = none :=
    commitTx_slot_reaped c ms sg sPost (hK2 ▸ hW2S.2) (j := 2) (by omega)
      (by simp [hMs]) (S.slots.hNonDup ⟨2, by omega⟩ (S.nonDup ⟨2, by omega⟩)) hL2Post
  have hL3Post : sPost.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) =
      (c.acctOrEmpty m3.key).lamports + (c.acctOrEmpty m2.key).lamports := by
    have h72 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    rw [hPostRd64 (i := 3) (by decide) (by omega) (by omega), hBL, f3.lamports, f2.lamports, hAc3, hAc2]
  have hL3Nz : sPost.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
    rw [hL3Post]
    rw [f3.lamports, f2.lamports, hAc3, hAc2] at hLamNW
    intro hZ
    have hN := congrArg UInt64.toNat hZ
    rw [u64_add_toNat_noWrap hLamNW] at hN
    have hPos2 : 0 < (c.acctOrEmpty m2.key).lamports.toNat :=
      Nat.pos_of_ne_zero fun hz => hLive2 (by
            rw [hAc2]
            exact UInt64.toNat_inj.mp hz)
    change (c.acctOrEmpty m3.key).lamports.toNat + (c.acctOrEmpty m2.key).lamports.toNat = 0 at hN
    omega
  have hLk3 := commitTx_slot_live c ms sg sPost (hK3 ▸ hW3S.2) (j := 3) (by omega)
    (by simp [hMs]) (S.slots.hNonDup ⟨3, by omega⟩ (S.nonDup ⟨3, by omega⟩)) hL3Nz
  have hFit0 (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
      off.toNat + 8 ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by omega
  have hFit1 (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      off.toNat + 8 ≤ (S.slots.acct ⟨1, by omega⟩).data.size := by omega
  have hFit2 (off : UInt64) (ho : off.toNat + 8 ≤ 120) :
      off.toNat + 8 ≤ (S.slots.acct ⟨2, by omega⟩).data.size := by omega
  have hC0U64 (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
      byteArrayReadU64 (c.acctOrEmpty m0.key).data off.toNat =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + off) := by
    have h := (f0.readU64 off (hFit0 off ho)).symm
    rw [hAc0] at h
    exact h
  have hE0U64 (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      byteArrayReadU64 (c.acctOrEmpty m1.key).data off.toNat =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + off) := by
    have h := (f1.readU64 off (hFit1 off ho)).symm
    rw [hAc1] at h
    exact h
  have hR0U64 (off : UInt64) (ho : off.toNat + 8 ≤ 120) :
      byteArrayReadU64 (c.acctOrEmpty m2.key).data off.toNat =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + off) := by
    have h := (f2.readU64 off (hFit2 off ho)).symm
    rw [hAc2] at h
    exact h
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hPostCB : epClaimedBids ((commitTx c ms sg sPost).acctOrEmpty m1.key).data =
      sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) := by
    unfold epClaimedBids
    rw [← hK1, slot_readU64_of_readback rb1 (hFit1 EpochOff.claimedBids (by decide))]
    have h104 : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat =
        (dataPtr (S.slots.slotPtr 1)).toNat + 104 :=
      u64_add_ofNat_toNat_noWrap (k := 104) (by omega)
    exact hPostRd64 (i := 1) (by decide) (p := dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids)
      (by omega) (by omega)
  have hPostCQ : epClaimedQuote ((commitTx c ms sg sPost).acctOrEmpty m1.key).data =
      sEff.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) := by
    unfold epClaimedQuote
    rw [← hK1, slot_readU64_of_readback rb1 (hFit1 EpochOff.claimedQuote (by decide))]
    have h96 : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat =
        (dataPtr (S.slots.slotPtr 1)).toNat + 96 :=
      u64_add_ofNat_toNat_noWrap (k := 96) (by omega)
    exact hPostRd64 (i := 1) (by decide) (p := dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote)
      (by omega) (by omega)
  have hPostPend : rewPendingClaims ((commitTx c ms sg sPost).acctOrEmpty m0.key).data =
      sEff.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) := by
    unfold rewPendingClaims
    rw [← hK0, slot_readU64_of_readback rb0 (hFit0 RewOff.pendingClaims (by decide))]
    have h376 : (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 376 :=
      u64_add_ofNat_toNat_noWrap (k := 376) (by omega)
    exact hPostRd64 (i := 0) (by decide) (p := dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims)
      (by omega) (by omega)
  have hPostRoll : rewRolloverQuote ((commitTx c ms sg sPost).acctOrEmpty m0.key).data =
      sEff.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) := by
    unfold rewRolloverQuote
    rw [← hK0, slot_readU64_of_readback rb0 (hFit0 RewOff.rolloverQuote (by decide))]
    have h368 : (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 368 :=
      u64_add_ofNat_toNat_noWrap (k := 368) (by omega)
    exact hPostRd64 (i := 0) (by decide) (p := dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)
      (by omega) (by omega)
  have hLamNWChain : (c.acctOrEmpty m3.key).lamports.toNat + (c.acctOrEmpty m2.key).lamports.toNat < 2 ^ 64 := by
    rw [← hAc3, ← hAc2, ← f3.lamports, ← f2.lamports]
    exact hLamNW
  refine ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, rest,
    (commitTx c ms sg sPost).acctOrEmpty m0.key, (commitTx c ms sg sPost).acctOrEmpty m1.key,
    readChainAcctFromSlot sPost m3.key (S.slots.slotPtr 3) (c.acctOrEmpty m3.key).executable,
    hMs, hK3 ▸ f3.signer.mp hSig3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hCommitEq ▸ hReap2, hCommitEq ▸ hLk3, hL3Post, hLamNWChain,
    (by
      rw [hCommitEq, ← hK0]
      exact rb0.lookup),
    (by
      rw [hCommitEq, ← hK1]
      exact rb1.lookup),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (f1.readU8 EpochOff.settled (by
        rw [hSz1]
        decide)).symm.trans hSet1
    rw [hAc1] at h
    exact h
  · have h := (f2.readU32 BidOff.magic (by
        rw [hSz2]
        decide)).symm.trans hMag2
    rw [hAc2] at h
    exact h
  · have h := (f2.readPubkey BidOff.cfg (by
        rw [hSz2]
        decide)).symm.trans (hBidCfg.trans (f0.key.trans hK0))
    rw [hAc2] at h
    exact h
  · have h := (f2.readPubkey BidOff.epochAcc (by
        rw [hSz2]
        decide)).symm.trans (hBidEp.trans (f1.key.trans hK1))
    rw [hAc2] at h
    exact h
  · have h := (f2.readPubkey BidOff.bidder (by
        rw [hSz2]
        decide)).symm.trans (hBidBid.trans (f3.key.trans hK3))
    rw [hAc2] at h
    exact h
  · unfold bidEpochId epEpochId
    rw [hR0U64 BidOff.epochId (by decide), hE0U64 EpochOff.epochId (by decide)]
    exact hBidEpId
  · have h := (f0.readPubkey RewOff.quoteVault (by
        rw [hSz0]
        decide)).symm.trans (hVaultEq.symm.trans (f5.key.trans hK5))
    rw [hAc0] at h
    exact h.symm
  · have h := (f0.readPubkey RewOff.quoteMint (by
        rw [hSz0]
        decide)).symm.trans (hMintEq.symm.trans (f7.key.trans hK7))
    rw [hAc0] at h
    exact h.symm
  · rw [hPostCB, hCB]
    unfold epClaimedBids bidAmount
    rw [hE0U64 EpochOff.claimedBids (by decide), hR0U64 BidOff.amount (by decide)]
  · unfold epClaimedBids bidAmount
    rw [hE0U64 EpochOff.claimedBids (by decide), hR0U64 BidOff.amount (by decide)]
    exact hCBNW
  · rw [hPostCB]
    unfold epTotalBids
    rw [hE0U64 EpochOff.totalBids (by decide)]
    exact hCBLe
  · rw [hPostCQ]
    unfold epClaimedQuote epQuotePot bidAmount epTotalBids epVirtBids
    rw [hE0U64 EpochOff.claimedQuote (by decide), hE0U64 EpochOff.quotePot (by decide),
      hR0U64 BidOff.amount (by decide), hE0U64 EpochOff.totalBids (by decide),
      hE0U64 EpochOff.virtBids (by decide)]
    exact hCQMono
  · rw [hPostRoll, hPostCQ]
    unfold rewRolloverQuote epClaimedQuote epQuotePot bidAmount epTotalBids epVirtBids
    rw [hC0U64 RewOff.rolloverQuote (by decide), hE0U64 EpochOff.claimedQuote (by decide),
      hE0U64 EpochOff.quotePot (by decide), hR0U64 BidOff.amount (by decide),
      hE0U64 EpochOff.totalBids (by decide), hE0U64 EpochOff.virtBids (by decide)]
    exact hRollDust
  · intro hLastC
    rw [hPostCQ, hPostRoll]
    unfold epQuotePaid epClaimedQuote rewRolloverQuote epQuotePot bidAmount epTotalBids epVirtBids
    rw [hE0U64 EpochOff.quotePaid (by decide), hE0U64 EpochOff.claimedQuote (by decide),
      hC0U64 RewOff.rolloverQuote (by decide), hE0U64 EpochOff.quotePot (by decide),
      hR0U64 BidOff.amount (by decide), hE0U64 EpochOff.totalBids (by decide),
      hE0U64 EpochOff.virtBids (by decide)]
    apply hLastSpec
    unfold epTotalBids at hLastC
    rw [hPostCB, hE0U64 EpochOff.totalBids (by decide)] at hLastC
    exact hLastC
  · intro hNotLastC
    rw [hPostCQ, hPostRoll]
    unfold epClaimedQuote rewRolloverQuote epQuotePot bidAmount epTotalBids epVirtBids
    rw [hE0U64 EpochOff.claimedQuote (by decide), hC0U64 RewOff.rolloverQuote (by decide),
      hE0U64 EpochOff.quotePot (by decide), hR0U64 BidOff.amount (by decide),
      hE0U64 EpochOff.totalBids (by decide), hE0U64 EpochOff.virtBids (by decide)]
    apply hNotLastSpec
    unfold epTotalBids at hNotLastC
    rw [hPostCB, hE0U64 EpochOff.totalBids (by decide)] at hNotLastC
    exact hNotLastC
  · rw [hPostPend, hPostRoll]
    unfold rewPendingClaims rewRolloverQuote epQuotePot bidAmount epTotalBids epVirtBids
    rw [hC0U64 RewOff.pendingClaims (by decide), hC0U64 RewOff.rolloverQuote (by decide),
      hE0U64 EpochOff.quotePot (by decide), hR0U64 BidOff.amount (by decide),
      hE0U64 EpochOff.totalBids (by decide), hE0U64 EpochOff.virtBids (by decide)]
    exact hCons
  · intro hTok hPosPay
    rw [hCommitEq]
    have hPayEq : UInt64.ofNat (batchPayoutNat (epQuotePot (c.acctOrEmpty m1.key).data).toNat
        (bidAmount (c.acctOrEmpty m2.key).data).toNat (epTotalBids (c.acctOrEmpty m1.key).data).toNat
        (epVirtBids (c.acctOrEmpty m1.key).data).toNat) =
        UInt64.ofNat (batchPayoutNat (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot)).toNat
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount)).toNat
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat) := by
      unfold epQuotePot bidAmount epTotalBids epVirtBids
      rw [hE0U64 EpochOff.quotePot (by decide), hR0U64 BidOff.amount (by decide),
        hE0U64 EpochOff.totalBids (by decide), hE0U64 EpochOff.virtBids (by decide)]
    rw [hPayEq] at hPosPay ⊢
    simpa only [hK5, hK6, hAc5, hAc6] using hSpl (hK8.trans hTok) hPosPay
  · intro k hk0 hk1 hk2 hk3 hk5 hk6
    rw [hCommitEq]
    apply accts_unchanged_of_accMem_dirty S hLive.1 hMemDirty
    intro d hd hdl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hK0.symm ▸ hk0.symm
    · exact hK1.symm ▸ hk1.symm
    · exact hK2.symm ▸ hk2.symm
    · exact hK3.symm ▸ hk3.symm
    · exact hK5.symm ▸ hk5.symm
    · exact hK6.symm ▸ hk6.symm


end Percolator.Reward.Proofs
