/-
  Percolator.Insurance.Proofs.InsuranceExitFwdKit
  Shared view-patch, slot data-length, and `cpiDataLensValid` helpers for `InsuranceExitFwd`.
-/
import Percolator.Insurance.Proofs.InsuranceExitWriteback
import Percolator.Verify.PromiseInsBufDelayedExitFwd

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted
open LeanSVM.Verify.HandlerCpiWriteback (byteArrayReadU64_patch_disjoint)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.TypedInsCpiForward

theorem wd_acct_lam_nz {c : Chain} {ms : List TxAccMeta} {k : Pubkey}
    (hLive : InsLive c ms) (hWr : metaIsWritable ms k = true) (hPos : 0 < (c.acctOrEmpty k).data.size) :
    (c.acctOrEmpty k).lamports ≠ 0 := by
  unfold Chain.acctOrEmpty at hPos ⊢
  cases hLk : c.accts k with
  | none =>
    rw [hLk] at hPos
    cases hPos
  | some a => exact hLive k hWr a hLk

theorem wd_decodeCpiInfos_self_len (m : UInt64 → UInt8) :
    ∀ (n : Nat) (p : Ptr) (info : CpiAccountInfo),
      info ∈ decodeCpiInfos m p n → memReadU64 m (info.infoPtr + 16) = info.dataLen
  | 0, _, _, hm => by cases hm
  | n + 1, p, info, hm => by
    unfold decodeCpiInfos at hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · exact wd_decodeCpiInfos_self_len m n (p + 56) info hm'

theorem wd_slot_dataLen_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (v u : SvmState) (hLen : 2 ≤ ms.length)
    (hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 136)
    (hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    (hVHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbove : ∀ p : Ptr, v.stackSp.toNat ≤ p.toNat → u.mem p = v.mem p)
    (hFrameSV : memEqOutside v.mem S.slots.sPre.mem
      (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        (inSpan (S.slots.dataPtr 1) InsRecOff.size x ∨
          inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x)))
    (j : Fin ms.length) :
    memReadU64 u.mem (S.slots.slotPtr j.val + ABI.accLamportsOffset + 8) =
      v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) ∧
    v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN ∧
    v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct j).data.size := by
  have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
  have hLoJ := (S.slots.slot_info (S.nonDup j)).1
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLam8 : S.slots.slotPtr j.val + ABI.accLamportsOffset + 8 =
      S.slots.slotPtr j.val + ABI.accDataLenOffset := by
    rw [UInt64.add_assoc]
    rfl
  have h80NW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
      (S.slots.slotPtr j.val).toNat + 80 := by
    rw [UInt64.toNat_add, h80, Nat.mod_eq_of_lt (by omega)]
  have hUV : memReadU64 u.mem (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) := by
    rw [← memReadU64_eq_readU64 (s := v)]
    refine word_eq fun k hk => hAbove _ ?_
    have hKN : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd : (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j.val).toNat + 80 + k := by
      rw [UInt64.toNat_add, h80NW, hKN, Nat.mod_eq_of_lt (by omega)]
    omega
  have hVLen : v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) := by
    rw [← memReadU64_eq_readU64 (s := v), ← memReadU64_eq_readU64 (s := S.slots.sPre)]
    refine word_eq fun k hk => ?_
    have hKN : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd : (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j.val).toNat + 80 + k := by
      rw [UInt64.toNat_add, h80NW, hKN, Nat.mod_eq_of_lt (by omega)]
    refine hFrameSV _ fun bad => ?_
    rcases bad with low | hit
    · omega
    · rcases hit with rec | pl
      · have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
        dsimp only at hInf1
        have hD1 : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := by
          change (S.slots.slotPtr 1 + ABI.accDataOffset).toNat = _
          rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by omega)]
        have hR1 := rec.1
        have hR2 := rec.2
        have hRec136 : InsRecOff.size.toNat = 136 := rfl
        by_cases hj1 : j.val = 1
        · rw [hj1] at hAdd hR1
          omega
        · rcases TxCommitFrame.slotDisjoint (Fin.ne_of_val_ne hj1)
              (S.nonDup j) (S.nonDup ⟨1, by omega⟩) with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
      · have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
        dsimp only at hInf0
        have hSz168 : InsPoolOff.size.toNat = 168 := rfl
        have hD0 : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := by
          change (S.slots.slotPtr 0 + ABI.accDataOffset).toNat = _
          rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by omega)]
        have hP16 : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat =
            (S.slots.slotPtr 0).toNat + 88 + 16 := by
          have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
          rw [UInt64.toNat_add, hD0, h16, Nat.mod_eq_of_lt (by omega)]
        have hP1 := pl.1
        have hP2 := pl.2
        have h8 : (8 : UInt64).toNat = 8 := rfl
        by_cases hj0 : j.val = 0
        · rw [hj0] at hAdd hP1
          omega
        · rcases TxCommitFrame.slotDisjoint (Fin.ne_of_val_ne hj0)
              (S.nonDup j) (S.nonDup ⟨0, by omega⟩) with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
  have hPreLen : S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct j).data.size := (S.facts j.val j.isLt).dataLen
  have hSzLe : (S.slots.acct j).data.size ≤ MAX_PERMITTED_DATA_LENGTH :=
    S.sizes (ms[j.val]'j.isLt) (List.getElem_mem j.isLt)
  refine ⟨?_, ?_, hVLen.trans hPreLen⟩
  · rw [hLam8]
    exact hUV
  rw [hVLen, hPreLen]
  exact UInt64.le_iff_toNat_le.mpr (by
    have hMax : MAX_ACCOUNT_DATA_LEN.toNat = MAX_PERMITTED_DATA_LENGTH := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hMax]
    exact hSzLe)

private theorem expectedCpiInfosList_mem' (v : SvmState) :
    ∀ (ps : List Ptr) (infosPtr : Ptr) (info : CpiAccountInfo),
      info ∈ expectedCpiInfosList v infosPtr ps →
      ∃ p ∈ ps, ∃ q, info = expectedCpiInfo v q p
  | [], _, _, h => by cases h
  | p :: ps, infosPtr, info, h => by
    unfold expectedCpiInfosList at h
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨p, List.mem_cons_self .., infosPtr, rfl⟩
    · obtain ⟨p', hp', q, rfl⟩ := expectedCpiInfosList_mem' v ps (infosPtr + 56) info h'
      exact ⟨p', List.mem_cons_of_mem p hp', q, rfl⟩

theorem wd_self_dataLensValid (u v : SvmState) (inv : CpiInvocation) (infosPtr : Ptr)
    (ps : List Ptr)
    (hInfos : inv.infos = expectedCpiInfosList v infosPtr ps)
    (hInfoSelf : ∀ info ∈ inv.infos, memReadU64 u.mem (info.infoPtr + 16) = info.dataLen)
    (hOk : ∀ p ∈ ps,
      memReadU64 u.mem (p + ABI.accLamportsOffset + 8) = v.readU64 (p + ABI.accDataLenOffset) ∧
      v.readU64 (p + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) :
    cpiDataLensValid u.mem u.mem inv (cpiActiveInfos u.mem inv) = true := by
  refine cpiDataLensValid_active u.mem u.mem inv ?_
  have hCheckOne : ∀ info ∈ inv.infos,
      memReadU64 u.mem (info.lamportsPtr + 8) = info.dataLen ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    rw [hInfos] at hMem
    obtain ⟨p, hp, _, rfl⟩ := expectedCpiInfosList_mem' v ps infosPtr info hMem
    exact hOk p hp
  unfold cpiDataLensValid
  rw [List.all_eq_true]
  intro info hMem
  by_cases hSkip : (!cpiMetaAllowsWrite u.mem inv info || !memEq32 u.mem info.ownerPtr inv.progKeyPtr) = true
  · rw [ite_eq_left hSkip]
  · rw [ite_eq_right hSkip]
    obtain ⟨hLamLen, hLeMax⟩ := hCheckOne info hMem
    have hInfSelf := hInfoSelf info hMem
    have h1 : (info.dataLen == memReadU64 u.mem (info.lamportsPtr + 8)) = true :=
      beq_iff_eq.mpr hLamLen.symm
    have h2 : decide (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) = true := decide_eq_true hLeMax
    have h3 : (memReadU64 u.mem (info.infoPtr + 16) == memReadU64 u.mem (info.lamportsPtr + 8)) = true :=
      beq_iff_eq.mpr (hInfSelf.trans hLamLen.symm)
    have h4 : decide ((memReadU64 u.mem (info.infoPtr + 16)).toNat ≤
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) = true := by
      rw [hInfSelf]
      exact decide_eq_true (Nat.le_add_right _ _)
    have h5 : decide (memReadU64 u.mem (info.infoPtr + 16) ≤ MAX_ACCOUNT_DATA_LEN) = true := by
      rw [hInfSelf]
      exact h2
    simp only [h1, h2, h3, h4, h5, Bool.and_self]

private theorem wd_patch_u8_disjoint {ba : ByteArray} {p : Nat} {v : UInt64} {off : Nat}
    (hIn : off < ba.size) (hOut : off < p ∨ p + 8 ≤ off) :
    byteArrayRead (patch ba p (u64ToLeBytes v)) off = byteArrayRead ba off := by
  rw [patch_byte hIn]
  simp only [byteArrayRead, hIn, ↓reduceDIte]
  rcases hOut with hLt | hGe
  · have hNot : ¬ (p ≤ off) := by omega
    simp only [hNot, ↓reduceIte]
  · have hNone : (u64ToLeBytes v)[off - p]? = none :=
      List.getElem?_eq_none (by
        have hLen : (u64ToLeBytes v).length = 8 := rfl
        omega)
    by_cases hP : p ≤ off
    · simp only [hP, ↓reduceIte, hNone, Option.getD_none]
    · simp only [hP, ↓reduceIte]

theorem wd_patch_poolView {bs : ByteArray} {newTot : UInt64}
    (hSz : InsPoolOff.size.toNat ≤ bs.size) :
    InsPoolView.readBytes (patch bs InsPoolOff.totalShares.toNat (u64ToLeBytes newTot)) =
      { InsPoolView.readBytes bs with totalShares := newTot } := by
  have hSz168 : 168 ≤ bs.size := hSz
  simp only [InsPoolView.readBytes, InsPoolView.magicOff, InsPoolView.bumpOff, InsPoolView.kindOff,
    InsPoolView.cooldownOff, InsPoolView.totalSharesOff, InsPoolView.coreOff, InsPoolView.dexOff,
    InsPoolView.marketOff, InsPoolView.quoteMintOff, InsPoolView.delayOff, InsPoolView.marketIdOff,
    InsPoolOff.totalShares, UInt64.reduceToNat]
  rw [patch_u32_disjoint (by omega) (by decide), wd_patch_u8_disjoint (by omega) (by decide),
    wd_patch_u8_disjoint (by omega) (by decide), byteArrayReadU64_patch_disjoint (by omega) (by decide),
    Contract.byteArrayReadU64_patch_u64 (ba := bs) (off := 16) (v := newTot) (by omega),
    patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide),
    patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide),
    byteArrayReadU64_patch_disjoint (by omega) (by decide),
    byteArrayReadU64_patch_disjoint (by omega) (by decide)]

theorem wd_patch_recView {bs : ByteArray} {nSh nMin nPend nReq nUnl nCap : UInt64}
    (hSz : bs.size = InsRecOff.size.toNat) :
    let b1 := patch bs InsRecOff.shares.toNat (u64ToLeBytes nSh)
    let b2 := patch b1 InsRecOff.minShares.toNat (u64ToLeBytes nMin)
    let b3 := patch b2 InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes nPend)
    let b4 := patch b3 InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes nReq)
    let b5 := patch b4 InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes nUnl)
    let b6 := patch b5 InsRecOff.exitCapPayout.toNat (u64ToLeBytes nCap)
    InsReceiptView.readBytes b6 =
      { InsReceiptView.readBytes bs with
        shares := nSh, minShares := nMin, pending := nPend,
        requestSlot := nReq, unlock := nUnl, exitCap := nCap } := by
  intro b1 b2 b3 b4 b5 b6
  have s0 : bs.size = 136 := hSz
  have s1 : b1.size = 136 := by simp [b1, patch_size, s0]
  have s2 : b2.size = 136 := by simp [b2, patch_size, s1]
  have s3 : b3.size = 136 := by simp [b3, patch_size, s2]
  have s4 : b4.size = 136 := by simp [b4, patch_size, s3]
  have s5 : b5.size = 136 := by simp [b5, patch_size, s4]
  have hU32 (off : Nat) (hOff : off = 0 ∨ off = 4) : byteArrayReadU32 b6 off = byteArrayReadU32 bs off := by
    have hD : ∀ (a : ByteArray) (p : Nat) (v : UInt64), a.size = 136 →
        p = 8 ∨ p = 88 ∨ p = 96 ∨ p = 112 ∨ p = 120 ∨ p = 128 →
        byteArrayReadU32 (patch a p (u64ToLeBytes v)) off = byteArrayReadU32 a off :=
      fun a p v ha hp => patch_u32_disjoint (by omega) (by omega)
    dsimp only [b6, b5, b4, b3, b2, b1]
    rw [hD b5 _ _ s5 (by decide), hD b4 _ _ s4 (by decide), hD b3 _ _ s3 (by decide),
      hD b2 _ _ s2 (by decide), hD b1 _ _ s1 (by decide), hD bs _ _ s0 (by decide)]
  have hPk (off : Nat) (hOff : off = 16 ∨ off = 48) :
      byteArrayReadPubkey b6 off = byteArrayReadPubkey bs off := by
    have hD : ∀ (a : ByteArray) (p : Nat) (v : UInt64), a.size = 136 →
        p = 8 ∨ p = 88 ∨ p = 96 ∨ p = 112 ∨ p = 120 ∨ p = 128 →
        byteArrayReadPubkey (patch a p (u64ToLeBytes v)) off = byteArrayReadPubkey a off :=
      fun a p v ha hp => patch_pk_disjoint (by omega) (by omega)
    dsimp only [b6, b5, b4, b3, b2, b1]
    rw [hD b5 _ _ s5 (by decide), hD b4 _ _ s4 (by decide), hD b3 _ _ s3 (by decide),
      hD b2 _ _ s2 (by decide), hD b1 _ _ s1 (by decide), hD bs _ _ s0 (by decide)]
  have hU64Disj (off : Nat) (hOff : off = 80 ∨ off = 104) :
      byteArrayReadU64 b6 off = byteArrayReadU64 bs off := by
    have hD : ∀ (a : ByteArray) (p : Nat) (v : UInt64), a.size = 136 →
        p = 8 ∨ p = 88 ∨ p = 96 ∨ p = 112 ∨ p = 120 ∨ p = 128 →
        byteArrayReadU64 (patch a p (u64ToLeBytes v)) off = byteArrayReadU64 a off :=
      fun a p v ha hp => byteArrayReadU64_patch_disjoint (by omega) (by omega)
    dsimp only [b6, b5, b4, b3, b2, b1]
    rw [hD b5 _ _ s5 (by decide), hD b4 _ _ s4 (by decide), hD b3 _ _ s3 (by decide),
      hD b2 _ _ s2 (by decide), hD b1 _ _ s1 (by decide), hD bs _ _ s0 (by decide)]
  have f8 : byteArrayReadU64 b6 8 = nSh := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (ba := bs) (off := 8) (v := nSh) (by omega)
  have f88 : byteArrayReadU64 b6 88 = nPend := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (ba := b2) (off := 88) (v := nPend) (by omega)
  have f96 : byteArrayReadU64 b6 96 = nUnl := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (ba := b4) (off := 96) (v := nUnl) (by omega)
  have f112 : byteArrayReadU64 b6 112 = nReq := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (ba := b3) (off := 112) (v := nReq) (by omega)
  have f120 : byteArrayReadU64 b6 120 = nCap :=
    Contract.byteArrayReadU64_patch_u64 (ba := b5) (off := 120) (v := nCap) (by omega)
  have f128 : byteArrayReadU64 b6 128 = nMin := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (ba := b1) (off := 128) (v := nMin) (by omega)
  simp only [InsReceiptView.readBytes, InsReceiptView.magicOff, InsReceiptView.bucketOff,
    InsReceiptView.sharesOff, InsReceiptView.poolOff, InsReceiptView.ownerOff,
    InsReceiptView.depositSlotOff, InsReceiptView.pendingOff, InsReceiptView.unlockOff,
    InsReceiptView.startSlotOff, InsReceiptView.requestSlotOff, InsReceiptView.exitCapOff,
    InsReceiptView.minSharesOff, UInt64.reduceToNat]
  rw [hU32 0 (.inl rfl), hU32 4 (.inr rfl), f8, hPk 16 (.inl rfl), hPk 48 (.inr rfl),
    hU64Disj 80 (.inl rfl), f88, f96, hU64Disj 104 (.inr rfl), f112, f120, f128]

/-- Lift `Contract.Encodes` at `mid` plus `post.mem = mid.mem` on slots `0` and `1` into
    committed `pool` and `receipt` accounts with exact `withdrawnPool` / `withdrawnReceipt` views. -/
theorem wd_commit_slot01_of_mid {c : Chain} {pid pool receipt owner : Pubkey}
    {ms : List TxAccMeta} {ix : ByteArray} {burn : UInt64}
    (S : LocalTxSetup c ms [owner] ix pid) (hLive : InsLive c ms) (hLen2 : 2 ≤ ms.length)
    (hK0 : (ms[0]'(by omega)).key = pool) (hK1 : (ms[1]'(by omega)).key = receipt)
    (hWr0 : metaIsWritable ms pool = true) (hWr1 : metaIsWritable ms receipt = true)
    (hPoolNeRec : pool ≠ receipt)
    (hPoolSz : InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool).data.size)
    (hRecSz : (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat)
    {rd : WithdrawRead} {plan : WithdrawPlan} {mid post : SvmState}
    (hTotEq : plan.newTotSh = (withdrawnPool burn (InsPoolView.readBytes (c.acctOrEmpty pool).data)).totalShares)
    (hRecEq :
      { InsReceiptView.readBytes (c.acctOrEmpty receipt).data with
        shares := plan.newRecSh, minShares := plan.newMin, pending := plan.newPending,
        requestSlot := plan.newReqSlot, unlock := plan.newUnlock, exitCap := plan.newCap } =
      withdrawnReceipt (InsPoolView.readBytes (c.acctOrEmpty pool).data) burn
        (InsReceiptView.readBytes (c.acctOrEmpty receipt).data))
    (hMidEnc : Contract.Encodes c ⟨pid, ms, [owner]⟩
      (((Contract.words pool (withdrawPoolWrites rd c.slot plan).words).seq
        (Contract.words receipt (withdrawReceiptWrites rd c.slot plan).words)).apply c.acctOrEmpty) mid)
    (hPres0 : ∀ x : Ptr, (S.slots.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty pool).data.size → post.mem x = mid.mem x)
    (hPres1 : ∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size → post.mem x = mid.mem x) :
    ∃ p' r', (commitTx c ms [owner] post).accts pool = some p' ∧
      (commitTx c ms [owner] post).accts receipt = some r' ∧
      InsPoolView.readBytes p'.data = withdrawnPool burn (InsPoolView.readBytes (c.acctOrEmpty pool).data) ∧
      InsReceiptView.readBytes r'.data = withdrawnReceipt (InsPoolView.readBytes (c.acctOrEmpty pool).data) burn
        (InsReceiptView.readBytes (c.acctOrEmpty receipt).data) := by
  have hEnc0 := hMidEnc 0 (show 0 < ms.length by omega) (hK0.symm ▸ hWr0)
    (S.slots.hNonDup ⟨0, by omega⟩ (S.nonDup ⟨0, by omega⟩))
  have hEnc1 := hMidEnc 1 (show 1 < ms.length by omega) (hK1.symm ▸ hWr1)
    (S.slots.hNonDup ⟨1, by omega⟩ (S.nonDup ⟨1, by omega⟩))
  dsimp only at hEnc0 hEnc1
  rw [hK0] at hEnc0
  rw [hK1] at hEnc1
  have hW1 : (withdrawPoolWrites rd c.slot plan).words = [(InsPoolOff.totalShares, plan.newTotSh)] := rfl
  have hW2 : (withdrawReceiptWrites rd c.slot plan).words =
      [(InsRecOff.shares, plan.newRecSh), (InsRecOff.minShares, plan.newMin),
       (InsRecOff.pendingWithdrawShares, plan.newPending),
       (InsRecOff.withdrawRequestSlot, plan.newReqSlot),
       (InsRecOff.withdrawUnlockSlot, plan.newUnlock),
       (InsRecOff.exitCapPayout, plan.newCap)] := rfl
  have hApp0 : (((Contract.words pool (withdrawPoolWrites rd c.slot plan).words).seq
      (Contract.words receipt (withdrawReceiptWrites rd c.slot plan).words)).apply c.acctOrEmpty) pool =
      { c.acctOrEmpty pool with
        data := patch (c.acctOrEmpty pool).data InsPoolOff.totalShares.toNat (u64ToLeBytes plan.newTotSh) } := by
    rw [hW1, hW2]
    simp [Contract.words, Contract.apply, hPoolNeRec]
  have hApp1 : (((Contract.words pool (withdrawPoolWrites rd c.slot plan).words).seq
      (Contract.words receipt (withdrawReceiptWrites rd c.slot plan).words)).apply c.acctOrEmpty) receipt =
      let b1 := patch (c.acctOrEmpty receipt).data InsRecOff.shares.toNat (u64ToLeBytes plan.newRecSh)
      let b2 := patch b1 InsRecOff.minShares.toNat (u64ToLeBytes plan.newMin)
      let b3 := patch b2 InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes plan.newPending)
      let b4 := patch b3 InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes plan.newReqSlot)
      let b5 := patch b4 InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes plan.newUnlock)
      { c.acctOrEmpty receipt with
        data := patch b5 InsRecOff.exitCapPayout.toNat (u64ToLeBytes plan.newCap) } := by
    rw [hW1, hW2]
    simp [Contract.words, Contract.apply, hPoolNeRec.symm]
  rw [hApp0] at hEnc0
  rw [hApp1] at hEnc1
  have hLam0 : mid.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty pool).lamports :=
    congrArg ChainAcct.lamports hEnc0
  have hLam1 : mid.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty receipt).lamports :=
    congrArg ChainAcct.lamports hEnc1
  have hDat0 : readByteArray mid (S.slots.dataPtr 0)
      (mid.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat =
      patch (c.acctOrEmpty pool).data InsPoolOff.totalShares.toNat (u64ToLeBytes plan.newTotSh) :=
    congrArg ChainAcct.data hEnc0
  have hDat1 : readByteArray mid (S.slots.dataPtr 1)
      (mid.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat =
      let b1 := patch (c.acctOrEmpty receipt).data InsRecOff.shares.toNat (u64ToLeBytes plan.newRecSh)
      let b2 := patch b1 InsRecOff.minShares.toNat (u64ToLeBytes plan.newMin)
      let b3 := patch b2 InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes plan.newPending)
      let b4 := patch b3 InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes plan.newReqSlot)
      let b5 := patch b4 InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes plan.newUnlock)
      patch b5 InsRecOff.exitCapPayout.toNat (u64ToLeBytes plan.newCap) :=
    congrArg ChainAcct.data hEnc1
  have hLen0Nat : (mid.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty pool).data.size := by
    have h := congrArg ByteArray.size hDat0
    simpa only [readByteArray_size, patch_size] using h
  have hLen1Nat : (mid.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty receipt).data.size := by
    have h := congrArg ByteArray.size hDat1
    simpa only [readByteArray_size, patch_size] using h
  have hLen0 : mid.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty pool).data.size := by
    rw [← hLen0Nat, UInt64.ofNat_toNat]
  have hLen1 : mid.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty receipt).data.size := by
    rw [← hLen1Nat, UInt64.ofNat_toNat]
  refine wd_commit_slot01_of_pres S hLive hLen2 hK0 hK1 hWr0 hWr1 hPoolSz hRecSz
    ⟨hLam0, hLen0, ?_⟩ ⟨hLam1, hLen1, ?_⟩ hPres0 hPres1
  · rw [← hLen0Nat, hDat0, wd_patch_poolView hPoolSz, hTotEq]
    rfl
  · rw [← hLen1Nat, hDat1, wd_patch_recView hRecSz]
    exact hRecEq

/-- Preserve slots `0` (`pool`) and `1` (`receipt`) across `cpiWithdrawInsurance` (`pool` is read-only
    in CPI metas, `receipt` is absent from CPI views) and `log64`. -/
theorem wd_cpi_preserve_01_mem {c : Chain}
    {pid pool receipt owner dex mkt dest mint vault tok core : Pubkey}
    {ms : List TxAccMeta} {ix : ByteArray}
    (S : LocalTxSetup c ms [owner] ix pid)
    (hMs : ms = Audit.withdrawMetas pool receipt owner dex mkt dest mint vault tok core)
    {mid v u t post : SvmState}
    (hVHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMems : ∀ a ∈
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).views,
      inAccMem a 88)
    (hVFrame : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → v.mem x = mid.mem x)
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).entries
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).views 736)
    (hKeysV : ∀ j : Fin ms.length, accKey v (S.slots.slotPtr j.val) = (ms[j.val]'j.isLt).key)
    (hLensV : ∀ j : Fin ms.length,
      v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (S.slots.acct j).data.size) :
    (∀ x : Ptr, (S.slots.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty pool).data.size → post.mem x = mid.mem x) ∧
    (∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size → post.mem x = mid.mem x) := by
  have hMsLen : ms.length = 10 := by
    rw [hMs]
    rfl
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hK0 : (ms[0]'(by omega)).key = pool := by
    subst hMs
    rfl
  have hK1 : (ms[1]'(by omega)).key = receipt := by
    subst hMs
    rfl
  have hA0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool := congrArg c.acctOrEmpty hK0
  have hA1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty receipt := congrArg c.acctOrEmpty hK1
  have hDisjOf (j1 j2 : Fin ms.length) (hNe : j1 ≠ j2) :
      (AccountView.dataPtr (S.slots.slotPtr j2.val)).toNat +
          (v.readU64 (S.slots.slotPtr j2.val + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      ((S.slots.slotPtr j1.val).toNat +
          (UInt64.ofNat (88 + (S.slots.acct j1).data.size)).toNat ≤ (S.slots.slotPtr j2.val).toNat ∨
        (AccountView.dataPtr (S.slots.slotPtr j2.val)).toNat +
          (v.readU64 (S.slots.slotPtr j2.val + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ (S.slots.slotPtr j1.val).toNat) := by
    have hInf1 := (S.slots.slot_info (S.nonDup j1)).2.1
    have hInf2 := (S.slots.slot_info (S.nonDup j2)).2.1
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hD2 : (AccountView.dataPtr (S.slots.slotPtr j2.val)).toNat = (S.slots.slotPtr j2.val).toNat + 88 :=
      u64_add_toNat_noWrap (by omega)
    have hL2 : (v.readU64 (S.slots.slotPtr j2.val + ABI.accDataLenOffset)).toNat = (S.slots.acct j2).data.size := by
      rw [hLensV j2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hSz1 : (UInt64.ofNat (88 + (S.slots.acct j1).data.size)).toNat = 88 + (S.slots.acct j1).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
    refine ⟨by omega, ?_⟩
    rcases TxCommitFrame.slotDisjoint hNe (S.nonDup j1) (S.nonDup j2) with hL | hR
    · left
      omega
    · right
      omega
  have hRo0 : ∀ ip : Ptr,
      cpiMetaAllowsWrite u.mem
        ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)
        (expectedCpiInfo v ip (S.slots.slotPtr 0)) = false := by
    intro ip
    refine readonly_meta_preserved hSpec.wire hVHi (S.slots.slotPtr 0)
      (AccWindow.of_inAccMem88 (hMems (S.slots.slotPtr 0) (by simp [withdrawLayout, metasFirstLayout])))
      (fun e he _ => by
        dsimp only [withdrawLayout, metasFirstLayout, withdrawEntries] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals exact AccWindow.of_inAccMem88 (hMems _ (by simp [withdrawLayout, metasFirstLayout])))
      (fun e he hW => by
        have hNd := S.keys
        rw [hMs] at hNd
        simp only [Audit.withdrawMetas, Audit.depositMetas, List.map_cons, List.map_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          and_true] at hNd
        obtain ⟨⟨_, _, h03, h04, h05, _, h07, _, _⟩, _⟩ := hNd
        dsimp only [withdrawLayout, metasFirstLayout, withdrawEntries] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hKeysV ⟨3, by omega⟩, hKeysV ⟨0, by omega⟩]
          subst hMs
          exact Ne.symm h03
        · rw [hKeysV ⟨4, by omega⟩, hKeysV ⟨0, by omega⟩]
          subst hMs
          exact Ne.symm h04
        · exact absurd rfl hW
        · rw [hKeysV ⟨5, by omega⟩, hKeysV ⟨0, by omega⟩]
          subst hMs
          exact Ne.symm h05
        · exact absurd rfl hW
        · rw [hKeysV ⟨7, by omega⟩, hKeysV ⟨0, by omega⟩]
          subst hMs
          exact Ne.symm h07
        · exact absurd rfl hW) ip
  have hPresSpan (j : Fin ms.length) (hDisjV : ∀ a ∈
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).views,
      (∀ ip, cpiMetaAllowsWrite u.mem
        ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)
        (expectedCpiInfo v ip a) = false) ∨
      SplTokenSpecs.accCallerWritable v a = false ∨
      ((AccountView.dataPtr a).toNat + (v.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
        ((S.slots.slotPtr j.val).toNat + (UInt64.ofNat (88 + (S.slots.acct j).data.size)).toNat ≤ a.toNat ∨
          (AccountView.dataPtr a).toNat + (v.readU64 (a + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat ≤ (S.slots.slotPtr j.val).toNat))) :
      ∀ x : Ptr, (S.slots.slotPtr j.val).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size →
        post.mem x = mid.mem x := by
    have hLo := (S.slots.slot_info (S.nonDup j)).1
    have hInf := (S.slots.slot_info (S.nonDup j)).2.1
    have hSz : (UInt64.ofNat (88 + (S.slots.acct j).data.size)).toNat = 88 + (S.slots.acct j).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hUnch := preserve_span_meta hSpec.wire hSpec.frame hVHi (by omega) hMems hDisjV
    intro x hx1 hx2
    rw [hPostMem]
    have hIn : inSpan (S.slots.slotPtr j.val) (UInt64.ofNat (88 + (S.slots.acct j).data.size)) x := by
      unfold inSpan
      omega
    exact (hUnch x hIn).symm.trans (hVFrame x (by omega))
  refine ⟨?_, ?_⟩
  · have h := hPresSpan ⟨0, by omega⟩ fun a ha => by
      dsimp only [withdrawLayout, metasFirstLayout] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (hDisjOf ⟨0, by omega⟩ ⟨3, by omega⟩ (Fin.ne_of_val_ne (show (0 : Nat) ≠ 3 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨0, by omega⟩ ⟨4, by omega⟩ (Fin.ne_of_val_ne (show (0 : Nat) ≠ 4 by decide))))
      · exact Or.inl hRo0
      · exact Or.inr (Or.inr (hDisjOf ⟨0, by omega⟩ ⟨5, by omega⟩ (Fin.ne_of_val_ne (show (0 : Nat) ≠ 5 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨0, by omega⟩ ⟨6, by omega⟩ (Fin.ne_of_val_ne (show (0 : Nat) ≠ 6 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨0, by omega⟩ ⟨7, by omega⟩ (Fin.ne_of_val_ne (show (0 : Nat) ≠ 7 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨0, by omega⟩ ⟨8, by omega⟩ (Fin.ne_of_val_ne (show (0 : Nat) ≠ 8 by decide))))
    simpa only [hA0] using h
  · have h := hPresSpan ⟨1, by omega⟩ fun a ha => by
      dsimp only [withdrawLayout, metasFirstLayout] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (hDisjOf ⟨1, by omega⟩ ⟨3, by omega⟩ (Fin.ne_of_val_ne (show (1 : Nat) ≠ 3 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨1, by omega⟩ ⟨4, by omega⟩ (Fin.ne_of_val_ne (show (1 : Nat) ≠ 4 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨1, by omega⟩ ⟨0, by omega⟩ (Fin.ne_of_val_ne (show (1 : Nat) ≠ 0 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨1, by omega⟩ ⟨5, by omega⟩ (Fin.ne_of_val_ne (show (1 : Nat) ≠ 5 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨1, by omega⟩ ⟨6, by omega⟩ (Fin.ne_of_val_ne (show (1 : Nat) ≠ 6 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨1, by omega⟩ ⟨7, by omega⟩ (Fin.ne_of_val_ne (show (1 : Nat) ≠ 7 by decide))))
      · exact Or.inr (Or.inr (hDisjOf ⟨1, by omega⟩ ⟨8, by omega⟩ (Fin.ne_of_val_ne (show (1 : Nat) ≠ 8 by decide))))
    simpa only [hA1] using h

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
