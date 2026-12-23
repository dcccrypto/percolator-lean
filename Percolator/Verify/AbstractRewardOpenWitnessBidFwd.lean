import Percolator.Verify.AbstractRewardOpenWitnessBidDisp
import Percolator.Verify.AbstractRewardOpenWitnessBidPost

/-!
Constructive forward dispatch of `RewardModule.dispatch` Op 2 (`handleSubmitBid`) for a fresh
`BidReceipt`, producing exact post-state balances, receipt fields, and tight memory frame.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessBidFwd

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardOpenWitnessBidExec
open Percolator.Verify.AbstractRewardOpenWitnessBidPre
open Percolator.Verify.AbstractRewardOpenWitnessBidPost
open Percolator.Verify.AbstractRewardOpenWitnessBidDisp

private theorem span_lo {p : Ptr} {w : UInt64} (h : SpanValid p w) :
    STACK_MEM_HI.toNat ≤ p.toNat := by
  have h1 := h.1
  have h2 : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  omega

private theorem splBal_agree {s0 s2 : SvmState} {rc a : AccountView}
    (aV : SpanValid a.dataPtr 165) (hSpan : inAccMem a 253)
    (hFr : MemStackOr s0 s2 (inSpan rc.dataPtr 120))
    (hDisj : ∀ x, inSpan a 253 x → ¬ inSpan rc.dataPtr 120 x) :
    splBalance s2 a = splBalance s0 a := by
  unfold splBalance
  have hF := aV.field_noWrap (off := SPL_TOKEN_AMOUNT_OFF) (w := 8) (by decide)
  refine readU64_eq_of_mem_agree hF.2.1 fun x hx => hFr x fun hor => ?_
  rcases hor with hLo | hIn
  · have := aV.1
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    unfold inSpanNat at hx
    omega
  · have h1 := hSpan.2
    have hD : a.dataPtr.toNat = a.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    exact hDisj x (by
      unfold inSpanNat at hx
      unfold inSpan
      have : (253 : UInt64).toNat = 253 := rfl
      have : (SPL_TOKEN_AMOUNT_OFF : UInt64).toNat = 64 := rfl
      omega) hIn

/-- Forward constructive execution of `RewardModule.dispatch` Op 2 (`handleSubmitBid`) for a fresh
`BidReceipt`, with owner-signed SPL `TransferChecked` and exact post-state balances + frame. -/
theorem bid_dispatch_fresh_exists {s : SvmState}
    {cfg ep rc bd bTok esc tm tp : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (H : BidFreshPre s cfg ep rc bd bTok esc tm tp ix progId amount) :
    ∃ sPost, RewardModule.dispatch ACC_MEM_LO s = .ok () sPost ∧
      MemStackOr s sPost (fun x => inSpan rc.dataPtr 120 x ∨
        inSpan (ep.dataPtr + EpochOff.totalBids) 8 x ∨ transferBalanceWrites bTok esc x) ∧
      splBalance sPost bTok = splBalance s bTok - amount ∧
      splBalance sPost esc = splBalance s esc + amount ∧
      sPost.readU64 (ep.dataPtr + EpochOff.totalBids) =
        s.readU64 (ep.dataPtr + EpochOff.totalBids) + amount ∧
      sPost.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID ∧
      readPubkey sPost (rc.dataPtr + BidOff.cfg) = accKey s cfg ∧
      readPubkey sPost (rc.dataPtr + BidOff.epochAcc) = accKey s ep ∧
      readPubkey sPost (rc.dataPtr + BidOff.bidder) = accKey s bd ∧
      sPost.readU64 (rc.dataPtr + BidOff.epochId) = s.readU64 (ep.dataPtr + EpochOff.epochId) ∧
      sPost.readU64 (rc.dataPtr + BidOff.amount) = amount := by
  have hAccLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨s1, hSlot, hSp1, hSl1, hTx1, hHd1, hCp1, hBs1, hLk1, hPr1, hOut1⟩ := getSlot_top H.spTop
  have ag1_u8 {p : Ptr} (hLo : STACK_MEM_HI.toNat ≤ p.toNat) : s1.mem p = s.mem p := hOut1 p hLo
  have ag1_u32 {p : Ptr} (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 4 ≤ 2 ^ 64) :
      s1.readU32 p = s.readU32 p :=
    readU32_eq_of_mem_agree hNW fun x hx => hOut1 x (by
      unfold inSpanNat at hx
      omega)
  have ag1_u64 {p : Ptr} (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
      s1.readU64 p = s.readU64 p :=
    readU64_eq_of_mem_agree hNW fun x hx => hOut1 x (by
      unfold inSpanNat at hx
      omega)
  have ag1_pk {p : Ptr} (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey s1 p = readPubkey s p :=
    readPubkey_eq_of_mem_agree hNW fun x hx => hOut1 x (by
      unfold inSpanNat at hx
      omega)
  let epId := s.readU64 (ep.dataPtr + EpochOff.epochId)
  obtain ⟨s2, hFresh, hFr12, hSp2, hSl2, hTx2, hHd2, hCp2, hBs2, hLk2, hPr2,
    hMag2, hCfg2, hEp2, hBd2, hId2, hAmt2⟩ :=
    freshReceipt_exec (s := s1) (epId := epId) H.rcV H.cfgKV H.epKV H.bdKV
      H.rcDisjCfgK H.rcDisjEpK H.rcDisjBdK
  have hFr02 : MemStackOr s s2 (inSpan rc.dataPtr 120) := fun x hx =>
    (hFr12 x hx).trans (hOut1 x (Nat.le_of_not_lt fun h => hx (Or.inl h)))
  rw [ag1_pk (span_lo H.cfgKV) (Nat.le_of_lt H.cfgKV.2)] at hCfg2
  rw [ag1_pk (span_lo H.epKV) (Nat.le_of_lt H.epKV.2)] at hEp2
  rw [ag1_pk (span_lo H.bdKV) (Nat.le_of_lt H.bdKV.2)] at hBd2
  have hXfer2 : TransferInputs s2 tp bTok tm esc bd amount
      (s.mem (cfg.dataPtr + RewOff.targetDecimals)) :=
    xferInputs_transport (hHd2.trans hHd1) (hTx2.trans hTx1) (hBs2.trans (hBs1.trans H.baseNone))
      (hLk2.trans hLk1) (hPr2.trans hPr1) (fun x hx => hFr02 x fun hor => by
        rcases hor with hLo | hIn
        · rcases hx with h | h | h | h | h
          · have := H.xfer.tokenSpan.1
            unfold inSpan at h
            omega
          · have := H.xfer.sourceSpan.1
            unfold inSpan at h
            omega
          · have := H.xfer.mintSpan.1
            unfold inSpan at h
            omega
          · have := H.xfer.destSpan.1
            unfold inSpan at h
            omega
          · have := H.xfer.authoritySpan.1
            unfold inSpan at h
            omega
        · exact H.rcDisjXfer x hx hIn) H.xfer
  have hSig2 : SplTokenSpecs.accCallerSigner s2 bd = true := by
    unfold SplTokenSpecs.accCallerSigner
    rw [hPr2, hPr1]
    have h1 := H.xfer.authoritySpan.1
    have h2 := H.xfer.authoritySpan.2
    have hA : (bd + 1).toNat = bd.toNat + 1 := u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
    have hIn : inSpan bd 88 (bd + 1) := by
      unfold inSpan
      have : (88 : UInt64).toNat = 88 := rfl
      omega
    have hM : s2.mem (bd + 1) = s.mem (bd + 1) := hFr02 _ fun hor =>
      hor.elim (fun hLo => by omega) (H.rcDisjXfer _ (Or.inr (Or.inr (Or.inr (Or.inr hIn)))))
    rw [hM]
    exact H.callerSig
  have hRoom2 : StackRoom s2 377 :=
    ⟨by rw [hSp2, hSp1]
        decide,
     by rw [hSp2, hSp1]
        decide⟩
  obtain ⟨⟨⟩, s3, hExec3, hSrc3, hEsc3⟩ := tokenTransferChecked_succeeds hXfer2 hRoom2 hSig2
  have hEsc2 : splBalance s2 esc = splBalance s esc :=
    splBal_agree H.escV H.xfer.destSpan hFr02 fun x h => H.rcDisjXfer x (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hSrc2 : splBalance s2 bTok = splBalance s bTok :=
    splBal_agree H.bTokV H.xfer.sourceSpan hFr02 fun x h => H.rcDisjXfer x (Or.inr (Or.inl h))
  rw [hSrc2] at hSrc3
  rw [hEsc2] at hEsc3
  obtain ⟨hTot3, hVirt3, hAmt3, hFr05, hBTok5, hEsc5, hTot5, hMag5, hCfg5, hEp5, hBd5, hId5, hAmt5⟩ :=
    bid_step_writes H.epV H.rcV H.bTokV H.escV H.rcDisjEp H.epDisjBal H.rcDisjBal
      hFr02 hExec3.mem hSrc3 hEsc3 hMag2 hCfg2 hEp2 hBd2 hId2 hAmt2
  let newTot := s.readU64 (ep.dataPtr + EpochOff.totalBids) + amount
  let s4 := s3.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot
  let s5 := s4.writeU64 (rc.dataPtr + BidOff.amount) amount
  obtain ⟨sPost, hLog, hMemP⟩ := ok_log64 EVT_SUBMIT_BID epId amount amount newTot s5
  have hU64P (p : Ptr) : sPost.readU64 p = s5.readU64 p :=
    readU64_eq_of_mem_eq fun _ _ => congrFun hMemP _
  have hU32P (p : Ptr) : sPost.readU32 p = s5.readU32 p := by
    unfold SvmState.readU32
    rw [hMemP]
  have hPkP (p : Ptr) : readPubkey sPost p = readPubkey s5 p := by
    unfold readPubkey
    rw [hU64P, hU64P, hU64P, hU64P]
  refine ⟨sPost, ?_, fun x hx => (congrFun hMemP x).trans (hFr05 x hx),
    (hU64P _).trans hBTok5, (hU64P _).trans hEsc5, (hU64P _).trans hTot5, (hU32P _).trans hMag5,
    (hPkP _).trans hCfg5, (hPkP _).trans hEp5, (hPkP _).trans hBd5,
    (hU64P _).trans hId5, (hU64P _).trans hAmt5⟩
  have agK (a : AccountView) (hm : inAccMem a 88) : accKey s1 a = accKey s a := by
    have h1 := hm.1
    have h2 := hm.2
    have hK : a.keyPtr.toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact ag1_pk (by omega) (by omega)
  have hEnd1 : s1.readU64 (ep.dataPtr + EpochOff.endSlot) = s.readU64 (ep.dataPtr + EpochOff.endSlot) := by
    have hF := H.epV.field_noWrap (off := EpochOff.endSlot) (w := 8) (by decide)
    exact ag1_u64 (Nat.le_trans (span_lo H.epV) (by omega)) hF.2.1
  have hCfgPk1 (off : UInt64) (hw : off.toNat + 32 ≤ 400) :
      readPubkey s1 (cfg.dataPtr + off) = readPubkey s (cfg.dataPtr + off) := by
    have hF := H.cfgV.field_noWrap (off := off) (w := 32) hw
    exact ag1_pk (Nat.le_trans (span_lo H.cfgV) (by omega)) hF.2.1
  have hAmt1 : s1.readU64 (ix.ptr + 1) = amount := by
    have hF := H.ixV.field_noWrap (off := 1) (w := 8) (by decide)
    exact (ag1_u64 (Nat.le_trans (span_lo H.ixV) (by omega)) hF.2.1).trans H.ixAmt
  have hRcOwn1 : accOwner s1 rc = readPubkey s1 progId := by
    have h1 := H.rcMem.1
    have h2 := H.rcMem.2
    have hO : rc.ownerPtr.toNat = rc.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    unfold accOwner
    rw [ag1_pk (by omega) (by omega), ag1_pk (span_lo H.progV) (Nat.le_of_lt H.progV.2)]
    exact H.rcOwn
  have hRcLen1 : s1.readU64 (rc + ABI.accDataLenOffset) = BidOff.size := by
    have h1 := H.rcMem.1
    have h2 := H.rcMem.2
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hL : (rc + ABI.accDataLenOffset).toNat = rc.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact (ag1_u64 (by omega) (by omega)).trans H.rcLen
  have hRcLam1 : s1.readU64 (rc + ABI.accLamportsOffset) ≠ 0 := by
    have h1 := H.rcMem.1
    have h2 := H.rcMem.2
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have hL : (rc + ABI.accLamportsOffset).toNat = rc.toNat + 72 := u64_add_toNat_noWrap (by omega)
    rw [ag1_u64 (by omega) (by omega)]
    exact H.rcFunded
  have hEpId1 : s1.readU64 (ep.dataPtr + EpochOff.epochId) = epId := by
    have hF := H.epV.field_noWrap (off := EpochOff.epochId) (w := 8) (by decide)
    exact ag1_u64 (Nat.le_trans (span_lo H.epV) (by omega)) hF.2.1
  have hRcMag1 : s1.readU32 (rc.dataPtr + BidOff.magic) = 0 := by
    have hF := H.rcV.field_noWrap (off := BidOff.magic) (w := 4) (by decide)
    exact (ag1_u32 (Nat.le_trans (span_lo H.rcV) (by omega)) hF.2.1).trans H.rcMagic0
  have hRcSig1 : s1.mem (rc + ABI.accIsSignerOffset) ≠ 0 := by
    have h1 := H.rcMem.1
    have h2 := H.rcMem.2
    have hS1 : (rc + ABI.accIsSignerOffset).toNat = rc.toNat + 1 :=
      u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
    rw [ag1_u8 (by omega)]
    exact H.sRc
  have hDec2 : s2.mem (cfg.dataPtr + RewOff.targetDecimals) = s.mem (cfg.dataPtr + RewOff.targetDecimals) := by
    have hF := H.cfgV.field_noWrap (off := RewOff.targetDecimals) (w := 1) (by decide)
    refine hFr02 _ fun hor => hor.elim (fun hLo => by
      have := span_lo H.cfgV
      omega) fun hIn =>
      not_inSpan_of_spansDisjoint H.rcDisjCfg (by
        unfold inSpan
        have : (400 : UInt64).toNat = 400 := rfl
        have : RewOff.targetDecimals.toNat < 400 := by decide
        omega) hIn
  have hNe1 : accKey s1 bTok ≠ accKey s1 esc := by
    rw [agK bTok H.bTokMem, agK esc H.escMem]
    exact H.tokNeEsc
  have hAddVirt : newTot.toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 := by
    dsimp only [newTot]
    have := H.sumOk
    rw [u64_add_toNat_noWrap (by omega)]
    exact H.sumOk
  exact bid_handle_ok H hSlot hEnd1
    ((agK esc H.escMem).trans (H.cfgEsc.trans (hCfgPk1 _ (by decide)).symm))
    ((agK tm H.tmMem).trans (H.cfgTm.trans (hCfgPk1 _ (by decide)).symm))
    ((agK tp H.tpMem).trans (H.cfgTp.trans (hCfgPk1 _ (by decide)).symm))
    hNe1 hAmt1 hRcOwn1 hRcLen1 hRcLam1 hEpId1 hRcMag1 hRcSig1 hFresh hEsc2 hDec2 hExec3.run
    hEsc3 hTot3 rfl hVirt3 hAmt3 hAddVirt hLog

end Percolator.Verify.AbstractRewardOpenWitnessBidFwd

#print axioms Percolator.Verify.AbstractRewardOpenWitnessBidFwd.bid_dispatch_fresh_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessBidFwd."