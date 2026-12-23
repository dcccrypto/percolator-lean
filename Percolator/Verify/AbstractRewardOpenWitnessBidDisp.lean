import Percolator.Verify.AbstractRewardOpenWitnessBidPre

/-!
Monadic step combinators (`ok_*`) and dispatch helper (`bid_handle_ok`) composing
`RewardModule.dispatch` Op 2 (`handleSubmitBid`) for a fresh `BidReceipt`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessBidDisp

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardOpenWitnessBidPre

theorem ok_u64 {s : SvmState} {p off v : UInt64} (h : s.readU64 (p + off) = v) :
    loadU64 p off s = .ok v s := by
  change SvmStep.ok (s.readU64 (p + off)) s = .ok v s
  rw [h]

theorem ok_u32 {s : SvmState} {p off : UInt64} {v : UInt32} (h : s.readU32 (p + off) = v) :
    loadU32 p off s = .ok v s := by
  change SvmStep.ok (s.readU32 (p + off)) s = .ok v s
  rw [h]

theorem ok_u8 {s : SvmState} {p off : UInt64} {v : UInt8} (h : s.mem (p + off) = v) :
    loadU8 p off s = .ok v s := by
  change SvmStep.ok (s.mem (p + off)) s = .ok v s
  rw [h]

theorem ok_len {s : SvmState} {a : AccountView} {v : UInt64}
    (h : s.readU64 (a + ABI.accDataLenOffset) = v) : AccountView.dataLen a s = .ok v s := by
  change SvmStep.ok (s.readU64 (a + ABI.accDataLenOffset)) s = .ok v s
  rw [h]

theorem ok_nd {s : SvmState} {a : AccountView} (h : s.mem a = ABI.nonDupMarker) :
    RewardModule.requireNonDup a s = .ok () s := by
  unfold RewardModule.requireNonDup
  change (SolanaM.require (s.mem a == ABI.nonDupMarker) PErr.aliasedAccounts) s = .ok () s
  rw [h]
  rfl

theorem ok_sig {s : SvmState} {a : AccountView} (h : s.mem (a + ABI.accIsSignerOffset) ≠ 0) :
    AccountView.isSigner a s = .ok true s := by
  unfold AccountView.isSigner
  change SvmStep.ok (s.mem (a + ABI.accIsSignerOffset) != 0) s = .ok true s
  simp [h]

theorem ok_wr {s : SvmState} {a : AccountView} (h : s.mem (a + ABI.accIsWritableOffset) ≠ 0) :
    AccountView.isWritable a s = .ok true s := by
  unfold AccountView.isWritable
  change SvmStep.ok (s.mem (a + ABI.accIsWritableOffset) != 0) s = .ok true s
  simp [h]

theorem ok_pkeq {s : SvmState} {p q : Ptr} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s :=
  (pubkeyEq_ok_iff p q true s s).mpr ⟨by simp [h], rfl⟩

theorem ok_pkne {s : SvmState} {p q : Ptr} (h : readPubkey s p ≠ readPubkey s q) :
    pubkeyEq p q s = .ok false s :=
  (pubkeyEq_ok_iff p q false s s).mpr ⟨by simp [h], rfl⟩

theorem ok_req {s : SvmState} {b : Bool} {e : UInt64} (h : b = true) :
    SolanaM.require b e s = .ok () s := by
  unfold SolanaM.require
  rw [h]
  rfl

theorem ok_add {s : SvmState} {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    checkedAdd64 a b s = .ok (a + b) s := by
  unfold checkedAdd64
  have hGe : decide (a + b ≥ a) = true := by
    simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, u64_add_toNat_noWrap h]
    omega
  change (SolanaM.require (decide (a + b ≥ a)) Err.arithmeticOverflow >>= fun _ => SolanaM.pure (a + b)) s = _
  rw [hGe]
  rfl

theorem ok_sub_add {s : SvmState} {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    checkedSub64 (a + b) a Err.arithmeticOverflow s = .ok b s := by
  unfold checkedSub64
  have hGe : decide (a + b ≥ a) = true := by
    simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, u64_add_toNat_noWrap h]
    omega
  have hSub : a + b - a = b := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap h]
      omega)), u64_add_toNat_noWrap h]
    omega
  change (SolanaM.require (decide (a + b ≥ a)) Err.arithmeticOverflow >>= fun _ => SolanaM.pure (a + b - a)) s = _
  rw [hGe, hSub]
  rfl

theorem step_ok {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s s1 s2 : SvmState} {a : α} {b : β}
    (hm : m s = .ok a s1) (hk : k a s1 = .ok b s2) : (m >>= k) s = .ok b s2 :=
  (bind_ok_iff ..).mpr ⟨a, s1, hm, hk⟩

theorem checkCfg_ok {s : SvmState} {cfg : AccountView} {pid : Ptr}
    (hOwn : accOwner s cfg = readPubkey s pid)
    (hLen : s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size)
    (hMag : s.readU32 (cfg.dataPtr + RewOff.magic) = MAGIC_REWARD) :
    checkRewardCfg cfg pid s = .ok () s := by
  unfold checkRewardCfg
  exact step_ok (ok_pkeq hOwn) (step_ok rfl (step_ok (ok_len hLen)
    (step_ok rfl (step_ok (ok_u32 hMag) rfl))))

theorem checkEp_ok {s : SvmState} {ep cfg : AccountView} {pid : Ptr}
    (hOwn : accOwner s ep = readPubkey s pid)
    (hLen : s.readU64 (ep + ABI.accDataLenOffset) = EpochOff.size)
    (hMag : s.readU32 (ep.dataPtr + EpochOff.magic) = MAGIC_EPOCH)
    (hCfg : readPubkey s (ep.dataPtr + EpochOff.cfg) = accKey s cfg) :
    checkEpochAcc ep cfg pid s = .ok () s := by
  unfold checkEpochAcc
  exact step_ok (ok_pkeq hOwn) (step_ok rfl (step_ok (ok_len hLen)
    (step_ok rfl (step_ok (ok_u32 hMag) (step_ok rfl (step_ok (ok_pkeq hCfg) rfl))))))

theorem ok_log64 (a b c d e : UInt64) (s : SvmState) :
    ∃ t, log64 a b c d e s = .ok () t ∧ t.mem = s.mem :=
  ⟨_, rfl, rfl⟩

theorem bid_handle_ok {s s1 s2 s3 sPost : SvmState}
    {cfg ep rc bd bTok esc tm tp : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount epId newTot : UInt64}
    (H : BidFreshPre s cfg ep rc bd bTok esc tm tp ix progId amount)
    (hSlot : getSlot s = .ok s.slot s1)
    (hEnd1 : s1.readU64 (ep.dataPtr + EpochOff.endSlot) = s.readU64 (ep.dataPtr + EpochOff.endSlot))
    (hEsc1 : accKey s1 esc = readPubkey s1 (cfg.dataPtr + RewOff.targetEscrow))
    (hTm1 : accKey s1 tm = readPubkey s1 (cfg.dataPtr + RewOff.targetMint))
    (hTp1 : accKey s1 tp = readPubkey s1 (cfg.dataPtr + RewOff.targetTokProg))
    (hNe1 : accKey s1 bTok ≠ accKey s1 esc)
    (hAmt1 : s1.readU64 (ix.ptr + 1) = amount)
    (hRcOwn1 : accOwner s1 rc = readPubkey s1 progId)
    (hRcLen1 : s1.readU64 (rc + ABI.accDataLenOffset) = BidOff.size)
    (hRcLam1 : s1.readU64 (rc + ABI.accLamportsOffset) ≠ 0)
    (hEpId1 : s1.readU64 (ep.dataPtr + EpochOff.epochId) = epId)
    (hRcMag1 : s1.readU32 (rc.dataPtr + BidOff.magic) = 0)
    (hRcSig1 : s1.mem (rc + ABI.accIsSignerOffset) ≠ 0)
    (hFresh : (do
        zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
        storeU32 rc.dataPtr BidOff.magic MAGIC_BID
        pubkeyCopy (rc.dataPtr + BidOff.cfg) cfg.keyPtr
        pubkeyCopy (rc.dataPtr + BidOff.epochAcc) ep.keyPtr
        pubkeyCopy (rc.dataPtr + BidOff.bidder) bd.keyPtr
        storeU64 rc.dataPtr BidOff.epochId epId) s1 = .ok () s2)
    (hEsc2 : splBalance s2 esc = splBalance s esc)
    (hDec2 : s2.mem (cfg.dataPtr + RewOff.targetDecimals) = s.mem (cfg.dataPtr + RewOff.targetDecimals))
    (hCpi : tokenTransferChecked tp bTok tm esc bd amount
        (s.mem (cfg.dataPtr + RewOff.targetDecimals)) s2 = .ok () s3)
    (hEsc3 : splBalance s3 esc = splBalance s esc + amount)
    (hTot3 : s3.readU64 (ep.dataPtr + EpochOff.totalBids) = s.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hNewTot : newTot = s.readU64 (ep.dataPtr + EpochOff.totalBids) + amount)
    (hVirt3 : s3.readU64 (ep.dataPtr + EpochOff.virtBids) = s.readU64 (ep.dataPtr + EpochOff.virtBids))
    (hAmt3 : s3.readU64 (rc.dataPtr + BidOff.amount) = 0)
    (hAddVirt : newTot.toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (hLog : log64 EVT_SUBMIT_BID epId amount amount newTot
        ((s3.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot).writeU64 (rc.dataPtr + BidOff.amount) amount) =
        .ok () sPost) :
    RewardModule.dispatch ACC_MEM_LO s = .ok () sPost := by
  have hIx9 : SolanaM.require (decide ((8 : UInt64) ≥ 8) && decide (ix.len ≥ 9))
      Err.invalidInstructionData s = .ok () s := by
    rw [H.ixLen]
    rfl
  have hZeroAdd : checkedAdd64 0 amount s3 = .ok amount s3 := by
    have hZ : (0 : UInt64) + amount = amount := UInt64.zero_add amount
    have hOk := ok_add (s := s3) (a := 0) (b := amount) (by
      have := amount.toNat_lt
      have : (0 : UInt64).toNat = 0 := rfl
      omega)
    rwa [hZ] at hOk
  have hSumTot : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + amount.toNat < 2 ^ 64 := by
    have := H.sumOk
    omega
  have hHandle : handleSubmitBid ACC_MEM_LO s = .ok () sPost := by
    unfold handleSubmitBid
    refine step_ok H.parse (step_ok hIx9 (step_ok H.c1 (step_ok H.c2 (step_ok H.c3
      (step_ok H.c4 (step_ok H.c5 (step_ok H.c6 (step_ok H.c7 ?_))))))))
    refine step_ok (ok_nd (H.ndAll cfg (by simp))) (step_ok (ok_nd (H.ndAll ep (by simp)))
      (step_ok (ok_nd (H.ndAll rc (by simp))) (step_ok (ok_nd (H.ndAll bd (by simp)))
      (step_ok (ok_nd (H.ndAll bTok (by simp))) (step_ok (ok_nd (H.ndAll esc (by simp)))
      (step_ok (ok_nd (H.ndAll tm (by simp))) (step_ok (ok_nd (H.ndAll tp (by simp))) ?_)))))))
    refine step_ok (ok_sig H.sBd) (step_ok rfl (step_ok (ok_wr H.wEp) (step_ok rfl
      (step_ok (ok_wr H.wRc) (step_ok rfl
      (step_ok (checkCfg_ok H.cfgOwn H.cfgLen H.cfgMagic)
      (step_ok (checkEp_ok H.epOwn H.epLen H.epMagic H.epCfg) ?_)))))))
    refine step_ok (ok_u64 rfl)
      (step_ok (ok_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.actPos)))
      (step_ok (ok_pkeq H.epAct) (step_ok rfl (step_ok (ok_u8 H.epUnset) (step_ok rfl
      (step_ok hSlot (step_ok (ok_u64 hEnd1)
      (step_ok (ok_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.slotLt))) ?_))))))))
    refine step_ok (ok_pkeq hEsc1) (step_ok rfl (step_ok (ok_pkeq hTm1) (step_ok rfl
      (step_ok (ok_pkeq hTp1) (step_ok rfl (step_ok (ok_pkne hNe1) (step_ok rfl ?_)))))))
    refine step_ok (ok_u64 hAmt1)
      (step_ok (ok_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.amtPos)))
      (step_ok (ok_pkeq hRcOwn1) (step_ok rfl (step_ok (ok_len hRcLen1) (step_ok rfl
      (step_ok (ok_u64 rfl) (step_ok (ok_req (bne_iff_ne.mpr hRcLam1))
      (step_ok (ok_u64 hEpId1) (step_ok (ok_u32 hRcMag1) ?_)))))))))
    have hTail : (do
        let preBal ← loadU64 esc.dataPtr 64
        let tDec ← loadU8 cfg.dataPtr RewOff.targetDecimals
        tokenTransferChecked tp bTok tm esc bd amount tDec
        let postBal ← loadU64 esc.dataPtr 64
        let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
        SolanaM.require (received > 0) PErr.invalidParams
        let newTotBids ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.totalBids) received
        let virtBids ← loadU64 ep.dataPtr EpochOff.virtBids
        let _ ← checkedAdd64 newTotBids virtBids
        let newRecAmt ← checkedAdd64 (← loadU64 rc.dataPtr BidOff.amount) received
        storeU64 ep.dataPtr EpochOff.totalBids newTotBids
        storeU64 rc.dataPtr BidOff.amount newRecAmt
        log64 EVT_SUBMIT_BID epId received newRecAmt newTotBids) s2 = .ok () sPost := by
      refine step_ok (ok_u64 hEsc2) (step_ok (ok_u8 hDec2) (step_ok hCpi
        (step_ok (ok_u64 hEsc3) (step_ok (ok_sub_add H.balOk)
        (step_ok (ok_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.amtPos))) ?_)))))
      subst hNewTot
      exact step_ok (ok_u64 hTot3) (step_ok (ok_add hSumTot) (step_ok (ok_u64 hVirt3)
        (step_ok (ok_add hAddVirt) (step_ok (ok_u64 hAmt3) (step_ok hZeroAdd
        (step_ok rfl (step_ok rfl hLog)))))))
    have hThen : (do
        SolanaM.require (← rc.isSigner) Err.missingRequiredSignature
        zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
        storeU32 rc.dataPtr BidOff.magic MAGIC_BID
        pubkeyCopy (rc.dataPtr + BidOff.cfg) cfg.keyPtr
        pubkeyCopy (rc.dataPtr + BidOff.epochAcc) ep.keyPtr
        pubkeyCopy (rc.dataPtr + BidOff.bidder) bd.keyPtr
        storeU64 rc.dataPtr BidOff.epochId epId) s1 = .ok () s2 :=
      step_ok (ok_sig hRcSig1) (step_ok rfl hFresh)
    simpa only [beq_self_eq_true, ↓reduceIte, bind_assoc] using step_ok hThen hTail
  unfold RewardModule.dispatch
  refine step_ok H.parse ?_
  dsimp only
  rw [H.ixLen]
  exact step_ok rfl (step_ok (ok_u8 H.ixOp) hHandle)

end Percolator.Verify.AbstractRewardOpenWitnessBidDisp

#print axioms Percolator.Verify.AbstractRewardOpenWitnessBidDisp.bid_handle_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessBidDisp."