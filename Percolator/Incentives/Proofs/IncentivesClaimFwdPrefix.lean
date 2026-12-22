import Percolator.Incentives.Proofs.IncentivesClaimOp3
import LeanSVM.Verify.TxForward

/-!
# Percolator.Incentives.Proofs.IncentivesClaimFwdPrefix

Universal forward walk of `claimPrefix` (`claimPrefix_forward`) and post-prefix
serialized-input validity (`op3_prep_valid_gen`), factored out to keep proof leaves `< 750L`.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.SignedMint LeanSVM.Verify.TokenCpiBridge
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.TxForward
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private theorem fwd_checkRec_ok {a pidPtr : Ptr} {sz : UInt64} {mag : UInt32} {s : SvmState}
    (hNd : s.mem a = ABI.nonDupMarker)
    (hOwn : readPubkey s (AccountView.ownerPtr a) = readPubkey s pidPtr)
    (hSz : s.readU64 (a + ABI.accDataLenOffset) = sz)
    (hMag : s.readU32 (AccountView.dataPtr a + 0) = mag) :
    checkRec a pidPtr sz mag s = .ok () s := by
  unfold checkRec AccountView.requireNonDup AccountView.ownerPtr AccountView.dataLen
    AccountView.dataPtr
  simp only [bind_assoc]
  have h1 : rawLoadU8 a s = .ok (s.mem a) s := rfl
  have h2 : pubkeyEq (a + ABI.accOwnerOffset) pidPtr s = .ok true s :=
    (fwd_pubkeyEq_true (AccountView.ownerPtr a) pidPtr s hOwn).run
  have h3 : rawLoadU64 (a + ABI.accDataLenOffset) s = .ok sz s := by
    change SvmStep.ok (s.readU64 (a + ABI.accDataLenOffset)) s = .ok sz s
    rw [hSz]
  have h4 : loadU32 (a + ABI.accDataOffset) 0 s = .ok mag s := by
    change SvmStep.ok (s.readU32 (a + ABI.accDataOffset + 0)) s = .ok mag s
    exact congrArg (fun v => SvmStep.ok v s) hMag
  rw [bind_ok h1, bind_ok (require_succeeds _ _ _ (by simp [hNd])),
    bind_ok h2, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok h3, bind_ok (require_succeeds _ _ _ (by simp)),
    bind_ok h4, require_succeeds _ _ _ (by simp)]

private theorem fwd_requireNonDup_ok {a : Ptr} {err : UInt64} {s : SvmState}
    (hNd : s.mem a = ABI.nonDupMarker) :
    AccountView.requireNonDup a err s = .ok () s := by
  unfold AccountView.requireNonDup
  have h1 : rawLoadU8 a s = .ok (s.mem a) s := rfl
  rw [bind_ok h1, require_succeeds _ _ _ (by simp [hNd])]

private theorem cfg_get_pdaBump (p : Ptr) (s : SvmState) :
    IncentiveConfig.get_pdaBump p s = .ok (IncentiveConfig.read s p).pdaBump s := rfl

private theorem fwd_requireKey_ok {p q : Ptr} {err : UInt64} {s : SvmState}
    (h : readPubkey s p = readPubkey s q) :
    (pubkeyEq p q >>= fun b => SolanaM.require b err) s = .ok () s := by
  rw [bind_ok (fwd_pubkeyEq_true p q s h).run, require_succeeds _ _ _ rfl]

theorem claimPrefix_forward {c : Chain} {pid : Pubkey}
    {cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      sg ix pid)
    (hCfgOwn : (c.acctOrEmpty cfg.key).owner = pid)
    (hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208)
    (hCfgMag : (cfgOf c cfg.key).magic = INC_CFG_MAGIC)
    (hPoolOwn : (c.acctOrEmpty pool.key).owner = pid)
    (hPoolSz : (c.acctOrEmpty pool.key).data.size = 104)
    (hPoolMag : (poolOf c pool.key).magic = INC_POOL_MAGIC)
    (hPoolWr : metaIsWritable
      (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      pool.key = true)
    (hChkOwn : (c.acctOrEmpty chk.key).owner = pid)
    (hChkSz : (c.acctOrEmpty chk.key).data.size = 160)
    (hChkMag : (chkOf c chk.key).magic = INC_CHK_MAGIC)
    (hChkWr : metaIsWritable
      (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      chk.key = true)
    (hOwnSg : owner.key ∈ sg)
    (hTokKey : tokProg.key = splTokenProgId)
    (hPoolCfg : (poolOf c pool.key).cfg = cfg.key)
    (hPoolTgt : (poolOf c pool.key).target = (chkOf c chk.key).target)
    (hChkCfg : (chkOf c chk.key).cfg = cfg.key)
    (hChkOwnK : (chkOf c chk.key).owner = owner.key)
    (hCfgMint : (cfgOf c cfg.key).mint = mint.key)
    (hMulNoOv : (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat < 2 ^ 64)
    (hOpenNoOv : (cfgOf c cfg.key).genesisSlot.toNat +
      (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat +
      (cfgOf c cfg.key).epochLenSlots.toNat +
      (cfgOf c cfg.key).epochLenSlots.toNat / 2 < 2 ^ 64)
    (hDue : incClaimOpenSlot (cfgOf c cfg.key).genesisSlot.toNat
      (cfgOf c cfg.key).epochLenSlots.toNat (poolOf c pool.key).epoch.toNat ≤ c.slot.toNat)
    (hLastEp : (chkOf c chk.key).lastEpoch = (poolOf c pool.key).epoch)
    (hNotClm : (chkOf c chk.key).hasClaimed = 0)
    (hScorePos : 0 < (chkOf c chk.key).epochScore.toNat)
    (hTotPos : 0 < (poolOf c pool.key).totalScore.toNat)
    (hCapPos : 0 < (poolOf c pool.key).epochMintCap.toNat)
    (hCapTerm : (poolOf c pool.key).epochMintCap.toNat ≤ (cfgOf c cfg.key).terminalEpochMint.toNat)
    (hPayFit : (chkOf c chk.key).epochScore.toNat * (poolOf c pool.key).epochMintCap.toNat /
      (poolOf c pool.key).totalScore.toNat < 2 ^ 64)
    (hMintedLe : (poolOf c pool.key).totalMinted.toNat +
      (chkOf c chk.key).epochScore.toNat * (poolOf c pool.key).epochMintCap.toNat /
        (poolOf c pool.key).totalScore.toNat ≤ (poolOf c pool.key).epochMintCap.toNat) :
    ∃ payU mid,
      claimPrefix ACC_MEM_LO
        (serializeTx c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
          sg ix pid) =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c
            (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 7,
          accPtr ACC_MEM_LO (txAccSpecs c
            (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 4,
          accPtr ACC_MEM_LO (txAccSpecs c
            (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 5,
          accPtr ACC_MEM_LO (txAccSpecs c
            (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 6,
          payU,
          AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 0),
          (cfgOf c cfg.key).pdaBump) mid ∧
      payU.toNat =
        (chkOf c chk.key).epochScore.toNat * (poolOf c pool.key).epochMintCap.toNat /
          (poolOf c pool.key).totalScore.toNat := by
  let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
  let s0 := serializeTx c ms sg ix pid
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hp := hv.parseIxOnly_valid
  rw [txAccSpecs_length] at hp
  have hLen8 : 8 ≤ ms.length := by simp [ms]
  have hLen8' : 8 ≤ (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest).length :=
    hLen8
  have hNGe8 : decide (UInt64.ofNat ms.length >= 8) = true := by
    have hLt : ms.length < 2 ^ 64 := by
      have h := hv.lenLt64
      rw [txAccSpecs_length] at h
      exact h
    have hToNat : (UInt64.ofNat ms.length).toNat = ms.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    have h8N : (8 : UInt64).toNat = 8 := rfl
    exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      rw [hToNat, h8N]
      exact hLen8))
  have hCur (j : Nat) (hj : j < 7) :
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) s0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1)) s0 :=
    hv.nextCursor_at (k := j) (by
      rw [txAccSpecs_length]
      omega)
  have hInfo (j : Nat) (hj : j < 8) :=
    serializeTx_slot_info c ms sg ix pid S.bounds (j := j) (by omega)
      (nonDup_of_local S (j := j) (by omega))
  have hPidEq : readPubkey s0
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) = pid :=
    serializeTx_progId_eq c ms sg ix pid S.bounds
  have hCfgPre : IncentiveConfig.read s0
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
    ((bytesMatch_pre S (j := 0) (by omega)).cfg hCfgSz).symm
  have hPoolPre : EpochPool.read s0
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = poolOf c pool.key :=
    ((bytesMatch_pre S (j := 1) (by omega)).pool hPoolSz).symm
  have hChkPre : ReceiptCheckpoint.read s0
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = chkOf c chk.key :=
    ((bytesMatch_pre S (j := 2) (by omega)).chk hChkSz).symm
  have hRec0 : checkRec (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
      IncentiveConfig.size INC_CFG_MAGIC s0 = .ok () s0 :=
    fwd_checkRec_ok (hInfo 0 (by decide)).2.2.1
      ((hInfo 0 (by decide)).2.2.2.2.1.trans (hCfgOwn.trans hPidEq.symm))
      ((hInfo 0 (by decide)).2.2.2.2.2.2.1.trans (by
        dsimp only [ms, List.getElem_cons_zero]
        rw [hCfgSz]
        rfl))
      (by
        change (IncentiveConfig.read s0
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))).magic = _
        rw [hCfgPre]
        exact hCfgMag)
  have hRec1 : checkRec (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
      EpochPool.size INC_POOL_MAGIC s0 = .ok () s0 :=
    fwd_checkRec_ok (hInfo 1 (by decide)).2.2.1
      ((hInfo 1 (by decide)).2.2.2.2.1.trans (hPoolOwn.trans hPidEq.symm))
      ((hInfo 1 (by decide)).2.2.2.2.2.2.1.trans (by
        dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hPoolSz]
        rfl))
      (by
        change (EpochPool.read s0
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))).magic = _
        rw [hPoolPre]
        exact hPoolMag)
  have hRec2 : checkRec (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
      ReceiptCheckpoint.size INC_CHK_MAGIC s0 = .ok () s0 :=
    fwd_checkRec_ok (hInfo 2 (by decide)).2.2.1
      ((hInfo 2 (by decide)).2.2.2.2.1.trans (hChkOwn.trans hPidEq.symm))
      ((hInfo 2 (by decide)).2.2.2.2.2.2.1.trans (by
        dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hChkSz]
        rfl))
      (by
        change (ReceiptCheckpoint.read s0
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))).magic = _
        rw [hChkPre]
        exact hChkMag)
  have hSg3 : AccountView.isSigner (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) s0 = .ok true s0 := by
    have hNe := (hInfo 3 (by decide)).2.2.2.2.2.2.2.1.mpr hOwnSg
    unfold AccountView.isSigner
    have hL : rawLoadU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3 + ABI.accIsSignerOffset) s0 =
        .ok (s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3 + ABI.accIsSignerOffset)) s0 := rfl
    rw [bind_ok hL]
    exact congrArg (fun b => SvmStep.ok b s0) (bne_iff_ne.mpr hNe)
  have hWr1 : AccountView.isWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) s0 = .ok true s0 := by
    have hNe := (hInfo 1 (by decide)).2.2.2.2.2.2.2.2.1.mpr hPoolWr
    unfold AccountView.isWritable
    have hL : rawLoadU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accIsWritableOffset) s0 =
        .ok (s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accIsWritableOffset)) s0 := rfl
    rw [bind_ok hL]
    exact congrArg (fun b => SvmStep.ok b s0) (bne_iff_ne.mpr hNe)
  have hWr2 : AccountView.isWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) s0 = .ok true s0 := by
    have hNe := (hInfo 2 (by decide)).2.2.2.2.2.2.2.2.1.mpr hChkWr
    unfold AccountView.isWritable
    have hL : rawLoadU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2 + ABI.accIsWritableOffset) s0 =
        .ok (s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2 + ABI.accIsWritableOffset)) s0 := rfl
    rw [bind_ok hL]
    exact congrArg (fun b => SvmStep.ok b s0) (bne_iff_ne.mpr hNe)
  have hTok : CPI.checkTokenProg (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 7) s0 = .ok () s0 :=
    (fwd_checkTokenProg _ s0 ((hInfo 7 (by decide)).2.2.2.1.trans hTokKey)).run
  have hReqPCfg : EpochPool.require_cfg
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))
      IErr.cfgMismatch s0 = .ok () s0 :=
    fwd_requireKey_ok (by
      change (EpochPool.read s0 _).cfg = _
      rw [hPoolPre, (hInfo 0 (by decide)).2.2.2.1]
      exact hPoolCfg)
  have hReqPTgt : EpochPool.require_target
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) +
        ReceiptCheckpoint.targetOff)
      IErr.cfgMismatch s0 = .ok () s0 :=
    fwd_requireKey_ok (by
      change (EpochPool.read s0 _).target = (ReceiptCheckpoint.read s0 _).target
      rw [hPoolPre, hChkPre]
      exact hPoolTgt)
  have hReqKCfg : ReceiptCheckpoint.require_cfg
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))
      IErr.cfgMismatch s0 = .ok () s0 :=
    fwd_requireKey_ok (by
      change (ReceiptCheckpoint.read s0 _).cfg = _
      rw [hChkPre, (hInfo 0 (by decide)).2.2.2.1]
      exact hChkCfg)
  have hReqKOwn : ReceiptCheckpoint.require_owner
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3))
      IErr.notOwner s0 = .ok () s0 :=
    fwd_requireKey_ok (by
      change (ReceiptCheckpoint.read s0 _).owner = _
      rw [hChkPre, (hInfo 3 (by decide)).2.2.2.1]
      exact hChkOwnK)
  have hReqMint : IncentiveConfig.require_mint
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4))
      IErr.authMismatch s0 = .ok () s0 :=
    fwd_requireKey_ok (by
      change (IncentiveConfig.read s0 _).mint = _
      rw [hCfgPre, (hInfo 4 (by decide)).2.2.2.1]
      exact hCfgMint)
  have hRoom41 : StackRoom s0 41 :=
    ⟨by
      change 41 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  have hAlign : s0.stackSp.toNat % 8 = 0 := by
    change STACK_MEM_HI.toNat % 8 = 0
    decide
  obtain ⟨slotR, s1, hClkExec, hSlotEq, hSp1⟩ := fwd_getClockSlot s0 hRoom41 hAlign
  have hSlotC : slotR = c.slot := hSlotEq
  have hMulOk : checkedMul64 (poolOf c pool.key).epoch (cfgOf c cfg.key).epochLenSlots s1 =
      .ok ((poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots) s1 :=
    (fwd_checkedMul64 _ _ s1 hMulNoOv).run
  have hMulNat : ((poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots).toNat =
      (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat :=
    MathAuto.toNat_mul_eq hMulNoOv
  have hAdd1Ok : checkedAdd64 (cfgOf c cfg.key).genesisSlot
      ((poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots) s1 =
      .ok ((cfgOf c cfg.key).genesisSlot +
        (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots) s1 :=
    (fwd_checkedAdd64 _ _ s1 (by omega)).run
  have hEpStartNat : ((cfgOf c cfg.key).genesisSlot +
      (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots).toNat =
      (cfgOf c cfg.key).genesisSlot.toNat +
      (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat := by
    rw [MathAuto.toNat_add_eq (by omega), hMulNat]
  have hAdd2Ok : checkedAdd64 ((cfgOf c cfg.key).genesisSlot +
      (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots)
      (cfgOf c cfg.key).epochLenSlots s1 =
      .ok ((cfgOf c cfg.key).genesisSlot +
        (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots +
        (cfgOf c cfg.key).epochLenSlots) s1 :=
    (fwd_checkedAdd64 _ _ s1 (by omega)).run
  have hEpEndNat : ((cfgOf c cfg.key).genesisSlot +
      (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots +
      (cfgOf c cfg.key).epochLenSlots).toNat =
      (cfgOf c cfg.key).genesisSlot.toNat +
      (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat +
      (cfgOf c cfg.key).epochLenSlots.toNat := by
    rw [MathAuto.toNat_add_eq (by omega), hEpStartNat]
  have hGraceNat : (submitGraceSlots (cfgOf c cfg.key).epochLenSlots).toNat =
      (cfgOf c cfg.key).epochLenSlots.toNat / 2 := by
    unfold submitGraceSlots
    rw [UInt64.toNat_shiftRight]
    have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
    rw [h1]
    simp [Nat.shiftRight_eq_div_pow]
  have hAdd3Ok : checkedAdd64 ((cfgOf c cfg.key).genesisSlot +
      (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots +
      (cfgOf c cfg.key).epochLenSlots)
      (submitGraceSlots (cfgOf c cfg.key).epochLenSlots) s1 =
      .ok ((cfgOf c cfg.key).genesisSlot +
        (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots +
        (cfgOf c cfg.key).epochLenSlots +
        submitGraceSlots (cfgOf c cfg.key).epochLenSlots) s1 :=
    (fwd_checkedAdd64 _ _ s1 (by omega)).run
  have hOpenNat : ((cfgOf c cfg.key).genesisSlot +
      (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots +
      (cfgOf c cfg.key).epochLenSlots +
      submitGraceSlots (cfgOf c cfg.key).epochLenSlots).toNat =
      incClaimOpenSlot (cfgOf c cfg.key).genesisSlot.toNat
        (cfgOf c cfg.key).epochLenSlots.toNat (poolOf c pool.key).epoch.toNat := by
    unfold incClaimOpenSlot
    rw [MathAuto.toNat_add_eq (by omega), hEpEndNat, hGraceNat]
  have hRoom8 : StackRoom s1 8 := by
    unfold StackRoom
    rw [hSp1]
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSpS0 : s0.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hHi : 100 ≤ STACK_MEM_HI.toNat := by decide
    have hSub : (s0.stackSp - 40).toNat = s0.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have hTotNe0 : (poolOf c pool.key).totalScore ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    change _ = 0 at h0
    omega
  obtain ⟨payU, s2, hMdExec, hPayVal, _⟩ := fwd_mulDiv64 (chkOf c chk.key).epochScore
    (poolOf c pool.key).epochMintCap (poolOf c pool.key).totalScore s1 hTotNe0 hPayFit hRoom8
  have hPayNat : payU.toNat =
      (chkOf c chk.key).epochScore.toNat * (poolOf c pool.key).epochMintCap.toNat /
        (poolOf c pool.key).totalScore.toNat := hPayVal
  have hMintAddOk : checkedAdd64 (poolOf c pool.key).totalMinted payU s2 =
      .ok ((poolOf c pool.key).totalMinted + payU) s2 :=
    (fwd_checkedAdd64 (poolOf c pool.key).totalMinted payU s2 (by
      have hCapLt := (poolOf c pool.key).epochMintCap.toNat_lt
      omega)).run
  have hNewMintLe : decide ((poolOf c pool.key).totalMinted + payU ≤
      (poolOf c pool.key).epochMintCap) = true := by
    have hCapLt := (poolOf c pool.key).epochMintCap.toNat_lt
    exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      rw [MathAuto.toNat_add_eq (by omega), hPayNat]
      exact hMintedLe))
  let s3 := s2.writeU8
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2) +
      ReceiptCheckpoint.hasClaimedOff) 1
  let s4 := s3.writeU64
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) +
      EpochPool.totalMintedOff) ((poolOf c pool.key).totalMinted + payU)
  refine ⟨payU, s4, ?_, hPayNat⟩
  unfold claimPrefix claimOpenSlot
  simp only [bind_assoc]
  rw [bind_ok hp]
  dsimp only
  rw [bind_ok (require_succeeds _ _ _ hNGe8),
    bind_ok (hCur 0 (by decide)), bind_ok (hCur 1 (by decide)), bind_ok (hCur 2 (by decide)),
    bind_ok (hCur 3 (by decide)), bind_ok (hCur 4 (by decide)), bind_ok (hCur 5 (by decide)),
    bind_ok (hCur 6 (by decide)), bind_ok hRec0, bind_ok hRec1, bind_ok hRec2,
    bind_ok (fwd_requireNonDup_ok (hInfo 3 (by decide)).2.2.1),
    bind_ok (fwd_requireNonDup_ok (hInfo 4 (by decide)).2.2.1),
    bind_ok (fwd_requireNonDup_ok (hInfo 5 (by decide)).2.2.1),
    bind_ok (fwd_requireNonDup_ok (hInfo 6 (by decide)).2.2.1),
    bind_ok (fwd_requireNonDup_ok (hInfo 7 (by decide)).2.2.1),
    bind_ok hSg3, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hWr1, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hWr2, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hTok,
    bind_ok hReqPCfg, bind_ok hReqPTgt, bind_ok hReqKCfg, bind_ok hReqKOwn, bind_ok hReqMint]
  let p0 := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
  let p1 := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)
  let p2 := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
  have hG1 : EpochPool.get_epoch p1 s0 = .ok (poolOf c pool.key).epoch s0 := by
    change SvmStep.ok (EpochPool.read s0 p1).epoch s0 = _
    rw [hPoolPre]
  have hG2 : EpochPool.get_epochMintCap p1 s0 = .ok (poolOf c pool.key).epochMintCap s0 := by
    change SvmStep.ok (EpochPool.read s0 p1).epochMintCap s0 = _
    rw [hPoolPre]
  have hG3 : EpochPool.get_totalScore p1 s0 = .ok (poolOf c pool.key).totalScore s0 := by
    change SvmStep.ok (EpochPool.read s0 p1).totalScore s0 = _
    rw [hPoolPre]
  have hG4 : EpochPool.get_totalMinted p1 s0 = .ok (poolOf c pool.key).totalMinted s0 := by
    change SvmStep.ok (EpochPool.read s0 p1).totalMinted s0 = _
    rw [hPoolPre]
  have hG5 : ReceiptCheckpoint.get_lastEpoch p2 s0 = .ok (chkOf c chk.key).lastEpoch s0 := by
    change SvmStep.ok (ReceiptCheckpoint.read s0 p2).lastEpoch s0 = _
    rw [hChkPre]
  have hG6 : ReceiptCheckpoint.get_hasClaimed p2 s0 = .ok (chkOf c chk.key).hasClaimed s0 := by
    change SvmStep.ok (ReceiptCheckpoint.read s0 p2).hasClaimed s0 = _
    rw [hChkPre]
  have hG7 : ReceiptCheckpoint.get_epochScore p2 s0 = .ok (chkOf c chk.key).epochScore s0 := by
    change SvmStep.ok (ReceiptCheckpoint.read s0 p2).epochScore s0 = _
    rw [hChkPre]
  have hG8 : IncentiveConfig.get_epochLenSlots p0 s0 = .ok (cfgOf c cfg.key).epochLenSlots s0 := by
    change SvmStep.ok (IncentiveConfig.read s0 p0).epochLenSlots s0 = _
    rw [hCfgPre]
  have hG9 : IncentiveConfig.get_genesisSlot p0 s0 = .ok (cfgOf c cfg.key).genesisSlot s0 := by
    change SvmStep.ok (IncentiveConfig.read s0 p0).genesisSlot s0 = _
    rw [hCfgPre]
  have hG10 : IncentiveConfig.get_terminalEpochMint p0 s0 =
      .ok (cfgOf c cfg.key).terminalEpochMint s0 := by
    change SvmStep.ok (IncentiveConfig.read s0 p0).terminalEpochMint s0 = _
    rw [hCfgPre]
  have hG11 : IncentiveConfig.get_pdaBump p0 s0 = .ok (cfgOf c cfg.key).pdaBump s0 := by
    rw [cfg_get_pdaBump, hCfgPre]
  rw [bind_ok hG1, bind_ok hG2, bind_ok hG3, bind_ok hG4, bind_ok hG5, bind_ok hG6,
    bind_ok hG7, bind_ok hG8, bind_ok hG9, bind_ok hG10, bind_ok hG11,
    bind_ok hClkExec.run, bind_ok hMulOk, bind_ok hAdd1Ok, bind_ok hAdd2Ok, bind_ok hAdd3Ok]
  rw [pure_bind]
  dsimp only
  have hDueB : decide (slotR ≥
      (cfgOf c cfg.key).genesisSlot + (poolOf c pool.key).epoch * (cfgOf c cfg.key).epochLenSlots +
        (cfgOf c cfg.key).epochLenSlots +
        submitGraceSlots (cfgOf c cfg.key).epochLenSlots) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      rw [hSlotC, hOpenNat]
      exact hDue))
  have hEpB : ((chkOf c chk.key).lastEpoch == (poolOf c pool.key).epoch &&
      (chkOf c chk.key).hasClaimed == 0) = true := by
    simp [hLastEp, hNotClm]
  have hPosB : (decide ((chkOf c chk.key).epochScore > 0) &&
      decide ((poolOf c pool.key).totalScore > 0) &&
      decide ((poolOf c pool.key).epochMintCap > 0)) = true := by
    have h1 : decide ((chkOf c chk.key).epochScore > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hScorePos)
    have h2 : decide ((poolOf c pool.key).totalScore > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hTotPos)
    have h3 : decide ((poolOf c pool.key).epochMintCap > 0) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hCapPos)
    simp [h1, h2, h3]
  have hCapTermB : decide ((poolOf c pool.key).epochMintCap ≤
      (cfgOf c cfg.key).terminalEpochMint) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr hCapTerm)
  rw [bind_ok (require_succeeds _ _ _ hDueB), bind_ok (require_succeeds _ _ _ hEpB),
    bind_ok (require_succeeds _ _ _ hPosB), bind_ok (require_succeeds _ _ _ hCapTermB),
    bind_ok hMdExec.run, bind_ok hMintAddOk, bind_ok (require_succeeds _ _ _ hNewMintLe)]
  have hSetK : ReceiptCheckpoint.set_hasClaimed
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) 1 s2 = .ok () s3 := rfl
  have hSetP : EpochPool.set_totalMinted
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
      ((poolOf c pool.key).totalMinted + payU) s3 = .ok () s4 := rfl
  rw [bind_ok hSetK, bind_ok hSetP]
  rfl

theorem op3_prep_valid_gen {c : Chain} {pid : Pubkey}
    {cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid sPrep : SvmState}
    (S : LocalTxSetup c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      sg ix pid)
    (hMidWrites : WritesOnly (serializeTx c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix pid) mid
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 2),
        ReceiptCheckpoint.size),
       (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 1),
        EpochPool.size)])
    (hPrepAbove : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = mid.mem x) :
    ValidSerializedInput sPrep ACC_MEM_LO
      (txAccSpecs c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg)
      (UInt64.ofNat ix.size) := by
  let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
  let s0 := serializeTx c ms sg ix pid
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hdp1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat + 88 :=
    dataPtr_toNat_eq pid S.bounds (j := 1) (by simp) (nonDup_of_local S (j := 1) (by simp))
  have hdp2 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2).toNat + 88 :=
    dataPtr_toNat_eq pid S.bounds (j := 2) (by simp) (nonDup_of_local S (j := 2) (by simp))
  have hI1 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
    (nonDup_of_local S (j := 1) (by simp))
  have hI2 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
    (nonDup_of_local S (j := 2) (by simp))
  have hI1a := hI1.1
  have hI1b := hI1.2.1
  have hI2a := hI2.1
  have hI2b := hI2.2.1
  have hMemEq : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) EpochPool.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
          ReceiptCheckpoint.size x →
      sPrep.mem x = s0.mem x := fun x hx h1 h2 =>
    (hPrepAbove x hx).trans (hMidWrites x (by omega) fun w hw hIn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h2 hIn
      · exact h1 hIn)
  have hR64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      spansDisjoint p 8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
        EpochPool.size →
      spansDisjoint p 8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
        ReceiptCheckpoint.size →
      sPrep.readU64 p = s0.readU64 p := fun p hp hNW hd1 hd2 =>
    readU64_eq_of_memEqRange hNW fun x hx => by
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact hMemEq x (by omega)
        (fun hIn => by
          unfold spansDisjoint at hd1
          unfold inSpan at hIn
          omega)
        (fun hIn => by
          unfold spansDisjoint at hd2
          unfold inSpan at hIn
          omega)
  have hPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      spansDisjoint p 32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
        EpochPool.size →
      spansDisjoint p 32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
        ReceiptCheckpoint.size →
      readPubkey sPrep p = readPubkey s0 p := fun p hp hNW hd1 hd2 =>
    readPubkey_eq_of_memEqRange hNW fun x hx => by
      unfold inSpan at hx
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact hMemEq x (by omega)
        (fun hIn => by
          unfold spansDisjoint at hd1
          unfold inSpan at hIn
          omega)
        (fun hIn => by
          unfold spansDisjoint at hd2
          unfold inSpan at hIn
          omega)
  have hNoWrap := hv.noWrap
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := hv.accPtr_toNat (Nat.le_refl _)
  have hSlotEnd (j : Nat) (hj : j < ms.length) :
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
        (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat := by
    have hj' : j < (txAccSpecs c ms sg).length := txAccSpecs_length c ms sg ▸ hj
    have hnd := nonDup_of_local S hj
    have hndS : ((txAccSpecs c ms sg)[j]'hj').isDup = false := hnd
    have hStr := hv.slotsValid j hj'
    unfold ValidAccSlot at hStr
    rw [hndS] at hStr
    simp only [Bool.false_eq_true, ↓reduceIte] at hStr
    have hSB := accStride_bounds ((txAccSpecs c ms sg)[j]'hj').dataLen hStr.2.2.2.2.2.2.2.2
    have hSEq : ((txAccSpecs c ms sg)[j]'hj').stride =
        (((txAccSpecs c ms sg)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride
      simp [hndS]
    rw [← hSEq] at hSB
    have hTot := accOffsetNat_add_stride_le_total hj'
    have hAcc := hv.accPtr_toNat (Nat.le_of_lt hj')
    have hDl : ((txAccSpecs c ms sg)[j]'hj').dataLen.toNat =
        (c.acctOrEmpty (ms[j]'hj).key).data.size := by
      have hF := txAccSpecs_nonDup_fields c ms sg hj hnd
      have hSz := S.bounds.2.1 (ms[j]'hj) (List.getElem_mem hj)
      rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  have h104 : EpochPool.size.toNat = 104 := rfl
  have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hEnd1 := hSlotEnd 1 (by simp [ms])
  have hEnd2 := hSlotEnd 2 (by simp [ms])
  have hAcc1Ge : ACC_MEM_LO.toNat + 8 ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat := by
    have h := hv.accPtr_toNat (k := 1) (by
      rw [txAccSpecs_length]
      simp [ms])
    omega
  have hAcc2Ge : ACC_MEM_LO.toNat + 8 ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2).toNat := by
    have h := hv.accPtr_toNat (k := 2) (by
      rw [txAccSpecs_length]
      simp [ms])
    omega
  refine ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64,
    (hR64 ACC_MEM_LO (Nat.le_refl _) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))).trans hv.numAccsEq,
    fun k hk => ?_,
    (hR64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))).trans hv.ixLenEq⟩
  have hkM : k < ms.length := txAccSpecs_length c ms sg ▸ hk
  have hnd := nonDup_of_local S hkM
  have hndS : ((txAccSpecs c ms sg)[k]'hk).isDup = false := hnd
  have hs := hv.slotsValid k hk
  unfold ValidAccSlot at hs ⊢
  rw [hndS] at hs ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
  have hIk := serializeTx_slot_info c ms sg ix pid S.bounds hkM hnd
  have h1 := hIk.1
  have h2 := hIk.2.1
  have hHdrDis (off : UInt64) (offN len : Nat) (hoff : off.toNat = offN) (hle : offN + len ≤ 88) :
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + offN ∧
      spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) (UInt64.ofNat len)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) EpochPool.size ∧
      spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) (UInt64.ofNat len)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) ReceiptCheckpoint.size := by
    have hP : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + offN := by
      rw [MathAuto.toNat_add_eq (by omega), hoff]
    have hLenN : (UInt64.ofNat len).toNat = len := Nat.mod_eq_of_lt (by omega)
    refine ⟨hP, ?_, ?_⟩
    · unfold spansDisjoint
      by_cases hEq : k = 1
      · subst hEq
        exact Or.inl (by omega)
      · have hDisj :
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat + 88 +
                (c.acctOrEmpty (ms[1]'(by simp [ms])).key).data.size +
                ABI.maxPermittedDataIncrease.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat ∨
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + 88 +
                (c.acctOrEmpty (ms[k]'hkM).key).data.size +
                ABI.maxPermittedDataIncrease.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1).toNat :=
          slot_disjoint_ne S (i := 1) (j := k) (by simp) hkM (Ne.symm hEq)
        rcases hDisj with hlt | hgt
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
    · unfold spansDisjoint
      by_cases hEq : k = 2
      · subst hEq
        exact Or.inl (by omega)
      · have hDisj :
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2).toNat + 88 +
                (c.acctOrEmpty (ms[2]'(by simp [ms])).key).data.size +
                ABI.maxPermittedDataIncrease.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat ∨
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + 88 +
                (c.acctOrEmpty (ms[k]'hkM).key).data.size +
                ABI.maxPermittedDataIncrease.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2).toNat :=
          slot_disjoint_ne S (i := 2) (j := k) (by simp) hkM (Ne.symm hEq)
        rcases hDisj with hlt | hgt
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
  have hByte (off : UInt64) (offN : Nat) (hoff : off.toNat = offN) (hle : offN + 1 ≤ 88) :
      sPrep.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) =
        s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) := by
    obtain ⟨hP, hd1, hd2⟩ := hHdrDis off offN 1 hoff hle
    have h1N : (UInt64.ofNat 1).toNat = 1 := rfl
    exact hMemEq _ (by omega)
      (fun hIn => by
        unfold spansDisjoint at hd1
        unfold inSpan at hIn
        omega)
      (fun hIn => by
        unfold spansDisjoint at hd2
        unfold inSpan at hIn
        omega)
  have hP8 := hHdrDis ABI.accKeyOffset 8 32 rfl (by decide)
  have hP40 := hHdrDis ABI.accOwnerOffset 40 32 rfl (by decide)
  have hP72 := hHdrDis ABI.accLamportsOffset 72 8 rfl (by decide)
  have hP80 := hHdrDis ABI.accDataLenOffset 80 8 rfl (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.2.2.2.2.2.2.2.2⟩
  · have hb0 : sPrep.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) =
        s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) := by
      simpa [u64_add_0] using hByte 0 0 rfl (by decide)
    exact hb0.trans hs.1
  · exact (hByte ABI.accIsSignerOffset 1 rfl (by decide)).trans hs.2.1
  · exact (hByte ABI.accIsWritableOffset 2 rfl (by decide)).trans hs.2.2.1
  · exact (hByte ABI.accIsExecutableOffset 3 rfl (by decide)).trans hs.2.2.2.1
  · exact (hPk _ (by omega) (by omega) hP8.2.1 hP8.2.2).trans hs.2.2.2.2.1
  · exact (hPk _ (by omega) (by omega) hP40.2.1 hP40.2.2).trans hs.2.2.2.2.2.1
  · exact (hR64 _ (by omega) (by omega) hP72.2.1 hP72.2.2).trans hs.2.2.2.2.2.2.1
  · exact (hR64 _ (by omega) (by omega) hP80.2.1 hP80.2.2).trans hs.2.2.2.2.2.2.2.1

end Percolator.Incentives.Proofs
