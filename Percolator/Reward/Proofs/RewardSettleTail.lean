import Percolator.Reward.Audit.RewardLiveness
import LeanSVM.Verify.ConstructivePdaTransferAuto
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Reward.Proofs.RewardBurnFwd
import Percolator.Reward.Proofs.RewardFwdUtil

/-!
# Percolator.Reward.Proofs.RewardSettleTail

Shared prefix, `quotePaid` computation, post-CPI tail, and commit readback theorems for
`SettleEpoch` (`burnMode = 0` Burn and `burnMode = 1` Sink).
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-! ### 1. Shared Prefix of `handleSettleEpoch` -/

theorem settle_prefix_fwd {c : Chain} {pid cfg ep auth tEscrow tMint : Pubkey}
    {ms : List TxAccMeta} {cfg0 ep0 : ChainAcct}
    (S : LocalTxSetup c ms [] settleEpochIx pid)
    (hLen : 6 ≤ ms.length)
    (hK0 : S.slots.key ⟨0, by omega⟩ = cfg) (hK1 : S.slots.key ⟨1, by omega⟩ = ep)
    (_hK2 : S.slots.key ⟨2, by omega⟩ = auth) (hK3 : S.slots.key ⟨3, by omega⟩ = tEscrow)
    (hK4 : S.slots.key ⟨4, by omega⟩ = tMint) (hK5 : S.slots.key ⟨5, by omega⟩ = splTokenProgId)
    (hWr0 : metaIsWritable ms cfg = true) (hWr1 : metaIsWritable ms ep = true)
    (hPre : SettlePreReady c pid cfg ep tEscrow tMint cfg0 ep0) :
    let qPot := epQuotePot ep0.data
    let virtBids := epVirtBids ep0.data
    let totBids := epTotalBids ep0.data
    let epId := epEpochId ep0.data
    let bump := rewPdaBump cfg0.data
    let burnMode := rewBurnMode cfg0.data
    ∃ s1,
      PlainStep S.slots.sPre s1 ∧
      MemStackOr S.slots.sPre s1 (fun _ => False) ∧
      s1.stackSp.toNat = STACK_MEM_HI.toNat - 40 ∧
      Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre =
        (do
          let mut quotePaid : UInt64 := 0
          if totBids > 0 then
            let denom ← checkedAdd64 totBids virtBids
            quotePaid ← Math.mulDiv64 qPot totBids denom
            if burnMode == 0 then
              tokenBurnSigned (S.slots.slotPtr 5) (S.slots.slotPtr 3) (S.slots.slotPtr 4)
                (S.slots.slotPtr 2) totBids (keyPtr (S.slots.slotPtr 0)) bump
            else
              SolanaM.require (UInt64.ofNat ms.length >= 7) Err.notEnoughAccountKeys
              let burnSinkTok ← AccountView.nextCursor (S.slots.slotPtr 5)
              RewardModule.requireNonDup burnSinkTok
              SolanaM.require (← pubkeyEq (keyPtr burnSinkTok)
                (dataPtr (S.slots.slotPtr 0) + RewOff.burnSinkTok)) RErr.sinkMismatch
              SolanaM.require (!(← pubkeyEq (keyPtr (S.slots.slotPtr 3))
                (keyPtr burnSinkTok))) PErr.aliasedAccounts
              let tDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.targetDecimals
              CPI.tokenTransferCheckedSigned (S.slots.slotPtr 5) (S.slots.slotPtr 3) (S.slots.slotPtr 4)
                burnSinkTok (S.slots.slotPtr 2) totBids tDec TAG_REW_AUTH
                (keyPtr (S.slots.slotPtr 0)) bump
          let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
          let prevRate ← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.reserveRateE6
          let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
          storeU8 (dataPtr (S.slots.slotPtr 1)) EpochOff.settled 1
          storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid quotePaid
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote 0
          let newRoll ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote) rollover
          let newPend ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) quotePaid
          let newTotQ :=
            RewardModule.satAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalQuoteSpent) quotePaid
          let newTotB :=
            RewardModule.satAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalTargetBurned) totBids
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote newRoll
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalQuoteSpent newTotQ
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalTargetBurned newTotB
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.reserveRateE6 nextRate
          log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate) s1 := by
  dsimp only
  obtain ⟨hCfgAc, hEpAc, hCfgOwn, hCfgSz, _, hEpOwn, hEpSz, _, hCfgMag, hEpMag, hEpCfg,
    hActPos, hEpActEq, hUnset, hEndLe, hEscEq, hMintEq, hTokEq, _, _, _⟩ := hPre
  let i0 : Fin ms.length := ⟨0, by omega⟩
  let i1 : Fin ms.length := ⟨1, by omega⟩
  let i2 : Fin ms.length := ⟨2, by omega⟩
  let i3 : Fin ms.length := ⟨3, by omega⟩
  let i4 : Fin ms.length := ⟨4, by omega⟩
  let i5 : Fin ms.length := ⟨5, by omega⟩
  have hA0 : S.slots.acct i0 = cfg0 := by
    unfold TxSlotBundle.acct
    rw [hK0, Chain.acctOrEmpty, hCfgAc]
  have hA1 : S.slots.acct i1 = ep0 := by
    unfold TxSlotBundle.acct
    rw [hK1, Chain.acctOrEmpty, hEpAc]
  have hDisp := dispatch_eq_handler S (by decide : 0 < settleEpochIx.size)
  have hOp3 : byteArrayRead settleEpochIx 0 = 3 := by decide
  simp only [hOp3, show ((3 : UInt8) == 0) = false from rfl,
    show ((3 : UInt8) == 1) = false from rfl,
    show ((3 : UInt8) == 2) = false from rfl,
    show ((3 : UInt8) == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hDisp
  have hParse := (TxForward.fwd_parseIxOnly S.slots).run
  have hL64 : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt S.bounds.1 (by decide)
  have hGe6 : (UInt64.ofNat ms.length ≥ 6) := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL64]
    exact hLen)
  have hNc0 := (TxForward.fwd_nextCursor S.slots (i := 0) (by omega)).run
  have hNc1 := (TxForward.fwd_nextCursor S.slots (i := 1) (by omega)).run
  have hNc2 := (TxForward.fwd_nextCursor S.slots (i := 2) (by omega)).run
  have hNc3 := (TxForward.fwd_nextCursor S.slots (i := 3) (by omega)).run
  have hNc4 := (TxForward.fwd_nextCursor S.slots (i := 4) (by omega)).run
  have hChkCfg := checkRewardCfg_fwd S i0 (hA0.symm ▸ hCfgOwn) (hA0.symm ▸ hCfgSz) (hA0.symm ▸ hCfgMag)
  have hChkEp := checkEpochAcc_fwd S i1 i0 (hA1.symm ▸ hEpOwn) (hA1.symm ▸ hEpSz)
    (hA1.symm ▸ hEpMag) (by
      rw [hA1, hK0]
      exact hEpCfg)
  have hF0 := S.facts 0 (by omega)
  have hF1 := S.facts 1 (by omega)
  have hLdAct : loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote S.slots.sPre =
      .ok (rewActiveQuote cfg0.data) S.slots.sPre := by
    unfold loadU64 rawLoadU64 rewActiveQuote
    rw [hF0.readU64 RewOff.activeQuote (by
      rw [hA0, hCfgSz]
      decide), hA0]
  have hEqEp : pubkeyEq (keyPtr (S.slots.slotPtr 1)) (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc)
      S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd ((hF1.key.trans hK1).trans (hEpActEq.trans
      ((hF0.readPubkey RewOff.activeEpochAcc (by
        rw [hA0, hCfgSz]
        decide)).trans (by rw [hA0])).symm))
  have hLdSet : loadU8 (dataPtr (S.slots.slotPtr 1)) EpochOff.settled S.slots.sPre =
      .ok (epSettled ep0.data) S.slots.sPre := by
    unfold loadU8 rawLoadU8 epSettled
    rw [hF1.readU8 EpochOff.settled (by
      rw [hA1, hEpSz]
      decide), hA1]
  have hSpPre : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
  obtain ⟨s1, hGs, hPlain1, hMem1, hSp1⟩ := fwd_getSlot_plain S.slots.sPre hSpPre
  have hSlotPre : S.slots.sPre.slot = c.slot := rfl
  have hLdEnd : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.endSlot s1 =
      .ok (epEndSlot ep0.data) s1 := by
    unfold loadU64 rawLoadU64 epEndSlot
    rw [stackOnly_readU64_data S hMem1 i1 EpochOff.endSlot (by
      rw [hA1, hEpSz]
      decide), hA1]
  have hSlotGe : (S.slots.sPre.slot ≥ epEndSlot ep0.data) := by
    rw [hSlotPre]
    exact hEndLe
  have hEqEsc : pubkeyEq (keyPtr (S.slots.slotPtr 3)) (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow)
      s1 = .ok true s1 :=
    pubkeyEq_fwd (by
      rw [stackOnly_readPubkey_key S hMem1 i3, hK3,
        stackOnly_readPubkey_data S hMem1 i0 RewOff.targetEscrow (by
          rw [hA0, hCfgSz]
          decide), hA0]
      exact hEscEq)
  have hEqMint : pubkeyEq (keyPtr (S.slots.slotPtr 4)) (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint)
      s1 = .ok true s1 :=
    pubkeyEq_fwd (by
      rw [stackOnly_readPubkey_key S hMem1 i4, hK4,
        stackOnly_readPubkey_data S hMem1 i0 RewOff.targetMint (by
          rw [hA0, hCfgSz]
          decide), hA0]
      exact hMintEq)
  have hEqTok : pubkeyEq (keyPtr (S.slots.slotPtr 5)) (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg)
      s1 = .ok true s1 :=
    pubkeyEq_fwd (by
      rw [stackOnly_readPubkey_key S hMem1 i5, hK5,
        stackOnly_readPubkey_data S hMem1 i0 RewOff.targetTokProg (by
          rw [hA0, hCfgSz]
          decide), hA0]
      exact hTokEq)
  have hLdQ : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePot s1 = .ok (epQuotePot ep0.data) s1 := by
    unfold loadU64 rawLoadU64 epQuotePot
    rw [stackOnly_readU64_data S hMem1 i1 EpochOff.quotePot (by
      rw [hA1, hEpSz]
      decide), hA1]
  have hLdV : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids s1 = .ok (epVirtBids ep0.data) s1 := by
    unfold loadU64 rawLoadU64 epVirtBids
    rw [stackOnly_readU64_data S hMem1 i1 EpochOff.virtBids (by
      rw [hA1, hEpSz]
      decide), hA1]
  have hLdT : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids s1 = .ok (epTotalBids ep0.data) s1 := by
    unfold loadU64 rawLoadU64 epTotalBids
    rw [stackOnly_readU64_data S hMem1 i1 EpochOff.totalBids (by
      rw [hA1, hEpSz]
      decide), hA1]
  have hLdId : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.epochId s1 = .ok (epEpochId ep0.data) s1 := by
    unfold loadU64 rawLoadU64 epEpochId
    rw [stackOnly_readU64_data S hMem1 i1 EpochOff.epochId (by
      rw [hA1, hEpSz]
      decide), hA1]
  have hLdBump : loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump s1 = .ok (rewPdaBump cfg0.data) s1 := by
    unfold loadU8 rawLoadU8 rewPdaBump
    rw [stackOnly_readU8_data S hMem1 i0 RewOff.pdaBump (by
      rw [hA0, hCfgSz]
      decide), hA0]
  have hLdBm : loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.burnMode s1 = .ok (rewBurnMode cfg0.data) s1 := by
    unfold loadU8 rawLoadU8 rewBurnMode
    rw [stackOnly_readU8_data S hMem1 i0 RewOff.burnMode (by
      rw [hA0, hCfgSz]
      decide), hA0]
  refine ⟨s1, hPlain1, hMem1, hSp1, ?_⟩
  rw [hDisp]
  unfold handleSettleEpoch
  rw [bind_ok hParse]
  dsimp only
  rw [bind_ok (require_succeeds _ _ _ (decide_eq_true hGe6)),
    bind_ok hNc0, bind_ok hNc1, bind_ok hNc2, bind_ok hNc3, bind_ok hNc4,
    bind_ok (requireNonDup_fwd S i0), bind_ok (requireNonDup_fwd S i1),
    bind_ok (requireNonDup_fwd S i2), bind_ok (requireNonDup_fwd S i3),
    bind_ok (requireNonDup_fwd S i4), bind_ok (requireNonDup_fwd S i5),
    bind_ok (isWritable_fwd S i0 (hK0.symm ▸ hWr0)), bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (isWritable_fwd S i1 (hK1.symm ▸ hWr1)), bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hChkCfg, bind_ok hChkEp, bind_ok hLdAct,
    bind_ok (require_succeeds _ _ _ (decide_eq_true hActPos)),
    bind_ok hEqEp, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hLdSet, bind_ok (require_succeeds _ _ _ (by
      rw [hUnset]
      rfl)),
    bind_ok hGs, bind_ok hLdEnd, bind_ok (require_succeeds _ _ _ (decide_eq_true hSlotGe)),
    bind_ok hEqEsc, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hEqMint, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hEqTok, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hLdQ, bind_ok hLdV, bind_ok hLdT, bind_ok hLdId, bind_ok hLdBump, bind_ok hLdBm]

/-! ### 2. `quotePaid` Step (`totBids > 0`, Pure on `s1`) -/

theorem settle_qp_step (qPot totBids virtBids : UInt64) (s1 : SvmState)
    (hPos : 0 < totBids) (hSum : totBids.toNat + virtBids.toNat < 2 ^ 64) (hRoom : StackRoom s1 8) :
    let qp := UInt64.ofNat (epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat)
    (do
      let denom ← checkedAdd64 totBids virtBids
      Math.mulDiv64 qPot totBids denom) s1 = .ok qp s1 ∧
    qp.toNat = epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat ∧
    qp ≤ qPot := by
  dsimp only
  have hPosN : 0 < totBids.toNat := UInt64.lt_iff_toNat_lt.mp hPos
  have hDenN : (totBids + virtBids).toNat = totBids.toNat + virtBids.toNat := u64_add_toNat_noWrap hSum
  have hDenNe : totBids + virtBids ≠ 0 := by
    intro h0
    have := congrArg UInt64.toNat h0
    rw [hDenN, UInt64.toNat_zero] at this
    omega
  have hAdd : checkedAdd64 totBids virtBids s1 = .ok (totBids + virtBids) s1 := by
    unfold checkedAdd64
    have hGe : totBids + virtBids ≥ totBids := UInt64.le_iff_toNat_le.mpr (by omega)
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      decide_eq_true hGe, ↓reduceIte]
  have hLeQ : floorMulDiv qPot.toNat totBids.toNat (totBids + virtBids).toNat ≤ qPot.toNat := by
    unfold floorMulDiv
    rw [hDenN]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm (totBids.toNat + virtBids.toNat)]
    exact Nat.mul_le_mul_left qPot.toNat (Nat.le_add_right _ _)
  have hNoOv : floorMulDiv qPot.toNat totBids.toNat (totBids + virtBids).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hLeQ qPot.toNat_lt
  obtain ⟨r, hMd, hEq⟩ := mulDiv64_plain qPot totBids (totBids + virtBids) s1 hDenNe hNoOv hRoom
  have hNatEq : floorMulDiv qPot.toNat totBids.toNat (totBids + virtBids).toNat =
      epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat := by
    unfold floorMulDiv epochQuotePaidNat batchPayoutNat
    have hDnz : totBids.toNat + virtBids.toNat ≠ 0 := by omega
    rw [hDenN, ite_eq_right (fun h => absurd h hDnz)]
  have hR : r = UInt64.ofNat (epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat) := by
    apply UInt64.toNat_inj.mp
    rw [hEq, hNatEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hQpNat : (UInt64.ofNat (epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat)).toNat =
      epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat := by
    rw [← hR, hEq, hNatEq]
  refine ⟨?_, hQpNat, UInt64.le_iff_toNat_le.mpr (by omega)⟩
  rw [bind_ok hAdd, ← hR]
  exact hMd

/-! ### 3. Shared Post-CPI Tail of `handleSettleEpoch` -/

theorem settle_tail_fwd {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hLen : 6 ≤ ms.length) {sMid : SvmState} {W : Ptr → Prop}
    (hCfgSz : (S.slots.acct ⟨0, by omega⟩).data.size = RewOff.size.toNat)
    (hEpSz : (S.slots.acct ⟨1, by omega⟩).data.size = EpochOff.size.toNat)
    (hMemMid : MemStackOr S.slots.sPre sMid W)
    (hDisjCfg : ∀ x, inSlotFull (S.slots.slotPtr 0) (S.slots.acct ⟨0, by omega⟩).data.size x → ¬ W x)
    (hDisjEp : ∀ x, inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x → ¬ W x)
    (hRoom : StackRoom sMid 8)
    {qPot virtBids totBids epId qp : UInt64}
    (hQpLe : qp ≤ qPot)
    (hRollOv : (rewRolloverQuote (S.slots.acct ⟨0, by omega⟩).data).toNat + (qPot - qp).toNat < 2 ^ 64)
    (hPendOv : (rewPendingClaims (S.slots.acct ⟨0, by omega⟩).data).toNat + qp.toNat < 2 ^ 64) :
    let cData := dataPtr (S.slots.slotPtr 0)
    let eData := dataPtr (S.slots.slotPtr 1)
    ∃ sPost,
      (do
        let rollover ← checkedSub64 qPot qp Err.arithmeticOverflow
        let prevRate ← loadU64 cData RewOff.reserveRateE6
        let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
        storeU8 eData EpochOff.settled 1
        storeU64 eData EpochOff.quotePaid qp
        storeU64 cData RewOff.activeQuote 0
        let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
        let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) qp
        let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) qp
        let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
        storeU64 cData RewOff.rolloverQuote newRoll
        storeU64 cData RewOff.pendingClaims newPend
        storeU64 cData RewOff.totalQuoteSpent newTotQ
        storeU64 cData RewOff.totalTargetBurned newTotB
        storeU64 cData RewOff.reserveRateE6 nextRate
        log64 EVT_SETTLE_EPOCH epId qp totBids nextRate) sMid = .ok () sPost ∧
      sPost.readU8 (eData + EpochOff.settled) = 1 ∧
      sPost.readU64 (eData + EpochOff.quotePaid) = qp ∧
      sPost.readU64 (cData + RewOff.activeQuote) = 0 ∧
      sPost.readU64 (cData + RewOff.rolloverQuote) =
        rewRolloverQuote (S.slots.acct ⟨0, by omega⟩).data + (qPot - qp) ∧
      sPost.readU64 (cData + RewOff.pendingClaims) =
        rewPendingClaims (S.slots.acct ⟨0, by omega⟩).data + qp ∧
      (∀ x, ¬ S.slots.inDirtySlots [0, 1] x → sPost.mem x = sMid.mem x) ∧
      AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 0) 88 ∧
      AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 1) 88 ∧
      MemStackOr S.slots.sPre sPost (fun x => W x ∨ S.slots.inDirtySlots [0, 1] x) := by
  dsimp only
  let i0 : Fin ms.length := ⟨0, by omega⟩
  let i1 : Fin ms.length := ⟨1, by omega⟩
  let cData := dataPtr (S.slots.slotPtr 0)
  let eData := dataPtr (S.slots.slotPtr 1)
  have hI0 := S.slots.slot_info (S.nonDup i0)
  have hI1 := S.slots.slot_info (S.nonDup i1)
  dsimp only [i0, i1] at hI0 hI1
  rw [hCfgSz] at hI0
  rw [hEpSz] at hI1
  have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hRewSzVal : RewOff.size.toNat = 408 := rfl
  have hEpSzVal : EpochOff.size.toNat = 112 := rfl
  have hRateOff : RewOff.reserveRateE6.toNat = 344 := rfl
  have hActOff : RewOff.activeQuote.toNat = 360 := rfl
  have hRollOff : RewOff.rolloverQuote.toNat = 368 := rfl
  have hPendOff : RewOff.pendingClaims.toNat = 376 := rfl
  have hTotQOff : RewOff.totalQuoteSpent.toNat = 384 := rfl
  have hTotBOff : RewOff.totalTargetBurned.toNat = 392 := rfl
  have hSetOff : EpochOff.settled.toNat = 4 := rfl
  have hQpOff : EpochOff.quotePaid.toNat = 72 := rfl
  have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by omega
  have hC0N : cData.toNat = (S.slots.slotPtr 0).toNat + 88 := by
    change (S.slots.slotPtr 0 + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hE0N : eData.toNat = (S.slots.slotPtr 1).toNat + 88 := by
    change (S.slots.slotPtr 1 + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hSub : checkedSub64 qPot qp Err.arithmeticOverflow sMid = .ok (qPot - qp) sMid := by
    unfold checkedSub64
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      decide_eq_true hQpLe, ↓reduceIte]
  let prevRate := sMid.readU64 (cData + RewOff.reserveRateE6)
  have hLdPrev : loadU64 cData RewOff.reserveRateE6 sMid = .ok prevRate sMid := rfl
  obtain ⟨nextRate, hRate⟩ := fwd_nextReserveRateU64 prevRate qPot totBids virtBids sMid hRoom
  have hCfgRead {off : UInt64} (hFit : off.toNat + 8 ≤ RewOff.size.toNat) :
      sMid.readU64 (cData + off) = byteArrayReadU64 (S.slots.acct i0).data off.toNat := by
    have hON : (cData + off).toNat = cData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hEq : sMid.readU64 (cData + off) = S.slots.sPre.readU64 (cData + off) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hMemMid x (by
          rintro (hLt | hW)
          · omega
          · exact hDisjCfg x (by
              unfold inSlotFull inSpanNat
              rw [hCfgSz]
              omega) hW)
    rw [hEq]
    exact (S.facts 0 (by omega)).readU64 off (by
      rw [hCfgSz]
      exact hFit)
  let s1 := sMid.writeU8 (eData + EpochOff.settled) 1
  let s2 := s1.writeU64 (eData + EpochOff.quotePaid) qp
  let s3 := s2.writeU64 (cData + RewOff.activeQuote) 0
  have hOffC (off : UInt64) (hFit : off.toNat + 8 ≤ RewOff.size.toNat) :
      (cData + off).toNat = cData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hOffE (off : UInt64) (hFit : off.toNat + 8 ≤ EpochOff.size.toNat) :
      (eData + off).toNat = eData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hInC {off : UInt64} (hFit : off.toNat + 8 ≤ RewOff.size.toNat) {x : Ptr}
      (hx : inSpan (cData + off) 8 x) : S.slots.inDirtySlots [0, 1] x := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hO := hOffC off hFit
    unfold inSpan at hx
    exact ⟨i0, by simp [i0], S.nonDup i0, by
      dsimp only [i0]
      unfold inSlotFull inSpanNat
      rw [hCfgSz]
      omega⟩
  have hInE8 {off : UInt64} (hFit : off.toNat + 8 ≤ EpochOff.size.toNat) {x : Ptr}
      (hx : inSpan (eData + off) 8 x) : S.slots.inDirtySlots [0, 1] x := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hO := hOffE off hFit
    unfold inSpan at hx
    exact ⟨i1, by simp [i1], S.nonDup i1, by
      dsimp only [i1]
      unfold inSlotFull inSpanNat
      rw [hEpSz]
      omega⟩
  have hInE1 : S.slots.inDirtySlots [0, 1] (eData + EpochOff.settled) := by
    have hSetVal : EpochOff.settled.toNat = 4 := rfl
    have hO : (eData + EpochOff.settled).toNat = eData.toNat + 4 := by
      have := u64_add_toNat_noWrap (a := eData) (b := EpochOff.settled) (by omega)
      omega
    exact ⟨i1, by simp [i1], S.nonDup i1, by
      dsimp only [i1]
      unfold inSlotFull inSpanNat
      rw [hEpSz]
      omega⟩
  have hDisjEC {o1 w1 o2 w2 : UInt64}
      (h1 : o1.toNat + w1.toNat ≤ RewOff.size.toNat)
      (h2 : o2.toNat + w2.toNat ≤ EpochOff.size.toNat) :
      spansDisjoint (cData + o1) w1 (eData + o2) w2 :=
    S.dataDisjoint (i := i0) (j := i1) (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
      (Nat.le_add_right_of_le (k := ABI.maxPermittedDataIncrease.toNat) (by
        rw [hCfgSz]
        exact h1))
      (Nat.le_add_right_of_le (k := ABI.maxPermittedDataIncrease.toNat) (by
        rw [hEpSz]
        exact h2))
  have hCRead3 {off : UInt64} (hFit : off.toNat + 8 ≤ RewOff.size.toNat)
      (hDisjA : spansDisjoint (cData + RewOff.activeQuote) 8 (cData + off) 8) :
      s3.readU64 (cData + off) = byteArrayReadU64 (S.slots.acct i0).data off.toNat := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hOA := hOffC RewOff.activeQuote (by decide)
    have hOO := hOffC off hFit
    have hOQ := hOffE EpochOff.quotePaid (by decide)
    have hSetVal : EpochOff.settled.toNat = 4 := rfl
    have hOS : (eData + EpochOff.settled).toNat = eData.toNat + 4 := by
      have := u64_add_toNat_noWrap (a := eData) (b := EpochOff.settled) (by omega)
      omega
    have hDE := hDisjEC (o1 := off) (w1 := 8) (o2 := EpochOff.quotePaid) (w2 := 8) hFit (by decide)
    have hDS := hDisjEC (o1 := off) (w1 := 8) (o2 := EpochOff.settled) (w2 := 1) hFit (by decide)
    have hStep1 : s3.readU64 (cData + off) = s2.readU64 (cData + off) :=
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjA
    have hStep2 : s2.readU64 (cData + off) = s1.readU64 (cData + off) :=
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (spansDisjoint_symm hDE)
    have hStep3 : s1.readU64 (cData + off) = sMid.readU64 (cData + off) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold s1 SvmState.writeU8
        dsimp only
        have hNe : (x == eData + EpochOff.settled) = false := by
          apply beq_false_of_ne
          intro hEq
          subst hEq
          unfold spansDisjoint at hDS
          unfold inSpan at hx
          have h1n : (1 : UInt64).toNat = 1 := rfl
          omega
        rw [hNe]
        rfl
    rw [hStep1, hStep2, hStep3, hCfgRead hFit]
  have hRollRead : s3.readU64 (cData + RewOff.rolloverQuote) = rewRolloverQuote (S.slots.acct i0).data :=
    hCRead3 (by decide) (by
      have h1 := hOffC RewOff.activeQuote (by decide)
      have h2 := hOffC RewOff.rolloverQuote (by decide)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      unfold spansDisjoint
      omega)
  have hPendRead : s3.readU64 (cData + RewOff.pendingClaims) = rewPendingClaims (S.slots.acct i0).data :=
    hCRead3 (by decide) (by
      have h1 := hOffC RewOff.activeQuote (by decide)
      have h2 := hOffC RewOff.pendingClaims (by decide)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      unfold spansDisjoint
      omega)
  let roll0 := rewRolloverQuote (S.slots.acct i0).data
  let pend0 := rewPendingClaims (S.slots.acct i0).data
  let newRoll := roll0 + (qPot - qp)
  let newPend := pend0 + qp
  let newTotQ := RewardModule.satAdd64 (s3.readU64 (cData + RewOff.totalQuoteSpent)) qp
  let newTotB := RewardModule.satAdd64 (s3.readU64 (cData + RewOff.totalTargetBurned)) totBids
  have hAddRoll : checkedAdd64 roll0 (qPot - qp) s3 = .ok newRoll s3 := by
    unfold checkedAdd64
    have hGe : roll0 + (qPot - qp) ≥ roll0 := UInt64.le_iff_toNat_le.mpr (by
      dsimp only [roll0, i0]
      rw [u64_add_toNat_noWrap hRollOv]
      omega)
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      decide_eq_true hGe, ↓reduceIte, newRoll]
  have hAddPend : checkedAdd64 pend0 qp s3 = .ok newPend s3 := by
    unfold checkedAdd64
    have hGe : pend0 + qp ≥ pend0 := UInt64.le_iff_toNat_le.mpr (by
      dsimp only [pend0, i0]
      rw [u64_add_toNat_noWrap hPendOv]
      omega)
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      decide_eq_true hGe, ↓reduceIte, newPend]
  let s4 := s3.writeU64 (cData + RewOff.rolloverQuote) newRoll
  let s5 := s4.writeU64 (cData + RewOff.pendingClaims) newPend
  let s6 := s5.writeU64 (cData + RewOff.totalQuoteSpent) newTotQ
  let s7 := s6.writeU64 (cData + RewOff.totalTargetBurned) newTotB
  let s8 := s7.writeU64 (cData + RewOff.reserveRateE6) nextRate
  let sPost : SvmState := { s8 with logs := s8.logs ++ [s!"{EVT_SETTLE_EPOCH} {epId} {qp} {totBids} {nextRate}"] }
  have hRun :
      (do
        let rollover ← checkedSub64 qPot qp Err.arithmeticOverflow
        let prevRate ← loadU64 cData RewOff.reserveRateE6
        let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
        storeU8 eData EpochOff.settled 1
        storeU64 eData EpochOff.quotePaid qp
        storeU64 cData RewOff.activeQuote 0
        let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
        let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) qp
        let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) qp
        let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
        storeU64 cData RewOff.rolloverQuote newRoll
        storeU64 cData RewOff.pendingClaims newPend
        storeU64 cData RewOff.totalQuoteSpent newTotQ
        storeU64 cData RewOff.totalTargetBurned newTotB
        storeU64 cData RewOff.reserveRateE6 nextRate
        log64 EVT_SETTLE_EPOCH epId qp totBids nextRate) sMid = .ok () sPost := by
    rw [bind_ok hSub, bind_ok hLdPrev, bind_ok hRate]
    have hSt1 : storeU8 eData EpochOff.settled 1 sMid = .ok () s1 := rfl
    have hSt2 : storeU64 eData EpochOff.quotePaid qp s1 = .ok () s2 := rfl
    have hSt3 : storeU64 cData RewOff.activeQuote 0 s2 = .ok () s3 := rfl
    have hLdR : loadU64 cData RewOff.rolloverQuote s3 = .ok roll0 s3 := by
      change SvmStep.ok (s3.readU64 (cData + RewOff.rolloverQuote)) s3 = _
      rw [hRollRead]
    have hLdP : loadU64 cData RewOff.pendingClaims s3 = .ok pend0 s3 := by
      change SvmStep.ok (s3.readU64 (cData + RewOff.pendingClaims)) s3 = _
      rw [hPendRead]
    rw [bind_ok hSt1, bind_ok hSt2, bind_ok hSt3, bind_ok hLdR, bind_ok hAddRoll,
      bind_ok hLdP, bind_ok hAddPend]
    rfl
  have hPostOutMid : ∀ x, ¬ S.slots.inDirtySlots [0, 1] x → sPost.mem x = sMid.mem x := fun x hx => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNotC {off : UInt64} (hFit : off.toNat + 8 ≤ RewOff.size.toNat) :
        ¬ inSpan (cData + off) 8 x := fun h => hx (hInC hFit h)
    have hNotE {off : UInt64} (hFit : off.toNat + 8 ≤ EpochOff.size.toNat) :
        ¬ inSpan (eData + off) 8 x := fun h => hx (hInE8 hFit h)
    have hNot1 : (x == eData + EpochOff.settled) = false :=
      beq_false_of_ne fun hEq => hx (hEq ▸ hInE1)
    have hC1 := hOffC RewOff.reserveRateE6 (by decide)
    have hC2 := hOffC RewOff.totalTargetBurned (by decide)
    have hC3 := hOffC RewOff.totalQuoteSpent (by decide)
    have hC4 := hOffC RewOff.pendingClaims (by decide)
    have hC5 := hOffC RewOff.rolloverQuote (by decide)
    have hC6 := hOffC RewOff.activeQuote (by decide)
    have hE1 := hOffE EpochOff.quotePaid (by decide)
    change s8.mem x = sMid.mem x
    dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotE (by decide))]
    unfold SvmState.writeU8
    dsimp only
    rw [hNot1]
    rfl
  have hHdrSafe (j : Fin 2) :
      AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr j.val) 88 := by
    intro x hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hNotC {off : UInt64} (hFit : off.toNat + 8 ≤ RewOff.size.toNat) :
        ¬ inSpan (cData + off) 8 x := by
      have hON := hOffC off hFit
      intro hIn
      unfold inSpan at hx hIn
      rcases j with ⟨_ | _ | n, hn⟩
      · dsimp only at hx
        omega
      · rw [show (⟨0 + 1, hn⟩ : Fin 2).val = 1 from rfl] at hx
        exact slot_inSlotFull_disjoint S (i := 1) (j := 0) (by omega) (by omega) (by decide) (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hCfgSz]
            omega)
      · omega
    have hNotE8 {off : UInt64} (hFit : off.toNat + 8 ≤ EpochOff.size.toNat) :
        ¬ inSpan (eData + off) 8 x := by
      have hON := hOffE off hFit
      intro hIn
      unfold inSpan at hx hIn
      rcases j with ⟨_ | _ | n, hn⟩
      · dsimp only at hx
        exact slot_inSlotFull_disjoint S (i := 0) (j := 1) (by omega) (by omega) (by decide) (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hEpSz]
            omega)
      · rw [show (⟨0 + 1, hn⟩ : Fin 2).val = 1 from rfl] at hx
        omega
      · omega
    have hNotE1 : (x == eData + EpochOff.settled) = false := by
      have hSetVal : EpochOff.settled.toNat = 4 := rfl
      have hOS : (eData + EpochOff.settled).toNat = eData.toNat + 4 := by
        have := u64_add_toNat_noWrap (a := eData) (b := EpochOff.settled) (by omega)
        omega
      apply beq_false_of_ne
      intro hEq
      subst hEq
      unfold inSpan at hx
      rcases j with ⟨_ | _ | n, hn⟩
      · dsimp only at hx
        exact slot_inSlotFull_disjoint S (i := 0) (j := 1) (by omega) (by omega) (by decide)
          (x := eData + EpochOff.settled)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hEpSz]
            omega)
      · rw [show (⟨0 + 1, hn⟩ : Fin 2).val = 1 from rfl] at hx
        omega
      · omega
    have hC1 := hOffC RewOff.reserveRateE6 (by decide)
    have hC2 := hOffC RewOff.totalTargetBurned (by decide)
    have hC3 := hOffC RewOff.totalQuoteSpent (by decide)
    have hC4 := hOffC RewOff.pendingClaims (by decide)
    have hC5 := hOffC RewOff.rolloverQuote (by decide)
    have hC6 := hOffC RewOff.activeQuote (by decide)
    have hE1 := hOffE EpochOff.quotePaid (by decide)
    have hEqMid : sPost.mem x = sMid.mem x := by
      have hPm : sPost.mem x = s8.mem x := rfl
      rw [hPm]
      dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
      rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hNotE8 (by decide))]
      unfold SvmState.writeU8
      dsimp only
      rw [hNotE1]
      rfl
    rw [hEqMid]
    exact (hMemMid x (by
      unfold inSpan at hx
      rintro (hLt | hW)
      · rcases j with ⟨_ | _ | n, hn⟩
        · dsimp only at hx
          omega
        · rw [show (⟨0 + 1, hn⟩ : Fin 2).val = 1 from rfl] at hx
          omega
        · omega
      · rcases j with ⟨_ | _ | n, hn⟩
        · dsimp only at hx
          exact hDisjCfg x (by
            unfold inSlotFull inSpanNat
            omega) hW
        · rw [show (⟨0 + 1, hn⟩ : Fin 2).val = 1 from rfl] at hx
          exact hDisjEp x (by
            unfold inSlotFull inSpanNat
            omega) hW
        · omega)).symm
  have hDisjCOff (o1 o2 : UInt64) (h1 : o1.toNat + 8 ≤ RewOff.size.toNat)
      (h2 : o2.toNat + 8 ≤ RewOff.size.toNat) (hSep : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) :
      spansDisjoint (cData + o1) 8 (cData + o2) 8 := by
    have hO1 := hOffC o1 h1
    have hO2 := hOffC o2 h2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold spansDisjoint
    omega
  have hMemFrame : MemStackOr S.slots.sPre sPost (fun x => W x ∨ S.slots.inDirtySlots [0, 1] x) := fun x hx => by
    have hNotLt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => hx (.inl h)
    have hNotW : ¬ W x := fun h => hx (.inr (.inl h))
    have hNotD : ¬ S.slots.inDirtySlots [0, 1] x := fun h => hx (.inr (.inr h))
    rw [hPostOutMid x hNotD]
    exact hMemMid x (by
      rintro (h | h)
      · omega
      · exact hNotW h)
  have hEpSettled : sPost.readU8 (eData + EpochOff.settled) = 1 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSetVal : EpochOff.settled.toNat = 4 := rfl
    have hOS : (eData + EpochOff.settled).toNat = eData.toNat + 4 := by
      have := u64_add_toNat_noWrap (a := eData) (b := EpochOff.settled) (by omega)
      omega
    have hNotC {off : UInt64} (hFit : off.toNat + 8 ≤ RewOff.size.toNat) :
        ¬ inSpan (cData + off) 8 (eData + EpochOff.settled) := by
      have hD := hDisjEC (o1 := off) (w1 := 8) (o2 := EpochOff.settled) (w2 := 1) hFit (by decide)
      unfold spansDisjoint at hD
      unfold inSpan
      have h1n : (1 : UInt64).toNat = 1 := rfl
      omega
    have hNotQ : ¬ inSpan (eData + EpochOff.quotePaid) 8 (eData + EpochOff.settled) := by
      have hOQ := hOffE EpochOff.quotePaid (by decide)
      unfold inSpan
      omega
    have hC1 := hOffC RewOff.reserveRateE6 (by decide)
    have hC2 := hOffC RewOff.totalTargetBurned (by decide)
    have hC3 := hOffC RewOff.totalQuoteSpent (by decide)
    have hC4 := hOffC RewOff.pendingClaims (by decide)
    have hC5 := hOffC RewOff.rolloverQuote (by decide)
    have hC6 := hOffC RewOff.activeQuote (by decide)
    have hE1 := hOffE EpochOff.quotePaid (by decide)
    have hPm : sPost.mem (eData + EpochOff.settled) = s8.mem (eData + EpochOff.settled) := rfl
    unfold SvmState.readU8
    rw [hPm]
    dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) hNotQ]
    unfold SvmState.writeU8
    simp
  have hPostRd64 (p : Ptr) : sPost.readU64 p = s8.readU64 p := rfl
  have hEpQp : sPost.readU64 (eData + EpochOff.quotePaid) = qp := by
    have hC1 := hOffC RewOff.reserveRateE6 (by decide)
    have hC2 := hOffC RewOff.totalTargetBurned (by decide)
    have hC3 := hOffC RewOff.totalQuoteSpent (by decide)
    have hC4 := hOffC RewOff.pendingClaims (by decide)
    have hC5 := hOffC RewOff.rolloverQuote (by decide)
    have hC6 := hOffC RewOff.activeQuote (by decide)
    have hE1 := hOffE EpochOff.quotePaid (by decide)
    rw [hPostRd64]
    dsimp only [s8, s7, s6, s5, s4, s3, s2]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjEC (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjEC (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjEC (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjEC (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjEC (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjEC (by decide) (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hCfgAct : sPost.readU64 (cData + RewOff.activeQuote) = 0 := by
    have hC1 := hOffC RewOff.reserveRateE6 (by decide)
    have hC2 := hOffC RewOff.totalTargetBurned (by decide)
    have hC3 := hOffC RewOff.totalQuoteSpent (by decide)
    have hC4 := hOffC RewOff.pendingClaims (by decide)
    have hC5 := hOffC RewOff.rolloverQuote (by decide)
    have hC6 := hOffC RewOff.activeQuote (by decide)
    rw [hPostRd64]
    dsimp only [s8, s7, s6, s5, s4, s3]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hCfgRoll : sPost.readU64 (cData + RewOff.rolloverQuote) = newRoll := by
    have hC1 := hOffC RewOff.reserveRateE6 (by decide)
    have hC2 := hOffC RewOff.totalTargetBurned (by decide)
    have hC3 := hOffC RewOff.totalQuoteSpent (by decide)
    have hC4 := hOffC RewOff.pendingClaims (by decide)
    have hC5 := hOffC RewOff.rolloverQuote (by decide)
    rw [hPostRd64]
    dsimp only [s8, s7, s6, s5, s4]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hCfgPend : sPost.readU64 (cData + RewOff.pendingClaims) = newPend := by
    have hC1 := hOffC RewOff.reserveRateE6 (by decide)
    have hC2 := hOffC RewOff.totalTargetBurned (by decide)
    have hC3 := hOffC RewOff.totalQuoteSpent (by decide)
    have hC4 := hOffC RewOff.pendingClaims (by decide)
    rw [hPostRd64]
    dsimp only [s8, s7, s6, s5]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjCOff _ _ (by decide) (by decide) (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  exact ⟨sPost, hRun, hEpSettled, hEpQp, hCfgAct, hCfgRoll, hCfgPend, hPostOutMid, hHdrSafe 0, hHdrSafe 1, hMemFrame⟩

/-! ### 4. Commit Readback & Header Frame Helpers for `SettleEpoch` -/

theorem settle_read_post_book {c : Chain} {pid cfg ep : Pubkey} {ms : List TxAccMeta}
    {cfg0 ep0 : ChainAcct} {sPost : SvmState}
    (S : LocalTxSetup c ms [] settleEpochIx pid) (hLen : 6 ≤ ms.length)
    (hK0 : S.slots.key ⟨0, by omega⟩ = cfg) (hK1 : S.slots.key ⟨1, by omega⟩ = ep)
    (hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0) (hA1 : S.slots.acct ⟨1, by omega⟩ = ep0)
    (hWr0 : metaIsWritable ms cfg = true) (hWr1 : metaIsWritable ms ep = true)
    (hCfgSz : cfg0.data.size = RewOff.size.toNat) (hCfgLam : cfg0.lamports ≠ 0)
    (hEpSz : ep0.data.size = EpochOff.size.toNat) (hEpLam : ep0.lamports ≠ 0)
    (hQpNat : (UInt64.ofNat (epochQuotePaidNat (epQuotePot ep0.data).toNat
      (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat)).toNat =
      epochQuotePaidNat (epQuotePot ep0.data).toNat
        (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat)
    (hHdr0 : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 0) 88)
    (hHdr1 : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 1) 88)
    (hEpSet : sPost.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) = 1)
    (hEpQp : sPost.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) =
      UInt64.ofNat (epochQuotePaidNat (epQuotePot ep0.data).toNat
        (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat))
    (hCfgAct : sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) = 0)
    (hCfgRoll : sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) =
      rewRolloverQuote cfg0.data + (epQuotePot ep0.data -
        UInt64.ofNat (epochQuotePaidNat (epQuotePot ep0.data).toNat
          (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat)))
    (hCfgPend : sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) =
      rewPendingClaims cfg0.data +
        UInt64.ofNat (epochQuotePaidNat (epQuotePot ep0.data).toNat
          (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat)) :
    SettlePostBook (commitTx c ms [] sPost) cfg ep cfg0 ep0 := by
  let i0 : Fin ms.length := ⟨0, by omega⟩
  let i1 : Fin ms.length := ⟨1, by omega⟩
  obtain ⟨cfg', hCfgC, hCfgEq, hRb0⟩ :=
    slot_readback_of_header S (i := i0) (hK0.symm ▸ hWr0) (hA0.symm ▸ hCfgLam) hHdr0
  obtain ⟨ep', hEpC, hEpEq, hRb1⟩ :=
    slot_readback_of_header S (i := i1) (hK1.symm ▸ hWr1) (hA1.symm ▸ hEpLam) hHdr1
  rw [hK0] at hCfgC hCfgEq
  rw [hK1] at hEpC hEpEq
  refine ⟨cfg', ep', hCfgC, hEpC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEpEq, ← hK1]
    exact (slot_readU8_of_readback hRb1 (off := EpochOff.settled) (by
      rw [hA1, hEpSz]
      decide)).trans hEpSet
  · rw [hEpEq, ← hK1]
    exact (slot_readU64_of_readback hRb1 (off := EpochOff.quotePaid) (by
      rw [hA1, hEpSz]
      decide)).trans hEpQp
  · rw [hEpEq, ← hK1]
    unfold epQuotePaid
    rw [slot_readU64_of_readback hRb1 (off := EpochOff.quotePaid) (by
      rw [hA1, hEpSz]
      decide)]
    change (sPost.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid)).toNat = _
    rw [hEpQp]
    exact hQpNat
  · rw [hCfgEq, ← hK0]
    exact (slot_readU64_of_readback hRb0 (off := RewOff.activeQuote) (by
      rw [hA0, hCfgSz]
      decide)).trans hCfgAct
  · rw [hCfgEq, ← hK0]
    exact (slot_readU64_of_readback hRb0 (off := RewOff.rolloverQuote) (by
      rw [hA0, hCfgSz]
      decide)).trans hCfgRoll
  · rw [hCfgEq, ← hK0]
    exact (slot_readU64_of_readback hRb0 (off := RewOff.pendingClaims) (by
      rw [hA0, hCfgSz]
      decide)).trans hCfgPend

theorem header88_not_in_burnWrites {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {iEsc iMint j : Fin ms.length}
    (hEscSz : (S.slots.acct iEsc).data.size = 165) (hMintSz : (S.slots.acct iMint).data.size = 82)
    {x : Ptr} (hx : inSpan (S.slots.slotPtr j.val) 88 x) :
    ¬ burnWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iMint.val) x := by
  have hIJ := S.slots.slot_info (S.nonDup j)
  have hIE := S.slots.slot_info (S.nonDup iEsc)
  have hIM := S.slots.slot_info (S.nonDup iMint)
  dsimp only at hIJ hIE hIM
  have hEN : (dataPtr (S.slots.slotPtr iEsc.val)).toNat = (S.slots.slotPtr iEsc.val).toNat + 88 := by
    change (S.slots.slotPtr iEsc.val + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hE64 : (dataPtr (S.slots.slotPtr iEsc.val) + 64).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have hMN : (dataPtr (S.slots.slotPtr iMint.val)).toNat = (S.slots.slotPtr iMint.val).toNat + 88 := by
    change (S.slots.slotPtr iMint.val + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hM36 : (dataPtr (S.slots.slotPtr iMint.val) + 36).toNat = (dataPtr (S.slots.slotPtr iMint.val)).toNat + 36 :=
    u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  rintro (hE | hM)
  · unfold inSpan at hE
    by_cases hj : j = iEsc
    · subst hj
      omega
    · exact slot_inSlotFull_disjoint S (i := j.val) (j := iEsc.val) j.isLt iEsc.isLt
        (fun h => hj (Fin.ext h)) (x := x)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          rw [show (S.slots.acct ⟨iEsc.val, iEsc.isLt⟩) = S.slots.acct iEsc from rfl, hEscSz]
          omega)
  · unfold inSpan at hM
    by_cases hj : j = iMint
    · subst hj
      omega
    · exact slot_inSlotFull_disjoint S (i := j.val) (j := iMint.val) j.isLt iMint.isLt
        (fun h => hj (Fin.ext h)) (x := x)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          rw [show (S.slots.acct ⟨iMint.val, iMint.isLt⟩) = S.slots.acct iMint from rfl, hMintSz]
          omega)

theorem header88_not_in_transferWrites {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {iEsc iSink j : Fin ms.length}
    (hEscSz : (S.slots.acct iEsc).data.size = 165) (hSinkSz : (S.slots.acct iSink).data.size = 165)
    {x : Ptr} (hx : inSpan (S.slots.slotPtr j.val) 88 x) :
    ¬ transferBalanceWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iSink.val) x := by
  have hIJ := S.slots.slot_info (S.nonDup j)
  have hIE := S.slots.slot_info (S.nonDup iEsc)
  have hIS := S.slots.slot_info (S.nonDup iSink)
  dsimp only at hIJ hIE hIS
  have hEN : (dataPtr (S.slots.slotPtr iEsc.val)).toNat = (S.slots.slotPtr iEsc.val).toNat + 88 := by
    change (S.slots.slotPtr iEsc.val + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hE64 : (dataPtr (S.slots.slotPtr iEsc.val) + 64).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have hSN : (dataPtr (S.slots.slotPtr iSink.val)).toNat = (S.slots.slotPtr iSink.val).toNat + 88 := by
    change (S.slots.slotPtr iSink.val + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hS64 : (dataPtr (S.slots.slotPtr iSink.val) + 64).toNat = (dataPtr (S.slots.slotPtr iSink.val)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  rintro (hE | hS)
  · unfold inSpan at hE
    by_cases hj : j = iEsc
    · subst hj
      omega
    · exact slot_inSlotFull_disjoint S (i := j.val) (j := iEsc.val) j.isLt iEsc.isLt
        (fun h => hj (Fin.ext h)) (x := x)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          rw [show (S.slots.acct ⟨iEsc.val, iEsc.isLt⟩) = S.slots.acct iEsc from rfl, hEscSz]
          omega)
  · unfold inSpan at hS
    by_cases hj : j = iSink
    · subst hj
      omega
    · exact slot_inSlotFull_disjoint S (i := j.val) (j := iSink.val) j.isLt iSink.isLt
        (fun h => hj (Fin.ext h)) (x := x)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          rw [show (S.slots.acct ⟨iSink.val, iSink.isLt⟩) = S.slots.acct iSink from rfl, hSinkSz]
          omega)

theorem header88_untouched_of_tail {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {sMid sPost : SvmState} {W : Ptr → Prop}
    (hMemMid : MemStackOr S.slots.sPre sMid W)
    (hTailOut : ∀ x, ¬ S.slots.inDirtySlots [0, 1] x → sPost.mem x = sMid.mem x)
    (j : Fin ms.length)
    (hNotW : ∀ x, inSpan (S.slots.slotPtr j.val) 88 x → ¬ W x)
    (hN0 : j.val ≠ 0) (hN1 : j.val ≠ 1) :
    AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr j.val) 88 := by
  intro x hx
  have hIJ := S.slots.slot_info (S.nonDup j)
  dsimp only at hIJ
  have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by omega
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hxInJ : inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := by
    unfold inSpan at hx
    unfold inSlotFull inSpanNat
    omega
  have hNotD : ¬ S.slots.inDirtySlots [0, 1] x := by
    rintro ⟨d, hd, _, hInD⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h0 | h1
    · exact slot_inSlotFull_disjoint S j.isLt d.isLt (by omega) hxInJ hInD
    · exact slot_inSlotFull_disjoint S j.isLt d.isLt (by omega) hxInJ hInD
  rw [hTailOut x hNotD]
  exact (hMemMid x (by
    unfold inSpan at hx
    rintro (hLt | hW)
    · omega
    · exact hNotW x (by
        unfold inSpan
        omega) hW)).symm

end Percolator.Reward.Proofs
