import Percolator.Matchers.Proofs.OracleAmmMatcherInitQuote
import Percolator.Matchers.Proofs.OracleAmmMatcherNV
import Percolator.Matchers.Proofs.OracleAmmQuoteNV

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcher

Agave-level proofs of Promises A3 (`RequestAmmExit`/`CancelAmmExit`), A4 (rejection),
and master `oracleAmm_complete` bundle for `Percolator.OracleAmmMatcher`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### Promise A3: `RequestAmmExit` & `CancelAmmExit` (Ops 3 & 4) -/

theorem oracleAmmExitControlAuthCooldownAndFrame_proved :
    OracleAmmExitControlAuthCooldownAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [oracleAmm_dispatch_eq hB hPos] at hDisp
  have hParse : ∃ ctxV lpV ownV ixS pidV,
      Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
        .ok (ctxV, lpV, ownV, ixS, pidV) (serializeTx c ms sg ixData pid) := by
    rcases hOp with h3 | h4
    · rw [h3] at hDisp
      simp only [beq_self_eq_true, ↓reduceIte] at hDisp
      unfold handleRequestAmmExit at hDisp
      obtain ⟨⟨ctxV, lpV, ownV, ixS, pidV⟩, _, hp, _⟩ := step_bind hDisp
      exact ⟨ctxV, lpV, ownV, ixS, pidV,
        by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
    · rw [h4] at hDisp
      simp only [beq_self_eq_true, ↓reduceIte] at hDisp
      unfold handleCancelAmmExit at hDisp
      obtain ⟨⟨ctxV, lpV, ownV, ixS, pidV⟩, _, hp, _⟩ := step_bind hDisp
      exact ⟨ctxV, lpV, ownV, ixS, pidV,
        by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, lpV, ownV, ixS, pidV, hParse⟩ := hParse
  have hv := hB.valid_input pid
  obtain ⟨_, hLenS, hA0, hA1, hA2, _, hPidEq, hNd0', hNd1', hNd2'⟩ := hv.parseStrict3_ok hParse
  have hLen3 : 3 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
  cases ms with
  | nil => simp at hLen3
  | cons ctx r0 =>
    cases r0 with
    | nil => simp at hLen3
    | cons lpPfl r1 =>
      cases r1 with
      | nil => simp at hLen3
      | cons lpOwner rest =>
        let b := mkBundle3 hB hLen3 hNd0' hNd1' hNd2' (pid := pid)
        have hNd0 : b.nonDup 0 = true := rfl
        have hNd1 : b.nonDup 1 = true := rfl
        have hNd2 : b.nonDup 2 = true := rfl
        change ctxV = b.slotPtr 0 at hA0
        change lpV = b.slotPtr 1 at hA1
        change ownV = b.slotPtr 2 at hA2
        have hInfo0 := b.slot_info hNd0
        have hInfo1 := b.slot_info hNd1
        have hInfo2 := b.slot_info hNd2
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2
        have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hA1856 : AmmOff.size.toNat = 1856 := rfl
        have hPflSz : PflOff.size.toNat = 976 := rfl
        have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
          change (b.slotPtr 0 + 88).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h88]
            omega), h88]
        -- Combine Op 3 and Op 4 common fields + branch-specific postconditions
        have hCommon :
            b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 ∧
            readPubkey b.sPre (ownerPtr (b.slotPtr 0)) = readPubkey b.sPre b.progIdPtr ∧
            b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = AmmOff.size ∧
            b.sPre.readU32 (b.dataPtr 0 + AmmOff.magic) = MAGIC_MRET ∧
            readPubkey b.sPre (keyPtr (b.slotPtr 1)) = readPubkey b.sPre (b.dataPtr 0 + AmmOff.lpPfl) ∧
            readPubkey b.sPre (ownerPtr (b.slotPtr 1)) =
              readPubkey b.sPre (b.dataPtr 0 + AmmOff.percolatorProg) ∧
            b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PflOff.size ∧
            b.sPre.readU32 (b.dataPtr 1 + PflOff.magic) = MAGIC_PORTFOLIO ∧
            b.sPre.readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 ∧
            readPubkey b.sPre (keyPtr (b.slotPtr 2)) = readPubkey b.sPre (b.dataPtr 1 + PflOff.owner) ∧
            (∀ x : Ptr, (b.dataPtr 0).toNat ≤ x.toNat → x.toNat < (b.dataPtr 0).toNat + 312 →
              post.mem x = b.sPre.mem x) ∧
            MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) 1856) ∧
            (byteArrayRead ixData 0 = 3 →
              b.sPre.readU8 (b.dataPtr 0 + AmmOff.paused) = 0 ∧
              b.sPre.readU64 (b.dataPtr 0 + AmmOff.exitRequestSlot) = 0 ∧
              c.slot.toNat + (b.sPre.readU64 (b.dataPtr 0 + AmmOff.cooldownSlots)).toNat < 2 ^ 64 ∧
              post.readU64 (b.dataPtr 0 + AmmOff.exitRequestSlot) = c.slot ∧
              post.readU64 (b.dataPtr 0 + AmmOff.exitUnlockSlot) =
                c.slot + b.sPre.readU64 (b.dataPtr 0 + AmmOff.cooldownSlots) ∧
              post.readU64 (b.dataPtr 0 + AmmOff.lastRewardSlot) = c.slot ∧
              b.sPre.readU64 (b.dataPtr 0 + AmmOff.cumActiveSlots) ≤
                post.readU64 (b.dataPtr 0 + AmmOff.cumActiveSlots)) ∧
            (byteArrayRead ixData 0 = 4 →
              b.sPre.readU64 (b.dataPtr 0 + AmmOff.exitRequestSlot) ≠ 0 ∧
              post.readU64 (b.dataPtr 0 + AmmOff.exitRequestSlot) = 0 ∧
              post.readU64 (b.dataPtr 0 + AmmOff.exitUnlockSlot) = 0 ∧
              post.readU64 (b.dataPtr 0 + AmmOff.startSlot) = c.slot ∧
              post.readU64 (b.dataPtr 0 + AmmOff.lastRewardSlot) = c.slot) := by
          rcases hOp with h3 | h4
          · rw [h3] at hDisp
            simp only [beq_self_eq_true, ↓reduceIte] at hDisp
            obtain ⟨hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner,
              hPau, hEx0, hAddNW, hPReq, hPUnl, hPRew, hPCum, hPres, hFr⟩ :=
              requestExit_svm hParse hDisp (by
                rw [hA0]
                omega) (by
                rw [hA0]
                omega) (by
                show 41 ≤ STACK_MEM_HI.toNat
                decide) (by
                show STACK_MEM_HI - 40 ≠ 0
                decide) (by
                show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
                decide)
            simp only [hA0, hA1, hA2, hPidEq] at hWr hOwn hLen hMag hLpKey hLpOwn hLpLen hLpMag hSig
            simp only [hA0, hA1, hA2] at hOwner hPau hEx0 hAddNW hPReq hPUnl hPRew hPCum hPres hFr
            have hDpEq : dataPtr (b.slotPtr 0) = b.dataPtr 0 := rfl
            rw [hDpEq] at hPres
            exact ⟨hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner,
              fun x h1 h2 => hPres x h1 (by omega), hFr,
              fun _ => ⟨hPau, hEx0, hAddNW, hPReq, hPUnl, hPRew, hPCum⟩,
              fun h4 => absurd (h3.symm.trans h4) (by decide)⟩
          · rw [h4] at hDisp
            simp only [beq_self_eq_true, ↓reduceIte] at hDisp
            obtain ⟨hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner,
              hExNe, hPReq, hPUnl, hPStart, hPRew, hPres, hFr⟩ :=
              cancelExit_svm hParse hDisp (by
                rw [hA0]
                omega) (by
                rw [hA0]
                omega) (by
                show 41 ≤ STACK_MEM_HI.toNat
                decide) (by
                show STACK_MEM_HI - 40 ≠ 0
                decide) (by
                show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
                decide)
            simp only [hA0, hA1, hA2, hPidEq] at hWr hOwn hLen hMag hLpKey hLpOwn hLpLen hLpMag hSig
            simp only [hA0, hA1, hA2] at hOwner hExNe hPReq hPUnl hPStart hPRew hPres hFr
            have hDpEq : dataPtr (b.slotPtr 0) = b.dataPtr 0 := rfl
            rw [hDpEq] at hPres
            exact ⟨hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner,
              hPres, hFr,
              fun h3 => absurd (h4.symm.trans h3) (by decide),
              fun _ => ⟨hExNe, hPReq, hPUnl, hPStart, hPRew⟩⟩
        obtain ⟨hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner,
          hPres312, hFrame, hOp3, hOp4⟩ := hCommon
        have hSz0 : (c.acctOrEmpty ctx.key).data.size = AmmOff.size.toNat := by
          have hE := hInfo0.2.2.2.2.2.2.1.symm.trans hLen
          have hN := congrArg UInt64.toNat hE
          have hL := hB.2.1 ctx (by simp)
          have hRd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
          rw [u64_ofNat_small_toNat (by omega)] at hN
          exact hN
        have hSz1 : (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat := by
          have hE := hInfo1.2.2.2.2.2.2.1.symm.trans hLpLen
          have hN := congrArg UInt64.toNat hE
          have hL := hB.2.1 lpPfl (by simp)
          have hRd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
          rw [u64_ofNat_small_toNat (by omega)] at hN
          exact hN
        have hSz0B : (b.acct 0).data.size = 1856 := hSz0
        have hSz0F : (b.acct ⟨0, by decide⟩).data.size = 1856 := hSz0
        have hSz1B : (b.acct 1).data.size = 976 := hSz1
        have hC0Mag : (readAmmCtx (c.acctOrEmpty ctx.key).data).ret.magic = MAGIC_MRET := by
          change byteArrayReadU32 (b.acct 0).data AmmOff.magic.toNat = MAGIC_MRET
          exact (sPre_readU32_u64 b hNd0 (by
            rw [hSz0B]
            decide)).symm.trans hMag
        have hC0LpPfl : readPubkey b.sPre (b.dataPtr 0 + AmmOff.lpPfl) =
            (readAmmCtx (c.acctOrEmpty ctx.key).data).lpPfl :=
          sPre_readPubkey_u64 b hNd0 (by
            rw [hSz0B]
            decide)
        have hC0Perc : readPubkey b.sPre (b.dataPtr 0 + AmmOff.percolatorProg) =
            (readAmmCtx (c.acctOrEmpty ctx.key).data).percolatorProg :=
          sPre_readPubkey_u64 b hNd0 (by
            rw [hSz0B]
            decide)
        have hP0Mag : (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).magic = MAGIC_PORTFOLIO := by
          change byteArrayReadU32 (b.acct 1).data PflOff.magic.toNat = MAGIC_PORTFOLIO
          exact (sPre_readU32_u64 b hNd1 (by
            rw [hSz1B]
            decide)).symm.trans hLpMag
        have hP0Own : (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).owner = lpOwner.key := by
          change byteArrayReadPubkey (b.acct 1).data PflOff.owner.toNat = lpOwner.key
          exact (sPre_readPubkey_u64 b hNd1 (by
            rw [hSz1B]
            decide)).symm.trans (hOwner.symm.trans hInfo2.2.2.2.1)
        have hFrameM : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) := by
          intro x hx
          apply hFrame x
          rintro (hSt | hIn)
          · exact hx (Or.inl hSt)
          · exact hx (Or.inr ⟨hIn.1, by
              change x.toNat < (b.dataPtr 0).toNat + (c.acctOrEmpty ctx.key).data.size
              rw [hSz0]
              exact hIn.2⟩)
        have hrb := slot0_readback_of_frame b (by decide) hLive hNd0
          (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr) (by
            change 0 < (c.acctOrEmpty ctx.key).data.size
            omega) hFrameM
        let ctx' := (commitTx c (ctx :: lpPfl :: lpOwner :: rest) sg post).acctOrEmpty
          (b.key ⟨0, by decide⟩)
        have hCtxEq : (commitTx c (ctx :: lpPfl :: lpOwner :: rest) sg post).accts ctx.key =
            some ctx' := hrb.lookup
        have hFrameAll : ∀ k, k ≠ ctx.key →
            (commitTx c (ctx :: lpPfl :: lpOwner :: rest) sg post).accts k = c.accts k :=
          fun k hNe => commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrameM hNe
        rw [runOracleAmm, hChain]
        refine ⟨ctx, lpPfl, lpOwner, rest, ctx', rfl,
          hInfo0.2.2.2.2.2.2.2.2.1.mp hWr,
          hInfo0.2.2.2.2.1.symm.trans (hOwn.trans b.lift_progId),
          hC0Mag,
          hInfo1.2.2.2.1.symm.trans (hLpKey.trans hC0LpPfl),
          hInfo1.2.2.2.2.1.symm.trans (hLpOwn.trans hC0Perc),
          hSz1, hP0Mag, hInfo2.2.2.2.2.2.2.2.1.mp hSig, hP0Own.symm, hCtxEq, hrb.owner_eq,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFrameAll⟩
        · change byteArrayReadU32 ctx'.data AmmOff.magic.toNat = MAGIC_MRET
          rw [amm_pres_u32 b hNd0 hSz0 hrb (off := AmmOff.magic) (by decide) (by omega)
            (fun x h1 h2 => hPres312 x (by
              change (b.dataPtr 0).toNat + 0 ≤ _ at h1
              omega) (by
              change _ < (b.dataPtr 0).toNat + 0 + 4 at h2
              omega))]
          exact hC0Mag
        · exact amm_pres_pubkey b hNd0 hSz0 hrb (off := AmmOff.lpPfl) (by decide) (by omega)
            (fun x h1 h2 => hPres312 x (by
              change (b.dataPtr 0).toNat + 80 ≤ _ at h1
              omega) (by
              change _ < (b.dataPtr 0).toNat + 80 + 32 at h2
              omega))
        · exact amm_pres_pubkey b hNd0 hSz0 hrb (off := AmmOff.dex) (by decide) (by omega)
            (fun x h1 h2 => hPres312 x (by
              change (b.dataPtr 0).toNat + 112 ≤ _ at h1
              omega) (by
              change _ < (b.dataPtr 0).toNat + 112 + 32 at h2
              omega))
        · exact amm_pres_pubkey b hNd0 hSz0 hrb (off := AmmOff.percolatorProg) (by decide) (by omega)
            (fun x h1 h2 => hPres312 x (by
              change (b.dataPtr 0).toNat + 272 ≤ _ at h1
              omega) (by
              change _ < (b.dataPtr 0).toNat + 272 + 32 at h2
              omega))
        · exact amm_pres_u8 b hNd0 hSz0 hrb (off := AmmOff.allowedCount) (by decide) (hPres312 _ (by
            have hA : (b.dataPtr 0 + AmmOff.allowedCount).toNat = (b.dataPtr 0).toNat + 169 :=
              u64_add_toNat_noWrap (by
                change (b.dataPtr 0).toNat + 169 < 2 ^ 64
                omega)
            omega) (by
            have hA : (b.dataPtr 0 + AmmOff.allowedCount).toNat = (b.dataPtr 0).toNat + 169 :=
              u64_add_toNat_noWrap (by
                change (b.dataPtr 0).toNat + 169 < 2 ^ 64
                omega)
            omega))
        · exact amm_pres_u64 b hNd0 hSz0 hrb (off := AmmOff.cooldownSlots) (by decide) (by omega)
            (fun x h1 h2 => hPres312 x (by
              change (b.dataPtr 0).toNat + 304 ≤ _ at h1
              omega) (by
              change _ < (b.dataPtr 0).toNat + 304 + 8 at h2
              omega))
        · exact amm_pres_u8 b hNd0 hSz0 hrb (off := AmmOff.paused) (by decide) (hPres312 _ (by
            have hA : (b.dataPtr 0 + AmmOff.paused).toNat = (b.dataPtr 0).toNat + 168 :=
              u64_add_toNat_noWrap (by
                change (b.dataPtr 0).toNat + 168 < 2 ^ 64
                omega)
            omega) (by
            have hA : (b.dataPtr 0 + AmmOff.paused).toNat = (b.dataPtr 0).toNat + 168 :=
              u64_add_toNat_noWrap (by
                change (b.dataPtr 0).toNat + 168 < 2 ^ 64
                omega)
            omega))
        · intro h3
          obtain ⟨hPau, hEx0, hAddNW, hPReq, hPUnl, hPRew, hPCum⟩ := hOp3 h3
          have hC0Pau : b.sPre.readU8 (b.dataPtr 0 + AmmOff.paused) =
              (readAmmCtx (c.acctOrEmpty ctx.key).data).paused :=
            sPre_readU8_u64 b hNd0 (by
              rw [hSz0B]
              decide)
          have hC0Ex : b.sPre.readU64 (b.dataPtr 0 + AmmOff.exitRequestSlot) =
              (readAmmCtx (c.acctOrEmpty ctx.key).data).exitRequestSlot :=
            sPre_readU64_u64 b hNd0 (by
              rw [hSz0B]
              decide)
          have hC0Cd : b.sPre.readU64 (b.dataPtr 0 + AmmOff.cooldownSlots) =
              (readAmmCtx (c.acctOrEmpty ctx.key).data).cooldownSlots :=
            sPre_readU64_u64 b hNd0 (by
              rw [hSz0B]
              decide)
          have hC0Cum : b.sPre.readU64 (b.dataPtr 0 + AmmOff.cumActiveSlots) =
              (readAmmCtx (c.acctOrEmpty ctx.key).data).cumActiveSlots :=
            sPre_readU64_u64 b hNd0 (by
              rw [hSz0B]
              decide)
          refine ⟨hC0Pau ▸ hPau, hC0Ex ▸ hEx0, hC0Cd ▸ hAddNW, ?_, ?_, ?_, ?_⟩
          · change byteArrayReadU64 ctx'.data AmmOff.exitRequestSlot.toNat = c.slot
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPReq
          · change byteArrayReadU64 ctx'.data AmmOff.exitUnlockSlot.toNat = _
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hC0Cd ▸ hPUnl
          · change byteArrayReadU64 ctx'.data AmmOff.lastRewardSlot.toNat = c.slot
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPRew
          · change _ ≤ byteArrayReadU64 ctx'.data AmmOff.cumActiveSlots.toNat
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hC0Cum ▸ hPCum
        · intro h4
          obtain ⟨hExNe, hPReq, hPUnl, hPStart, hPRew⟩ := hOp4 h4
          have hC0Ex : b.sPre.readU64 (b.dataPtr 0 + AmmOff.exitRequestSlot) =
              (readAmmCtx (c.acctOrEmpty ctx.key).data).exitRequestSlot :=
            sPre_readU64_u64 b hNd0 (by
              rw [hSz0B]
              decide)
          refine ⟨hC0Ex ▸ hExNe, ?_, ?_, ?_, ?_⟩
          · change byteArrayReadU64 ctx'.data AmmOff.exitRequestSlot.toNat = 0
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPReq
          · change byteArrayReadU64 ctx'.data AmmOff.exitUnlockSlot.toNat = 0
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPUnl
          · change byteArrayReadU64 ctx'.data AmmOff.startSlot.toNat = c.slot
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPStart
          · change byteArrayReadU64 ctx'.data AmmOff.lastRewardSlot.toNat = c.slot
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPRew
        · intro i hi
          unfold readAmmAllowed
          have h8L : MAX_LEGS.toNat = 8 := rfl
          have h176 : AmmOff.allowedMarkets.toNat = 176 := rfl
          have hO : (UInt64.ofNat (176 + i * 8)).toNat = 176 + i * 8 :=
            u64_ofNat_small_toNat (by omega)
          have hPres := amm_pres_u64 b hNd0 hSz0 hrb (off := UInt64.ofNat (176 + i * 8))
            (by omega) (by omega) (fun x h1 h2 => hPres312 x (by omega) (by omega))
          rw [hO] at hPres
          exact hPres

/-! ### Promise A4: Rejection on Bad Auth, Bad Portfolio/Leg Count, Bad Exit State, or Unknown Op -/

theorem oracleAmmRejectsBadAuthOrInvalidOp_proved :
    OracleAmmRejectsBadAuthOrInvalidOp := by
  intro c pid ms sg ixData hB hPos hBad
  have hFalse : oracleAmmOk c pid ms sg ixData = false := by
    cases hRun : oracleAmmOk c pid ms sg ixData with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hRun
      rw [oracleAmm_dispatch_eq hB hPos] at hDisp
      have hNextRo : ∀ (p : Ptr) (s : SvmState) (r : Ptr) (s' : SvmState),
          AccountView.nextCursor p s = .ok r s' → s' = s := by
        intro p s r s' h
        unfold AccountView.nextCursor at h
        obtain ⟨_, _, h1, h⟩ := step_bind h
        cases h1
        split at h
        · obtain ⟨_, _, h2, h⟩ := step_bind h
          cases h2
          cases h
          rfl
        · cases h
          rfl
      have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hStackHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have hRd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rcases hBad with ⟨hOp, hNoSig⟩ | ⟨hOp, hQBad⟩ | ⟨hOp, hE3Bad⟩ | ⟨hOp, hE4Bad⟩ |
          ⟨hNe0, hNe2, hNe3, hNe4⟩
      · -- Op 0: ctx must be a signer
        rw [hOp] at hDisp
        simp only [beq_self_eq_true, ↓reduceIte] at hDisp
        unfold handleInitOracleAmm at hDisp
        have hP0 := parseIxOnly_of_bounds hB (pid := pid)
        obtain ⟨⟨nV, ctxV, ixV, pidV⟩, s1, hp, hDisp⟩ := step_bind hDisp
        cases hP0.symm.trans hp
        obtain ⟨_, s2, hr, hDisp⟩ := step_bind hDisp
        obtain ⟨hN6, rfl⟩ := require_ok hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hN6
        have hLenMs : 6 ≤ ms.length := by
          have h1 := UInt64.le_iff_toNat_le.mp hN6.1
          have hMs := msLen_toNat_of_bounds hB
          have h6 : (6 : UInt64).toNat = 6 := rfl
          omega
        obtain ⟨lpV, s3, hn1, hDisp⟩ := step_bind hDisp
        rw [hNextRo _ _ _ _ hn1] at hDisp
        obtain ⟨ppV, s4, hn2, hDisp⟩ := step_bind hDisp
        rw [hNextRo _ _ _ _ hn2] at hDisp
        obtain ⟨f0V, s5, hn3, hDisp⟩ := step_bind hDisp
        rw [hNextRo _ _ _ _ hn3] at hDisp
        obtain ⟨m0, _, hm0, hDisp⟩ := step_bind hDisp
        have hM0Eq := (SvmStep.ok.inj hm0).1
        rw [(SvmStep.ok.inj hm0).2.symm] at hDisp
        obtain ⟨m1, _, hm1, hDisp⟩ := step_bind hDisp
        rw [(SvmStep.ok.inj hm1).2.symm] at hDisp
        obtain ⟨m2, _, hm2, hDisp⟩ := step_bind hDisp
        rw [(SvmStep.ok.inj hm2).2.symm] at hDisp
        obtain ⟨_, _, hnd, hDisp⟩ := step_bind hDisp
        obtain ⟨hNdB, rfl⟩ := require_ok hnd
        simp only [Bool.and_eq_true, beq_iff_eq] at hNdB
        obtain ⟨sigV, _, hsig, hDisp⟩ := step_bind hDisp
        have hSigV := (SvmStep.ok.inj hsig).1
        rw [(SvmStep.ok.inj hsig).2.symm] at hDisp
        obtain ⟨_, _, hsigR, _⟩ := step_bind hDisp
        obtain ⟨hSigT, _⟩ := require_ok hsigR
        cases ms with
        | nil => simp at hLenMs
        | cons ctx rest =>
          have hNd0Spec : ((txAccSpecs c (ctx :: rest) sg)[0]'(by
              rw [txAccSpecs_length]
              exact Nat.zero_lt_succ _)).isDup = false :=
            nonDup_of_marker hB (by
              rw [txAccSpecs_length]
              exact Nat.zero_lt_succ _) (hM0Eq.trans hNdB.1.1)
          let b := mkBundle1 hB (by omega) hNd0Spec (pid := pid)
          have hInfo0 := b.slot_info (i := 0) rfl
          dsimp only [Fin.val_zero] at hInfo0
          have hSigNe : b.sPre.mem (b.slotPtr 0 + ABI.accIsSignerOffset) ≠ 0 := by
            have hBne : (b.sPre.readU8 (b.slotPtr 0 + ABI.accIsSignerOffset) != 0) = true :=
              hSigV ▸ hSigT
            exact bne_iff_ne.mp hBne
          exact hNoSig ctx rest rfl (hInfo0.2.2.2.2.2.2.2.1.mp hSigNe)
      · -- Op 2: ix[1] == 1 and lpPfl.key == c0.lpPfl
        rw [hOp] at hDisp
        simp only [beq_self_eq_true, ↓reduceIte] at hDisp
        have hParse : ∃ ctxV feedV lpV ixS pidV,
            Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
              .ok (ctxV, feedV, lpV, ixS, pidV) (serializeTx c ms sg ixData pid) := by
          unfold handleOracleAmmQuote at hDisp
          obtain ⟨⟨ctxV, feedV, lpV, ixS, pidV⟩, _, hp, _⟩ := step_bind hDisp
          exact ⟨ctxV, feedV, lpV, ixS, pidV,
            by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
        obtain ⟨ctxV, feedV, lpV, ixS, pidV, hParse⟩ := hParse
        obtain ⟨_, hLenS, hA0, hA1, hA2, hIxEq, _, hNd0', hNd1', hNd2'⟩ :=
          (hB.valid_input pid).parseStrict3_ok hParse
        have hLen3 : 3 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
        cases ms with
        | nil => simp at hLen3
        | cons ctx r0 =>
          cases r0 with
          | nil => simp at hLen3
          | cons feedAcc r1 =>
            cases r1 with
            | nil => simp at hLen3
            | cons lpPfl rest =>
              let b := mkBundle3 hB hLen3 hNd0' hNd1' hNd2' (pid := pid)
              have hNd0 : b.nonDup 0 = true := rfl
              have hNd2 : b.nonDup 2 = true := rfl
              change ctxV = b.slotPtr 0 at hA0
              change feedV = b.slotPtr 1 at hA1
              change lpV = b.slotPtr 2 at hA2
              have hInfo0 := b.slot_info hNd0
              have hInfo1 := b.slot_info (i := 1) rfl
              have hInfo2 := b.slot_info hNd2
              dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2
              have hFeedK : (keyPtr feedV).toNat = (b.slotPtr 1).toNat + 8 := by
                rw [hA1]
                change (b.slotPtr 1 + 8).toNat = _
                rw [u64_add_toNat_noWrap (by
                  rw [h8]
                  omega), h8]
              have hFeedO : (ownerPtr feedV).toNat = (b.slotPtr 1).toNat + 40 := by
                rw [hA1]
                change (b.slotPtr 1 + 40).toNat = _
                rw [u64_add_toNat_noWrap (by
                  rw [h40]
                  omega), h40]
              obtain ⟨_, hIx80, _, _, hLen, _, hK1, _, _, _, _, _, _, _, _, _, _, _, _, hLpKey, _⟩ :=
                quoteOracleAmm_svm hParse hDisp (by
                  rw [hA0]
                  omega) (by
                  rw [hA0]
                  omega) (by omega) (by omega) (by omega) (by omega) (by
                  show 384 ≤ STACK_MEM_HI.toNat
                  decide) (by
                  show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
                  decide)
              rcases hQBad with ⟨hIx2, hNe1⟩ | hLpNe
              · have hIxPtrEq : ixS.ptr = afterAccsPtr ACC_MEM_LO
                    (txAccSpecs c (ctx :: feedAcc :: lpPfl :: rest) sg) + 8 := by
                  rw [hIxEq]
                have hIx1 : byteArrayRead ixData 1 = 1 := by
                  have hR := ixByte_u64 hB (pid := pid) (off := 1) (by
                    change 1 < ixData.size
                    omega)
                  rw [← hIxPtrEq] at hR
                  exact hR.symm.trans hK1
                exact hNe1 hIx1
              · have hSz0 : (c.acctOrEmpty ctx.key).data.size = AmmOff.size.toNat := by
                  rw [hA0] at hLen
                  have hN := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hLen)
                  have hL := hB.2.1 ctx (by simp)
                  rw [u64_ofNat_small_toNat (by omega)] at hN
                  exact hN
                have hSz0B : (b.acct 0).data.size = 1856 := hSz0
                rw [hA0, hA2] at hLpKey
                have hC0Lp : readPubkey b.sPre (b.dataPtr 0 + AmmOff.lpPfl) =
                    (readAmmCtx (c.acctOrEmpty ctx.key).data).lpPfl :=
                  sPre_readPubkey_u64 b hNd0 (by
                    rw [hSz0B]
                    decide)
                exact hLpNe ctx feedAcc lpPfl rest rfl
                  (hInfo2.2.2.2.1.symm.trans (hLpKey.trans hC0Lp))
      · -- Op 3: lpOwner signer, lpOwner == p0.owner, exitRequestSlot == 0
        rw [hOp] at hDisp
        simp only [beq_self_eq_true, ↓reduceIte] at hDisp
        have hParse : ∃ ctxV lpV ownV ixS pidV,
            Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
              .ok (ctxV, lpV, ownV, ixS, pidV) (serializeTx c ms sg ixData pid) := by
          unfold handleRequestAmmExit at hDisp
          obtain ⟨⟨ctxV, lpV, ownV, ixS, pidV⟩, _, hp, _⟩ := step_bind hDisp
          exact ⟨ctxV, lpV, ownV, ixS, pidV,
            by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
        obtain ⟨ctxV, lpV, ownV, ixS, pidV, hParse⟩ := hParse
        obtain ⟨_, hLenS, hA0, hA1, hA2, _, _, hNd0', hNd1', hNd2'⟩ :=
          (hB.valid_input pid).parseStrict3_ok hParse
        have hLen3 : 3 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
        cases ms with
        | nil => simp at hLen3
        | cons ctx r0 =>
          cases r0 with
          | nil => simp at hLen3
          | cons lpPfl r1 =>
            cases r1 with
            | nil => simp at hLen3
            | cons lpOwner rest =>
              let b := mkBundle3 hB hLen3 hNd0' hNd1' hNd2' (pid := pid)
              have hNd0 : b.nonDup 0 = true := rfl
              have hNd1 : b.nonDup 1 = true := rfl
              have hNd2 : b.nonDup 2 = true := rfl
              change ctxV = b.slotPtr 0 at hA0
              change lpV = b.slotPtr 1 at hA1
              change ownV = b.slotPtr 2 at hA2
              have hInfo0 := b.slot_info hNd0
              have hInfo1 := b.slot_info hNd1
              have hInfo2 := b.slot_info hNd2
              dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2
              obtain ⟨_, _, hLen, _, _, _, hLpLen, _, hOwnSig, hOwnEq, _, hEx0, _⟩ :=
                requestExit_svm hParse hDisp (by
                  rw [hA0]
                  omega) (by
                  rw [hA0]
                  omega) (by
                  show 41 ≤ STACK_MEM_HI.toNat
                  decide) (by
                  show STACK_MEM_HI - 40 ≠ 0
                  decide) (by
                  show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
                  decide)
              simp only [hA0, hA1, hA2] at hLen hLpLen hOwnSig hOwnEq hEx0
              have hSz0 : (c.acctOrEmpty ctx.key).data.size = AmmOff.size.toNat := by
                have hN := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hLen)
                have hL := hB.2.1 ctx (by simp)
                rw [u64_ofNat_small_toNat (by omega)] at hN
                exact hN
              have hSz1 : (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat := by
                have hN := congrArg UInt64.toNat (hInfo1.2.2.2.2.2.2.1.symm.trans hLpLen)
                have hL := hB.2.1 lpPfl (by simp)
                rw [u64_ofNat_small_toNat (by omega)] at hN
                exact hN
              have hSz0B : (b.acct 0).data.size = 1856 := hSz0
              have hSz1B : (b.acct 1).data.size = 976 := hSz1
              have hSigIn : lpOwner.key ∈ sg := hInfo2.2.2.2.2.2.2.2.1.mp hOwnSig
              have hOwnMatch : lpOwner.key =
                  (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).owner :=
                hInfo2.2.2.2.1.symm.trans (hOwnEq.trans (sPre_readPubkey_u64 b hNd1 (by
                  rw [hSz1B]
                  decide)))
              have hEx0' : (readAmmCtx (c.acctOrEmpty ctx.key).data).exitRequestSlot = 0 :=
                (sPre_readU64_u64 b hNd0 (by
                  rw [hSz0B]
                  decide)).symm.trans hEx0
              rcases hE3Bad ctx lpPfl lpOwner rest rfl with hN | hN | hN
              · exact hN hSigIn
              · exact hN hOwnMatch
              · exact hN hEx0'
      · -- Op 4: lpOwner signer, lpOwner == p0.owner, exitRequestSlot ≠ 0
        rw [hOp] at hDisp
        simp only [beq_self_eq_true, ↓reduceIte] at hDisp
        have hParse : ∃ ctxV lpV ownV ixS pidV,
            Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
              .ok (ctxV, lpV, ownV, ixS, pidV) (serializeTx c ms sg ixData pid) := by
          unfold handleCancelAmmExit at hDisp
          obtain ⟨⟨ctxV, lpV, ownV, ixS, pidV⟩, _, hp, _⟩ := step_bind hDisp
          exact ⟨ctxV, lpV, ownV, ixS, pidV,
            by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
        obtain ⟨ctxV, lpV, ownV, ixS, pidV, hParse⟩ := hParse
        obtain ⟨_, hLenS, hA0, hA1, hA2, _, _, hNd0', hNd1', hNd2'⟩ :=
          (hB.valid_input pid).parseStrict3_ok hParse
        have hLen3 : 3 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
        cases ms with
        | nil => simp at hLen3
        | cons ctx r0 =>
          cases r0 with
          | nil => simp at hLen3
          | cons lpPfl r1 =>
            cases r1 with
            | nil => simp at hLen3
            | cons lpOwner rest =>
              let b := mkBundle3 hB hLen3 hNd0' hNd1' hNd2' (pid := pid)
              have hNd0 : b.nonDup 0 = true := rfl
              have hNd1 : b.nonDup 1 = true := rfl
              have hNd2 : b.nonDup 2 = true := rfl
              change ctxV = b.slotPtr 0 at hA0
              change lpV = b.slotPtr 1 at hA1
              change ownV = b.slotPtr 2 at hA2
              have hInfo0 := b.slot_info hNd0
              have hInfo1 := b.slot_info hNd1
              have hInfo2 := b.slot_info hNd2
              dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2
              obtain ⟨_, _, hLen, _, _, _, hLpLen, _, hOwnSig, hOwnEq, hExNe, _⟩ :=
                cancelExit_svm hParse hDisp (by
                  rw [hA0]
                  omega) (by
                  rw [hA0]
                  omega) (by
                  show 41 ≤ STACK_MEM_HI.toNat
                  decide) (by
                  show STACK_MEM_HI - 40 ≠ 0
                  decide) (by
                  show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
                  decide)
              simp only [hA0, hA1, hA2] at hLen hLpLen hOwnSig hOwnEq hExNe
              have hSz0 : (c.acctOrEmpty ctx.key).data.size = AmmOff.size.toNat := by
                have hN := congrArg UInt64.toNat (hInfo0.2.2.2.2.2.2.1.symm.trans hLen)
                have hL := hB.2.1 ctx (by simp)
                rw [u64_ofNat_small_toNat (by omega)] at hN
                exact hN
              have hSz1 : (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat := by
                have hN := congrArg UInt64.toNat (hInfo1.2.2.2.2.2.2.1.symm.trans hLpLen)
                have hL := hB.2.1 lpPfl (by simp)
                rw [u64_ofNat_small_toNat (by omega)] at hN
                exact hN
              have hSz0B : (b.acct 0).data.size = 1856 := hSz0
              have hSz1B : (b.acct 1).data.size = 976 := hSz1
              have hSigIn : lpOwner.key ∈ sg := hInfo2.2.2.2.2.2.2.2.1.mp hOwnSig
              have hOwnMatch : lpOwner.key =
                  (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).owner :=
                hInfo2.2.2.2.1.symm.trans (hOwnEq.trans (sPre_readPubkey_u64 b hNd1 (by
                  rw [hSz1B]
                  decide)))
              have hExNe' : (readAmmCtx (c.acctOrEmpty ctx.key).data).exitRequestSlot ≠ 0 :=
                fun h0 => hExNe ((sPre_readU64_u64 b hNd0 (by
                  rw [hSz0B]
                  decide)).trans h0)
              rcases hE4Bad ctx lpPfl lpOwner rest rfl with hN | hN | hN
              · exact hN hSigIn
              · exact hN hOwnMatch
              · exact hExNe' hN
      · -- Unknown op
        simp only [beq_iff_eq, hNe0, hNe2, hNe3, hNe4, ↓reduceIte] at hDisp
        cases hDisp
  cases hRun : Percolator.OracleAmmMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ixData pid) with
  | ok u post =>
    cases u
    have hT := exec_ok_iff_dispatch.mpr ⟨post, hRun⟩
    exact absurd hT (by
      unfold oracleAmmOk at hFalse
      rw [hFalse]
      decide)
  | err e post =>
    exact exec_err_result hRun

/-- Master bundle proof for `Percolator.OracleAmmMatcher` (4 universal promises + 4 `*NV`). -/
theorem oracleAmmQuoteAuthRiskReturnAndFrameNV_proved :
    OracleAmmQuoteAuthRiskReturnAndFrameNV :=
  oracleAmmQuoteAuthRiskReturnAndFrameNV_of_a2 oracleAmmQuoteAuthRiskReturnAndFrame_proved

theorem oracleAmm_complete : OracleAmmPromises :=
  ⟨oracleAmmInitPinsPortfolioMarketsAndFrame_proved,
   oracleAmmInitPinsPortfolioMarketsAndFrameNV_proved,
   oracleAmmQuoteAuthRiskReturnAndFrame_proved,
   oracleAmmQuoteAuthRiskReturnAndFrameNV_proved,
   oracleAmmExitControlAuthCooldownAndFrame_proved,
   oracleAmmExitControlAuthCooldownAndFrameNV_proved,
   oracleAmmRejectsBadAuthOrInvalidOp_proved,
   oracleAmmRejectsBadAuthOrInvalidOpNV_of_reject oracleAmmRejectsBadAuthOrInvalidOp_proved⟩

end Percolator.Matchers.Proofs
