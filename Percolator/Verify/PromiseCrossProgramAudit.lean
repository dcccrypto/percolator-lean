/-
  Percolator.Verify.PromiseCrossProgramAudit — Proves the cross-program user-facing audit promises
  in `Percolator.Audit.CrossProgramCustody` (`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`
  and concrete non-vacuity witness `InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV`) over
  REAL compiled `InsuranceModule.dispatch → Core.dispatch → SPL Token v1`, plus the multi-program
  trace Core C13 preservation corollary `percolator6_multiProg_preserves_c13` (ZERO `CoreRely` in
  `progAdm`, arbitrary `0 ≤ vNav ≤ userCash`).
-/
import Percolator.Audit.CrossProgramCustody
import Percolator.Verify.Promise6ProgLinkedCpi
import Percolator.Verify.Promise6ProgCompiledRefinement
import Percolator.Insurance.Abi.InsuranceCpi

set_option autoImplicit false
namespace Percolator.Verify.PromiseCrossProgramAudit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerCpiWriteback
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.Verify.OpContractAuto LeanSVM.Verify.ExitViewAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Audit
open Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.Abi
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCrossProgram6
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgLinkedCpi
open Percolator.Verify.Promise6ProgCompiledRefinement Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseInsBufDelayedExitFwd Percolator.Verify.PromiseInsBufWithdrawFwd
open Percolator.Verify.PromiseInsBufWithdrawCpi Percolator.Verify.PromiseDelayedExitFwdKit

/-! ## 1. Instruction-byte & view alignment lemmas -/

private theorem byteArrayRead_mk_list {l : List UInt8} {i : Nat} (hi : i < l.length) :
    byteArrayRead ⟨⟨l⟩⟩ i = l[i]'hi := by
  have hSz : (⟨⟨l⟩⟩ : ByteArray).size = l.length := rfl
  rw [byteArrayRead, dite_eq_left (by omega)]
  rfl

private theorem u64ToLeBytes_len (v : UInt64) : (u64ToLeBytes v).length = 8 := rfl

private theorem byteArrayReadU64_eq_of_eq8 {a b : ByteArray} {off : Nat}
    (h : ∀ j < 8, byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  unfold byteArrayReadU64 byteArrayReadU32
  simp only [Nat.add_zero, Nat.add_assoc] at h0 ⊢
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem byteArrayReadU64_withdrawIxMin_req (req minOut : UInt64) :
    byteArrayReadU64 ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩ 1 = req := by
  let ix : ByteArray := ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩
  let ba0 : ByteArray := ⟨Array.replicate 17 0⟩
  have hPatch : byteArrayReadU64 (patch ba0 1 (u64ToLeBytes req)) 1 = req :=
    Contract.byteArrayReadU64_patch_u64 (by decide)
  refine Eq.trans ?_ hPatch
  apply byteArrayReadU64_eq_of_eq8
  intro j hj
  have hLen : ([2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut).length = 17 := by
    simp [u64ToLeBytes]
  have hLhs : byteArrayRead ix (1 + j) = (u64ToLeBytes req)[j]'(by
      rw [u64ToLeBytes_len]
      exact hj) := by
    rw [byteArrayRead_mk_list (by
      rw [hLen]
      omega)]
    have hIdx : 1 + j = j + 1 := Nat.add_comm 1 j
    simp only [hIdx, List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by
      rw [u64ToLeBytes_len]
      exact hj)]
  have hRhs : byteArrayRead (patch ba0 1 (u64ToLeBytes req)) (1 + j) = (u64ToLeBytes req)[j]'(by
      rw [u64ToLeBytes_len]
      exact hj) := by
    have hPb := patch_byte (a := ba0) (i := 1) (j := 1 + j) (v := u64ToLeBytes req) (by
      show 1 + j < 17
      omega)
    have hSub : 1 + j - 1 = j := by omega
    have hLt : j < (u64ToLeBytes req).length := by
      rw [u64ToLeBytes_len]
      exact hj
    simpa [hSub, List.getElem?_eq_getElem hLt] using hPb
  dsimp only [ix] at hLhs
  exact hLhs.trans hRhs.symm

private theorem byteArrayReadU64_withdrawIxMin_min (req minOut : UInt64) :
    byteArrayReadU64 ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩ 9 = minOut := by
  let ix : ByteArray := ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩
  let ba0 : ByteArray := ⟨Array.replicate 17 0⟩
  have hPatch : byteArrayReadU64 (patch ba0 9 (u64ToLeBytes minOut)) 9 = minOut :=
    Contract.byteArrayReadU64_patch_u64 (by decide)
  refine Eq.trans ?_ hPatch
  apply byteArrayReadU64_eq_of_eq8
  intro j hj
  have hLen : ([2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut).length = 17 := by
    simp [u64ToLeBytes]
  have hLhs : byteArrayRead ix (9 + j) = (u64ToLeBytes minOut)[j]'(by
      rw [u64ToLeBytes_len]
      exact hj) := by
    rw [byteArrayRead_mk_list (by
      rw [hLen]
      omega)]
    have hPreLen : ([2] ++ u64ToLeBytes req).length = 9 := by
      simp [u64ToLeBytes]
    rw [List.getElem_append_right (by omega)]
    simp only [hPreLen, Nat.add_sub_cancel_left]
  have hRhs : byteArrayRead (patch ba0 9 (u64ToLeBytes minOut)) (9 + j) = (u64ToLeBytes minOut)[j]'(by
      rw [u64ToLeBytes_len]
      exact hj) := by
    have hPb := patch_byte (a := ba0) (i := 9) (j := 9 + j) (v := u64ToLeBytes minOut) (by
      show 9 + j < 17
      omega)
    have hSub : 9 + j - 9 = j := by omega
    have hLt : j < (u64ToLeBytes minOut).length := by
      rw [u64ToLeBytes_len]
      exact hj
    simpa [hSub, List.getElem?_eq_getElem hLt] using hPb
  dsimp only [ix] at hLhs
  exact hLhs.trans hRhs.symm

private theorem matching_eq_insMktMatchesPool (c : Chain) (pool mkt : Pubkey) :
    matching c pool mkt = insMktMatchesPool c pool mkt := by
  rfl

private theorem withdrawCash_eq_insWithdrawCash (c : Chain) (pool mkt : Pubkey) :
    withdrawCash c pool mkt = insWithdrawCash c pool mkt := by
  unfold withdrawCash insWithdrawCash
  rw [matching_eq_insMktMatchesPool]
  by_cases hM : insMktMatchesPool c pool mkt = true
  · simp only [hM, ↓reduceIte]
    change byteArrayReadU64 (c.acctOrEmpty mkt).data
        (poolCashOff (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind).toNat =
      if (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind == 0 then
        (Market.readBytes (c.acctOrEmpty mkt).data).insurance
      else (Market.readBytes (c.acctOrEmpty mkt).data).buffer
    unfold poolCashOff
    by_cases hk : (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind = 0
    · simp [hk, Market.readBytes]
    · simp [hk, Market.readBytes]
  · simp [hM]

private theorem floorMulDiv_eq_floorMulDivNat (a b d : Nat) :
    MathSpecs.floorMulDiv a b d = floorMulDivNat a b d := by
  unfold MathSpecs.floorMulDiv floorMulDivNat
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd]

private theorem withdrawPayout_eq_insWithdrawPayout (c : Chain) (pool receipt mkt : Pubkey)
    (req minOut : UInt64) :
    withdrawPayout c pool receipt mkt ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩ =
      insWithdrawPayout c pool receipt mkt req := by
  unfold withdrawPayout withdrawLivePayout withdrawCapLimit insWithdrawPayout
  have hReq : ixReq ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩ = req :=
    byteArrayReadU64_withdrawIxMin_req req minOut
  rw [hReq, withdrawCash_eq_insWithdrawCash, floorMulDiv_eq_floorMulDivNat,
    floorMulDiv_eq_floorMulDivNat]
  rfl

private theorem concreteIsOffCurvePda_of_bytes {pk : Pubkey}
    (h : LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes pk) = true) :
    ConcreteIsOffCurvePda pk := by
  unfold ConcreteIsOffCurvePda ed25519IsOffCurve
  rw [ed25519IsOnCurve_eq_isOnCurveBytes]
  exact h

/-! ## 2. Proof of `Percolator.Audit.InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim` -/

/-- Full-detail bridge proving all 8 post-state facts plus `LinkedInsWithdrawPre`
    from `dexBucketVaultSolvent` and `InsWithdrawCorePreReady`. -/
theorem insuranceWithdrawLinkedCoreCpi_full
    (c : Chain) (pid core pool receipt owner dex mkt dest mint vault tok : Pubkey)
    (tail : List TxAccMeta) (sg : List Pubkey) (req minOut pay : UInt64)
    (hC13 : dexBucketVaultSolvent c core dex vault)
    (hPre : InsWithdrawCorePreReady c pid core pool receipt owner dex mkt dest mint vault tok
      tail sg req minOut pay) :
    let ms := insWithdrawLinkedMetas pool receipt owner dex mkt dest mint vault tok core tail
    let ix : ByteArray := ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩
    let cpi := coreLinkedCpiRuntime pid core
    let c' := runInsLinked c pid core ms sg ix cpi
    insLinkedOk c pid core ms sg ix cpi = true ∧
    dexBucketVaultSolvent c' core dex vault ∧
    (InsPoolView.readBytes (c'.acctOrEmpty pool).data).totalShares =
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares - req ∧
    (InsReceiptView.readBytes (c'.acctOrEmpty receipt).data).shares =
      (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares - req ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
    (Dex.readBytes (c'.acctOrEmpty dex).data).vaultBalance =
      (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - pay ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - pay ∧
    (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay ∧
    (∀ w0 : TypedWorld, w0.progId = core → w0.dexKey = dex → w0.vaultKey = vault →
      pid ≠ w0.progId → pid ≠ Pubkey.zero → w0.progId ≠ splTokenProgId →
      LinkedInsWithdrawPre w0 pid c ms sg ix cpi [pubkeyToBytes core]) := by
  intro ms ix cpi c'
  let w : WithdrawShape := { extra := tail }
  have hMs : ms = PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt dest mint
      vault tok core w := rfl
  let S : StrictInput.Prefix 10 c
      (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt dest mint vault tok core w)
      sg ix pid := StrictInput.Prefix.ofLocal 10 hPre.setup
  have hTag : byteArrayRead ix 0 = 2 := rfl
  have hIxSz : ix.size = 17 := by
    simp [ix, ByteArray.size, u64ToLeBytes]
  have hIxReq : ixReq ix = req := byteArrayReadU64_withdrawIxMin_req req minOut
  have hIxMin : withdrawMinPayout ix = minOut := by
    unfold withdrawMinPayout
    rw [ite_eq_left (hIxSz ▸ Nat.le_refl 17)]
    exact byteArrayReadU64_withdrawIxMin_min req minOut
  have hPayEq : withdrawPayout c pool receipt mkt ix = pay :=
    (withdrawPayout_eq_insWithdrawPayout c pool receipt mkt req minOut).trans hPre.payVal.1.symm
  have hD := distinct10_of_prefix S
  obtain ⟨hPMag, hPCore, hPDex, hPMkt, hPMint, hPNz, hPCurve, hPPda⟩ := hPre.poolPda
  obtain ⟨hROwn, hRSz, hRMag, hRPool, hROwner, hReqPos, hReqLe, hShLe, hCdOk, hDelOk⟩ := hPre.recReady
  obtain ⟨hMOwn, hMNonExec, hMSz, hMMag, hMDex, hMId, hMAuth⟩ := hPre.mktReady
  obtain ⟨hDNonExec, hDMint, hDTot, hDBal, hVCurve, hVPdaDer⟩ := hPre.dexReady
  obtain ⟨hTokMax, hMintOwn, hMintSz, hMintDec, hMintInit, hDstOwn, hDstSz, hDstMint, hDstSt,
    hDstNoOv, hVNat, hDstNat, hVNonExec, hDstNonExec, hPaySpl⟩ := hPre.tokReady
  obtain ⟨dA, vA, hDLook, hDOwn, hDSz, hDMag, hDVPda, -, hVLook, hVOwn, hVSz, hVSt,
    hVMint, hVSpOwn, hVDel, -, -, -⟩ := id hC13
  have hDPreE : c.acctOrEmpty dex = dA := AgaveAuto.acctOrEmpty_eq_of_lookup hDLook
  have hVPreE : c.acctOrEmpty vault = vA := AgaveAuto.acctOrEmpty_eq_of_lookup hVLook
  have hWrP : metaIsWritable (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
      dest mint vault tok core w) pool = true := by
    simp only [w, PromiseInsBufDelayedExitFwd.withdrawMetas, metaIsWritable, List.any_cons,
      beq_self_eq_true, Bool.true_and, Bool.true_or]
  have hWrR : metaIsWritable (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
      dest mint vault tok core w) receipt = true := by
    simp only [w, PromiseInsBufDelayedExitFwd.withdrawMetas, metaIsWritable, List.any_cons,
      beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
  have hWrD : metaIsWritable (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
      dest mint vault tok core w) dex = true := by
    simp only [w, PromiseInsBufDelayedExitFwd.withdrawMetas, metaIsWritable, List.any_cons,
      beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
  have hWrM : metaIsWritable (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
      dest mint vault tok core w) mkt = true := by
    simp only [w, PromiseInsBufDelayedExitFwd.withdrawMetas, metaIsWritable, List.any_cons,
      beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
  have hWrDst : metaIsWritable (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
      dest mint vault tok core w) dest = true := by
    simp only [w, PromiseInsBufDelayedExitFwd.withdrawMetas, metaIsWritable, List.any_cons,
      beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
  have hWrV : metaIsWritable (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
      dest mint vault tok core w) vault = true := by
    simp only [w, PromiseInsBufDelayedExitFwd.withdrawMetas, metaIsWritable, List.any_cons,
      beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.or_true]
  have hTotPos : 0 < (poolOf c pool).totalShares := by
    have h1 := UInt64.lt_iff_toNat_lt.mp hReqPos
    have h2 : req.toNat ≤ (recOf c receipt).shares.toNat := UInt64.le_iff_toNat_le.mp hReqLe
    have h3 : (recOf c receipt).shares.toNat ≤ (poolOf c pool).totalShares.toNat :=
      UInt64.le_iff_toNat_le.mp hShLe
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hEn : (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault tok core sg ix w).Enabled
      (fun _ _ => False)
      ⟨pid, PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt dest mint vault tok core w, sg⟩
      c.acctOrEmpty := by
    refine (withdraw_enabled S).mpr ⟨⟨by
        rw [hIxSz]
        decide, hWrP, hWrR, hPre.ownerSig, hPre.poolOwn, hPre.poolSz.1,
      hPMag, hPCore.symm, hPDex.symm, hPMkt.symm, hPMint.symm, hROwn, hRSz, hRMag, hRPool, hROwner,
      hIxReq ▸ hReqPos, hShLe, hTotPos, hCdOk, hIxMin ▸ hPayEq ▸ hPre.payVal.2.2⟩,
      hD.pr, hIxReq ▸ hReqLe, fun hDel => by
        rw [hIxReq]
        exact hDelOk hDel,
      fun _ => ⟨hWrD, hWrM, hWrDst, hWrV, Or.inl hPre.tokIsSpl⟩⟩
  have hFunds : LedgerFunds c :=
    ⟨hPre.funded.1, fun k a ha hN => hPre.funded.2 k a ha hN.1 hN.2.1 hN.2.2⟩
  let reg : ProgramRegistry := fun k => if k == core then some Percolator.Core.dispatch else none
  let fb : VerifyCpiFullHandler := fun m inv => (defaultCpiHandler m inv, none)
  have hReg : Registered core reg fb pid [] := by
    refine ⟨by simp [reg], hPre.coreNe22, fun k hk => ?_, ?_, ?_,
      defaultCpiHandler_satisfies_cpiPolicyAgave core⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp only [reg, beq_false_of_ne hk.1, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hPre.coreNeSpl.symm, hPre.pidNeSpl.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hPre.coreNeSys.symm, hPre.pidNeSys.symm⟩
  have hCoreTokBytes : pubkeyToBytes splTokenProgId ≠ pubkeyToBytes core := fun h =>
    hPre.coreNeSpl (pubkeyToBytes_injective h).symm
  have hLedger : CoreLedger (bundle10 S) [] [pubkeyToBytes core] (withdrawPayout c pool receipt mkt ix) := by
    rw [hPayEq]
    have hK0 : (bundle10 S).key 0 = pool := rfl
    have hK3 : (bundle10 S).key 3 = dex := rfl
    have hK4 : (bundle10 S).key 4 = mkt := rfl
    have hK5 : (bundle10 S).key 5 = dest := rfl
    have hK6 : (bundle10 S).key 6 = mint := rfl
    have hK7 : (bundle10 S).key 7 = vault := rfl
    have hK8 : (bundle10 S).key 8 = tok := rfl
    have hK9 : (bundle10 S).key 9 = core := rfl
    have hA0 : (bundle10 S).acct 0 = c.acctOrEmpty pool := rfl
    have hA3 : (bundle10 S).acct 3 = c.acctOrEmpty dex := rfl
    have hA4 : (bundle10 S).acct 4 = c.acctOrEmpty mkt := rfl
    have hA5 : (bundle10 S).acct 5 = c.acctOrEmpty dest := rfl
    have hA6 : (bundle10 S).acct 6 = c.acctOrEmpty mint := rfl
    have hA7 : (bundle10 S).acct 7 = c.acctOrEmpty vault := rfl
    have hA8 : (bundle10 S).acct 8 = c.acctOrEmpty tok := rfl
    refine {
      noReentry := by simp
      directToken := by simp [hCoreTokBytes]
      tokenProg := hK8.trans hPre.tokIsSpl
      poolMax := hA0 ▸ hPre.poolSz.2
      tokenMax := hA8 ▸ hTokMax
      poolPda := by
        rw [hA0, hK0, hK4]
        refine Eq.trans ?_ hPPda
        exact congrArg (fun sd => pdaDerive sd (pubkeyToBytes pid)) rfl
      poolCurve := by
        rw [hK0]
        exact concreteIsOffCurvePda_of_bytes hPCurve
      poolNonzero := by
        rw [hK0]
        exact hPNz
      dexOwner := by
        rw [hA3, hK9, hDPreE]
        exact hDOwn
      dexNonExec := hA3 ▸ hDNonExec
      dexSize := by
        rw [hA3, hDPreE]
        exact hDSz
      dexMagic := by
        rw [hA3, hDPreE]
        exact hDMag
      dexMint := by
        rw [hA3, hK6]
        exact hDMint
      dexVault := by
        rw [hA3, hK7, hDPreE]
        exact hDVPda
      dexTotal := by
        rw [hA0, hA3]
        exact hDTot
      dexBalance := hA3 ▸ hDBal
      mktNonExec := hA4 ▸ hMNonExec
      mktSize := hA4 ▸ hMSz
      mktDex := by
        rw [hA4, hK3]
        exact hMDex
      authority := by
        rw [hA0, hA4, hK0]
        exact hMAuth
      transfer := by
        rw [hA7, hA6, hA5, hK6, hK7, hA3]
        refine ⟨hVPreE ▸ hVOwn, hMintOwn, hDstOwn, hVPreE ▸ hVSz, hMintSz, hDstSz, hMintInit,
          hMintDec, hVPreE ▸ hVSt, hDstSt, (hVPreE ▸ hVMint).trans (hDPreE ▸ hDMint), hDstMint, hVNat,
          hDstNat, hVPreE ▸ hVSpOwn, Or.inl (by
            rw [hVPreE, hVDel]
            decide), UInt64.le_iff_toNat_le.mp hPaySpl, hDstNoOv, hVNonExec, hDstNonExec⟩
      vaultPda := by
        rw [hA3, hK3, hK9, hK7]
        refine Eq.trans ?_ hVPdaDer
        exact congrArg (fun sd => pdaDerive sd (pubkeyToBytes core)) rfl
      vaultCurve := by
        rw [hK7]
        exact concreteIsOffCurvePda_of_bytes hVCurve }
  have hMain := insurance_op2_linked_preserves_c13_and_claim
    (reg := reg) (d := 0) (fb := fb) (caller := pid) (stack := [])
    (linked := [pubkeyToBytes core]) S hTag hEn (hPayEq ▸ hPre.payVal.2.1)
    hFunds hLedger hReg (List.mem_singleton_self _) hPre.pidNeSpl hC13
  rw [hIxReq, hPayEq] at hMain
  have hCpiEq : linkedCore reg (0 + 1) fb [pid] [pubkeyToBytes core] = cpi := rfl
  have hStateEq :
      swapCpi (linkedCore reg (0 + 1) fb (pid :: []) [pubkeyToBytes core]) [pubkeyToBytes core]
        (serializeTx c
          (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt dest mint vault tok
            core w) sg ix pid) =
      { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := [pubkeyToBytes core] } := by
    rw [hCpiEq]
    rfl
  have hC'Eq :
      executeChainTxn c pid
        (fun ptr s => InsuranceModule.dispatch ptr
          (swapCpi (linkedCore reg (0 + 1) fb (pid :: []) [pubkeyToBytes core])
            [pubkeyToBytes core] s))
        (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt dest mint vault tok
          core w) sg ix = c' := by
    unfold executeChainTxn
    dsimp only [c', runInsLinked]
    rw [hStateEq]
    rfl
  dsimp only at hMain
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hMain
  rw [hC'Eq] at h2 h3 h4 h5 h6 h7 h8
  have h1' : insLinkedOk c pid core ms sg ix cpi = true := by
    rw [hCpiEq] at h1
    exact h1
  refine ⟨h1', h2, h3, h4, h5, h6, h7, h8, fun w0 hW1 hW2 hW3 hPidCore hPidZero hCoreSpl => by
    cases hW1
    cases hW2
    cases hW3
    exact ⟨pool, receipt, owner, mkt, dest, mint, tok, w, reg, 0, fb, [], S,
      hPidCore, hPidZero, hPre.pidNeSpl, hCoreSpl, rfl, rfl, rfl,
      hTag, hEn, hPayEq ▸ hPre.payVal.2.1, hFunds, hLedger, hReg⟩⟩

/-- **Proved cross-program audit promise (`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`)**:
    From purely pre-state `dexBucketVaultSolvent` and `InsWithdrawCorePreReady`, real compiled
    `Percolator.InsuranceModule.dispatch` Op 2 calling real compiled `Percolator.Core.dispatch` →
    SPL Token v1 succeeds, preserves **Core Audit C13 (`dexBucketVaultSolvent`)**, burns `req`
    shares from `pool` and `receipt`, and credits `dest` by `pay`. -/
theorem insuranceWithdrawLinkedCoreCpiPreservesC13AndClaim_proved :
    Percolator.Audit.InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim := by
  intro c pid core pool receipt owner dex mkt dest mint vault tok tail sg req minOut pay
  intro ms ix cpi c' hC13 hPre
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ :=
    insuranceWithdrawLinkedCoreCpi_full c pid core pool receipt owner dex mkt dest mint vault tok
      tail sg req minOut pay hC13 hPre
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## 3. Concrete Non-Vacuity Witness (`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV`) -/

theorem mkInsChain_mem {slot : UInt64} {accts : List ChainAcct} {k : Pubkey} {a : ChainAcct}
    (h : (mkInsChain slot accts).accts k = some a) : a ∈ accts := by
  simp only [mkInsChain, mkChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨ek, ea⟩, hFind, hEq⟩ := h
  have hMem := List.mem_of_find?_eq_some hFind
  have hMap := List.mem_map.mp hMem
  obtain ⟨orig, hOrig, hPair⟩ := hMap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hEqOrig : orig = a := by
    cases orig
    exact hEq
  exact hEqOrig ▸ hOrig

private theorem wdWit_setup_for (fronted : UInt64) :
    LocalTxSetup (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000))
      (insWithdrawLinkedMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey [])
      [insOwnerKey] ⟨⟨[2] ++ u64ToLeBytes 500 ++ u64ToLeBytes 0⟩⟩ insPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  have hMem := mkInsChain_mem ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

theorem wdWit_c13_for (fronted : UInt64) :
    dexBucketVaultSolvent (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000))
      insCoreProgKey insDexKey insVaultKey := by
  have hDL : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).accts insDexKey =
      some (mkCpiDexAcct 10_000 10_000) := rfl
  have hVL : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).accts insVaultKey =
      some (mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000) := rfl
  refine ⟨mkCpiDexAcct 10_000 10_000, mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000,
    hDL, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by
      unfold dexBucketSum
      decide +kernel,
    hVL, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by
      unfold dexBucketSum
      decide +kernel⟩

theorem wdWit_preReady_for (fronted : UInt64) (hF : fronted = 2_000 ∨ fronted = 0) :
    InsWithdrawCorePreReady (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000))
      insPid insCoreProgKey insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
      insUserTokKey insMintKey insVaultKey splTokenProgId [] [insOwnerKey] 500 0 2_500 := by
  have hP : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).acctOrEmpty insInstantPoolKey =
      mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId := rfl
  have hR : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).acctOrEmpty insReceiptKey =
      mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0 := rfl
  have hM : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).acctOrEmpty insMktKey =
      mkCpiMktAcct insInstantPoolKey insMktId 10_000 fronted := rfl
  have hD : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).acctOrEmpty insDexKey =
      mkCpiDexAcct 10_000 10_000 := rfl
  have hDst : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).acctOrEmpty insUserTokKey =
      mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl
  have hMint : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).acctOrEmpty insMintKey =
      mkSplMintAcct insMintKey 6 := rfl
  have hV : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).acctOrEmpty insVaultKey =
      mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl
  have hTok : (mkInsChain 80 (cpiLiquidityAccts 10_000 fronted 20_000 10_000)).acctOrEmpty splTokenProgId =
      mkSplProgAcct := rfl
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl,
    wdWit_setup_for fronted, ⟨?_, ?_⟩, by decide, by
      rw [hP]
      rfl, ⟨by
      rw [hP]
      decide +kernel, by
      rw [hP]
      decide +kernel⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k a ha
    have hMem := mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]
  · intro k a ha hOwn hSz hNat
    have hMem := mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by
        simp only [mkCpiMktAcct]
        decide)
    · exact absurd hNat (by decide +kernel)
    · exact absurd hSz (by decide +kernel)
    · exact absurd hNat (by decide +kernel)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
  · simp only [hP]
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · simp only [hP, hR]
    refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide, by decide +kernel, by decide +kernel, fun h => absurd h (by decide +kernel),
      fun h => absurd h (by decide +kernel)⟩
  · simp only [hP, hM]
    rcases hF with rfl | rfl
    · exact ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩
    · exact ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩
  · simp only [hP, hD]
    exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · simp only [hD, hTok, hMint, hDst, hV]
    exact ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel⟩
  · simp only [insWithdrawPayout, insWithdrawCash, insMktMatchesPool, hP, hR, hM]
    rcases hF with rfl | rfl
    · exact ⟨by decide +kernel, by decide, by decide⟩
    · exact ⟨by decide +kernel, by decide, by decide⟩

/-- Concrete non-vacuity witness for `InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`:
    executes real compiled `InsuranceModule.dispatch → Core.dispatch → SPL Token v1` on
    `cpiWithdrawFrontedChain` with pinned numerical outcomes (`req = 500`, `pay = 2_500`,
    `pool.totalShares' = 1_500`, `receipt.shares' = 500`, `dex.vaultBalance' = 7_500`,
    `vault.splAmount' = 7_500`, `dest.splAmount' = 22_500`) and C13 preservation. -/
theorem insuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV_proved :
    Percolator.Audit.InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV := by
  have hC13 := wdWit_c13_for 2_000
  have hPre := wdWit_preReady_for 2_000 (Or.inl rfl)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    insuranceWithdrawLinkedCoreCpi_full cpiWithdrawFrontedChain insPid insCoreProgKey
      insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey insUserTokKey insMintKey
      insVaultKey splTokenProgId [] [insOwnerKey] 500 0 2_500 hC13 hPre
  have hPoolPre : (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).totalShares -
      500 = 1_500 := by decide +kernel
  have hRecPre : (InsReceiptView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insReceiptKey).data).shares -
      500 = 500 := by decide +kernel
  have hDexPre : (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).vaultBalance -
      2_500 = 7_500 := by decide +kernel
  have hVaultPre : (cpiWithdrawFrontedChain.acctOrEmpty insVaultKey).splAmount - 2_500 = 7_500 := by
    decide +kernel
  have hDestPre : (cpiWithdrawFrontedChain.acctOrEmpty insUserTokKey).splAmount + 2_500 = 22_500 := by
    decide +kernel
  exact ⟨cpiWithdrawFrontedChain, insPid, insCoreProgKey, insInstantPoolKey, insReceiptKey,
    insOwnerKey, insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, splTokenProgId,
    [], [insOwnerKey], 500, 0, 2_500, rfl, rfl, hC13, hPre, h1, h2,
    h3.trans hPoolPre, h4.trans hRecPre, h6.trans hDexPre, h7.trans hVaultPre, h8.trans hDestPre,
    h3, h4, h5⟩

/-! ## 4. Multi-program trace Core C13 preservation & concrete linked `MultiProgTxStep` witness -/

/-- Any compiled multi-program trace over `MultiProgTxStep (progIdOf w extId) Prog.dispatch
    (progAdm w extId)` — with **ZERO `CoreRely` premise and ZERO existential post-state
    decomposition in `progAdm`**, arbitrary `0 ≤ s.vNav ≤ s.userCash`, and real 2-level linked
    Core-CPI `InsuranceModule` Op 2 via `LinkedInsWithdrawPre` — preserves **Core Audit C13
    (`dexBucketVaultSolvent`)** and global 5-bucket conservation `bucketSum s' = s'.coreVault ≤ w.splBal c'`. -/
theorem percolator6_multiProg_preserves_c13 (w : TypedWorld) (extId : Prog → Pubkey)
    {rules₀ auth₀ cap : Nat} {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId)) c c')
    (hR : Percolator6ChainRel w c s) (hSafe : GlobalSafe rules₀ auth₀ cap s) :
    dexBucketVaultSolvent c' w.progId w.dexKey w.vaultKey ∧
    ∃ s', Percolator6ChainRel w c' s' ∧ GlobalSafe rules₀ auth₀ cap s' ∧
      bucketSum s' = s'.coreVault ∧ s'.coreVault ≤ w.splBal c' := by
  obtain ⟨s', hR', hSafe', -⟩ := percolator6_multiProg_preserves_inv w extId tr hR hSafe
  exact ⟨typedWorld_inv_implies_c13 hR'.inv, s', hR', hSafe', hSafe'.bucketsConserved,
    hR'.coreVault_le_splBal⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "Percolator.Verify.PromiseCrossProgramAudit.")

end Percolator.Verify.PromiseCrossProgramAudit
