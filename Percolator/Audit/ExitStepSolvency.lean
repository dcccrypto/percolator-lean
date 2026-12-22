import Percolator.Audit.ExitStepInstances
import Percolator.Audit.ExitStepCorollaries

/-!
# Percolator.Audit.ExitStepSolvency

Liveness and solvency of the Core Op 9 (`WithdrawInsurance`) classic `ExitStepIff` instance:
`ExitStepIff.toStage`, the `dexLiabilityLedger` `solventVC` and the `solvent_targetStep` trace adapter.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.DslLedger
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.VaultOps
open Percolator.Core.Audit Percolator.Core.Proofs
open LeanSVM.Verify.HandlerCpiWriteback (byteArrayReadU64_patch_disjoint)
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs

/-! ### Op 9 liveness and `dexLiabilityLedger` solvency -/

/-- Constructive `DslLiveness.LivenessStage` for Core Op 9 (`WithdrawInsurance`) via `ExitStepIff.toStage`. -/
theorem withdrawInsurance_exitStep_toStage
    {pid : Pubkey} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {Start Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (pda : Pubkey → Pubkey → Prop)
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey) (ix : Chain → ByteArray)
    (hSign : ∀ c, Start c → ∀ k ∈ signers c, allowedSigners k ∧ ¬ isOffCurve k)
    (hSetup : ∀ c, Start c →
      ∃ (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c (metas c) (signers c) (ix c) pid),
        0 < (ix c).size ∧ byteArrayRead (ix c) 0 = IxOp.withdrawInsurance ∧
        let x := Query.inputs c (metas c) (signers c) (ix c) pid (prefixIndex 7 S.lenLe)
        let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, hv.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid) ∧
        (hv.eval (vaultInputs false x) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .classic Market.insuranceAuthOff Market.insuranceOff
          Dex.totalInsuranceOff false false pda)) x c)
    (hPostRel : ∀ c (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c (metas c) (signers c) (ix c) pid) c',
      Start c →
      let x := Query.inputs c (metas c) (signers c) (ix c) pid (prefixIndex 7 S.lenLe)
      let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
      let s : Scope := ⟨pid, metas c, signers c⟩
      c'.accts = (hv.splModel payoutSplCall (vaultInputs false x) 0 c.acctOrEmpty).commit s c →
      (∃ sPost, (coreDispatch .classic).exec c pid (metas c) (signers c) (ix c) = .ok () sPost ∧
        c' = commitTx c (metas c) (signers c) sPost) →
      Post c' ∧ Rel c c') :
    LivenessStage
      (DslChainStep pid Percolator.Core.dispatch defaultCpiHandler isOffCurve isProgPda allowedSigners)
      Start Post Rel :=
  (withdrawInsurance_exitStep_v1 pda).toStage metas signers ix hSign
    (fun c hS => match hSetup c hS with | ⟨S, h1, h2, h3, h4, h5, h6⟩ => ⟨S, h1, h2, ⟨h3, h4⟩, h5, h6⟩)
    (fun c S c' hS hAc hEx => hPostRel c S c' hS hAc hEx)

private def dexSum (d : ByteArray) : Nat :=
  (Dex.readBytes d).totalCapital.toNat + (Dex.readBytes d).totalInsurance.toNat +
    (Dex.readBytes d).totalResidual.toNat + (Dex.readBytes d).totalRewards.toNat + (Dex.readBytes d).totalBuffer.toNat

private theorem dex_withdrawIns_ledger_step {d : ByteArray} (hSz : Dex.size.toNat ≤ d.size)
    {amt : UInt64} (hLe : amt ≤ byteArrayReadU64 d Dex.totalInsuranceOff.toNat) (newVb : UInt64) :
    let d' := patch (patch d Dex.totalInsuranceOff.toNat
      (u64ToLeBytes (byteArrayReadU64 d Dex.totalInsuranceOff.toNat - amt)))
      Dex.vaultBalanceOff.toNat (u64ToLeBytes newVb)
    dexSum d' = dexSum d - amt.toNat := by
  intro d'
  have hOffs : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat ∧ Dex.totalInsuranceOff.toNat + 8 ≤ Dex.size.toNat ∧
      Dex.totalResidualOff.toNat + 8 ≤ Dex.size.toNat ∧ Dex.totalRewardsOff.toNat + 8 ≤ Dex.size.toNat ∧
      Dex.totalBufferOff.toNat + 8 ≤ Dex.size.toNat := by decide
  have hSz1 : (patch d Dex.totalInsuranceOff.toNat
      (u64ToLeBytes (byteArrayReadU64 d Dex.totalInsuranceOff.toNat - amt))).size = d.size := patch_size _ _ _
  have hCap : (Dex.readBytes d').totalCapital = (Dex.readBytes d).totalCapital :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans
      (byteArrayReadU64_patch_disjoint (by omega) (by decide))
  have hIns : (Dex.readBytes d').totalInsurance = byteArrayReadU64 d Dex.totalInsuranceOff.toNat - amt :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans (Contract.byteArrayReadU64_patch_u64 (by omega))
  have hRes : (Dex.readBytes d').totalResidual = (Dex.readBytes d).totalResidual :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans
      (byteArrayReadU64_patch_disjoint (by omega) (by decide))
  have hRew : (Dex.readBytes d').totalRewards = (Dex.readBytes d).totalRewards :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans
      (byteArrayReadU64_patch_disjoint (by omega) (by decide))
  have hBuf : (Dex.readBytes d').totalBuffer = (Dex.readBytes d).totalBuffer :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans
      (byteArrayReadU64_patch_disjoint (by omega) (by decide))
  have hIns0 : (Dex.readBytes d).totalInsurance = byteArrayReadU64 d Dex.totalInsuranceOff.toNat := rfl
  simp only [dexSum]
  rw [hCap, hIns, hRes, hRew, hBuf, UInt64.toNat_sub_of_le _ _ hLe, ← hIns0]
  have hLeN : amt.toNat ≤ (Dex.readBytes d).totalInsurance.toNat := UInt64.le_iff_toNat_le.mp hLe
  omega

private theorem commit_eq_of_wr_live (ct : Contract) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (c : Chain) (k : Pubkey) (hWr : metaIsWritable ms k = true)
    (hLam : (ct.apply c.acctOrEmpty k).lamports ≠ 0) :
    ct.commit ⟨pid, ms, sg⟩ c k = some (ct.apply c.acctOrEmpty k) := by
  simp only [Contract.commit, hWr, ↓reduceIte]
  rw [beq_false_of_ne hLam]
  rfl

private theorem withdrawIns_eff_delta {c : Chain} {pid dexKey vaultKey : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid) (pda : Pubkey → Pubkey → Prop)
    (hDexKey : (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)).key 0 = dexKey)
    (hVaultKey : (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)).key 5 = vaultKey)
    (hDexLive : (c.acctOrEmpty dexKey).lamports ≠ 0) (hVaultLive : (c.acctOrEmpty vaultKey).lamports ≠ 0)
    (hPre : ∀ v res fs₁ fs₂,
      (payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false).eval
        (vaultInputs false (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe))) 0 =
        .ok (v, res, fs₁, fs₂) →
      SplChainPreV1SelfAuth payoutSplCall
        (vaultInputs false (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe))) v pid)
    (hEn : ((payoutV1Handler Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false).eval (vaultInputs false
          (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe))) 0).isOk = true)
    (hSpl : SplPre (some (payoutEffSpec .classic Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false false pda))
        (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)) c) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)
    let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
    let effAccts := (hv.splModel payoutSplCall (vaultInputs false x) 0 c.acctOrEmpty).commit ⟨pid, ms, sg⟩ c
    let L := dexLiabilityLedger dexKey
    (∀ k ∈ L.keys, k ∉ [dexKey] → L.contrib k (effAccts k) = L.contrib k (c.accts k)) ∧
    L.localSum [dexKey] effAccts + vaultSplBalance c.accts vaultKey ≤
      L.localSum [dexKey] c.accts + vaultSplBalance effAccts vaultKey := by
  intro x hv effAccts L
  refine ⟨fun k hk hNot => absurd hk (by simp [L, dexLiabilityLedger, hNot]), ?_⟩
  let xv := vaultInputs false x
  cases hEv : hv.eval xv 0 with
  | error e =>
    rw [hEv] at hEn
    cases hEn
  | ok tup =>
    rcases tup with ⟨r, res, fs₁, fs₂⟩
    have hV1 := hPre r res fs₁ fs₂ hEv
    obtain ⟨_, _, hWrDex, _, _, hWrVault, _, hSzDex, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrEq, hLeDex, _, hResEq, _, hFs2⟩ :=
      (payoutHandler_eval_ok_iff Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false xv 0 r res fs₁ fs₂).mp hEv
    have hInj : ∀ i j : Fin 7, i ≠ j → x.key i ≠ x.key j := fun i j hNe =>
      S.slots.key_ne (fun hEq => hNe (Fin.ext (by simpa [prefixIndex] using congrArg Fin.val hEq)))
        (resolvedSlotIdx_nonDup (fun _ => trivial) S i) (resolvedSlotIdx_nonDup (fun _ => trivial) S j)
    have hKeyDex : xv.key .dex = dexKey := hDexKey
    have hKeyVault : xv.key .vault = vaultKey := hVaultKey
    have hSpl' := hSpl
    dsimp only [SplPre, payoutEffSpec] at hSpl'
    rw [show payoutAmtOfEval Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false
      x c.slot = r.amt by simp [payoutAmtOfEval, hv, xv, hEv]] at hSpl'
    obtain ⟨_, _, _, hLeVault, _⟩ := hSpl'
    let db1 := (hv.localModel xv 0).apply c.acctOrEmpty
    have hEvU : hv.toCpiUpdate2.eval xv 0 = .ok (r, res, fs₁, fs₂) := hEv
    dsimp only [VerifiedCpiHandler.VerifiedCpiHandler2.toCpiUpdate2] at hEvU
    have hDb1Of : ∀ k, k ≠ xv.key .state → k ≠ xv.key .dex → db1 k = c.acctOrEmpty k := fun k h1 h2 => by
      dsimp only [db1, VerifiedCpiHandler.VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel,
        VerifiedCpiHandler.VerifiedCpiHandler2.toCpiUpdate2]
      rw [hEvU]
      simp [Query.CpiUpdate2.localContract, Contract.apply, Query.Update2.words_other, hv, payoutV1Handler, h1, h2]
    have hAppEq : ∀ k, (hv.splModel payoutSplCall xv 0 c.acctOrEmpty).apply c.acctOrEmpty k =
        (Contract.splTransfer db1 (xv.key .vault) (xv.key .tok) r.amt).apply db1 k := fun k => by
      unfold VerifiedCpiHandler.VerifiedCpiHandler2.splModel VerifiedCpiHandler.VerifiedCpiHandler2.cpiModel
        VerifiedCpiHandler.VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
      simp [Contract.apply, hv, xv, hEv, SplTransferCall.contract, payoutSplCall, db1]
    have hAppDex : (hv.splModel payoutSplCall xv 0 c.acctOrEmpty).apply c.acctOrEmpty dexKey =
        (Contract.words dexKey fs₂).apply c.acctOrEmpty dexKey := by
      have hDexNeSt : dexKey ≠ xv.key .state := hKeyDex ▸ hInj 0 1 (by decide)
      rw [hAppEq, Contract.splTransfer_apply_other (hKeyDex ▸ hInj 0 5 (by decide)) (hKeyDex ▸ hInj 0 3 (by decide))]
      dsimp only [db1, VerifiedCpiHandler.VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel,
        VerifiedCpiHandler.VerifiedCpiHandler2.toCpiUpdate2]
      rw [hEvU]
      simp only [Query.CpiUpdate2.localContract, Contract.apply, hv, payoutV1Handler, hKeyDex]
      rw [hFs2]
      simp [Contract.words, Contract.apply, Query.Update2.words_other, hDexNeSt]
    have hDexAcct : xv.acct .dex = c.acctOrEmpty dexKey := show c.acctOrEmpty (xv.key .dex) = _ from hKeyDex ▸ rfl
    have hVaultAcct : xv.acct .vault = c.acctOrEmpty vaultKey :=
      show c.acctOrEmpty (xv.key .vault) = _ from hKeyVault ▸ rfl
    have hEffDex : effAccts dexKey = some ((Contract.words dexKey fs₂).apply c.acctOrEmpty dexKey) :=
      hAppDex ▸ commit_eq_of_wr_live _ pid ms sg c dexKey (hKeyDex ▸ hWrDex)
        (by
          rw [hAppDex, hFs2]
          simpa [Contract.words, Contract.apply] using hDexLive)
    have hDataD : ((Contract.words dexKey fs₂).apply c.acctOrEmpty dexKey).data =
        patch (patch (c.acctOrEmpty dexKey).data Dex.totalInsuranceOff.toNat
          (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty dexKey).data Dex.totalInsuranceOff.toNat - r.amt)))
          Dex.vaultBalanceOff.toNat (u64ToLeBytes res.2.2) := by
      rw [hFs2]
      simp only [Contract.words, Contract.apply]
      rw [hResEq, hrEq, hDexAcct]
      rfl
    have hSzDexNat : Dex.size.toNat ≤ (c.acctOrEmpty dexKey).data.size := by
      have hMod := Nat.mod_le (c.acctOrEmpty dexKey).data.size (2 ^ 64)
      have hEqSz := congrArg UInt64.toNat hSzDex
      rw [UInt64.toNat_ofNat', hDexAcct] at hEqSz
      omega
    have hLeIns : r.amt ≤ byteArrayReadU64 (c.acctOrEmpty dexKey).data Dex.totalInsuranceOff.toNat := by
      have h1 : r.amt ≤ r.dexBucket := UInt64.le_iff_toNat_le.mpr hLeDex
      rwa [show r.dexBucket = byteArrayReadU64 (c.acctOrEmpty dexKey).data Dex.totalInsuranceOff.toNat by
        rw [hrEq, hDexAcct]] at h1
    have hLocEff : L.localSum [dexKey] effAccts = dexSum (c.acctOrEmpty dexKey).data - r.amt.toNat := by
      simp only [L, KeyedLedger.localSum, sumKeys, dexLiabilityLedger, hEffDex, hDataD,
        List.mem_singleton, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil]
      exact dex_withdrawIns_ledger_step hSzDexNat hLeIns res.2.2
    have hLocPre : L.localSum [dexKey] c.accts = dexSum (c.acctOrEmpty dexKey).data := by
      cases hcD : c.accts dexKey with
      | none => exact absurd hSzDexNat (by
          simp only [Chain.acctOrEmpty, hcD]
          decide)
      | some d0 => simp [L, KeyedLedger.localSum, sumKeys, dexLiabilityLedger, hcD, Chain.acctOrEmpty, dexSum]
    have hDb1Vault : db1 vaultKey = c.acctOrEmpty vaultKey :=
      hDb1Of vaultKey (hKeyVault ▸ hInj 5 1 (by decide)) (hKeyVault ▸ hInj 5 0 (by decide))
    have hDb1Tok : db1 (xv.key .tok) = c.acctOrEmpty (xv.key .tok) :=
      hDb1Of (xv.key .tok) (hInj 3 1 (by decide)) (hInj 3 0 (by decide))
    have hFitV : 72 ≤ (db1 (xv.key .vault)).data.size := by
      have hSzV : (xv.acct .vault).data.size = 165 := hV1.srcSz
      rw [hKeyVault, hDb1Vault, ← hVaultAcct, hSzV]
      decide
    have hFitT : 72 ≤ (db1 (xv.key .tok)).data.size := by
      have hSz : (c.acctOrEmpty (xv.key .tok)).data.size = 165 := hV1.dstSz
      rw [hDb1Tok]
      omega
    have hAmtS := (Contract.splTransfer_amounts (db := db1) (amount := r.amt)
      (show xv.key .vault ≠ xv.key .tok from hInj 5 3 (by decide)) hFitV hFitT).1
    have hEffVault : effAccts vaultKey =
        some ((Contract.splTransfer db1 (xv.key .vault) (xv.key .tok) r.amt).apply db1 vaultKey) :=
      hAppEq vaultKey ▸ commit_eq_of_wr_live _ pid ms sg c vaultKey (hKeyVault ▸ hWrVault)
        (by
          rw [hAppEq, HandlerCpiWriteback.splTransfer_lamports, hDb1Vault]
          exact hVaultLive)
    have hVPre : vaultSplBalance c.accts vaultKey = (c.acctOrEmpty vaultKey).splAmount.toNat := by
      cases hcV : c.accts vaultKey with
      | none => exact absurd hFitV (by
          rw [hKeyVault, hDb1Vault]
          simp only [Chain.acctOrEmpty, hcV]
          decide)
      | some v0 => simp [vaultSplBalance, hcV, Chain.acctOrEmpty]
    have hVEff : vaultSplBalance effAccts vaultKey = (c.acctOrEmpty vaultKey).splAmount.toNat - r.amt.toNat := by
      simp only [vaultSplBalance, hEffVault]
      rw [← hKeyVault, hAmtS, hKeyVault, hDb1Vault]
      exact UInt64.toNat_sub_of_le _ _ (by rwa [← hVaultAcct])
    have hLeVNat := UInt64.le_iff_toNat_le.mp (by rwa [← hVaultAcct] : r.amt ≤ (c.acctOrEmpty vaultKey).splAmount)
    have hLeSum : r.amt.toNat ≤ dexSum (c.acctOrEmpty dexKey).data := by
      have h1 : r.amt.toNat ≤ (Dex.readBytes (c.acctOrEmpty dexKey).data).totalInsurance.toNat :=
        UInt64.le_iff_toNat_le.mp hLeIns
      unfold dexSum
      omega
    rw [hLocEff, hLocPre, hVPre, hVEff]
    omega

/-- **Core Op 9 (`WithdrawInsurance`) `dexLiabilityLedger` Solvency VC (`withdrawInsurance_solventVC`)**. -/
theorem withdrawInsurance_solventVC (pda : Pubkey → Pubkey → Prop) (dexKey vaultKey : Pubkey)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSolv : (dexLiabilityLedger dexKey).Solvent vaultKey c.accts)
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance)
    (hPreOrFail : (∃ (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid),
        let x := Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)
        let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
        x.key 0 = dexKey ∧ x.key 5 = vaultKey ∧
        (c.acctOrEmpty dexKey).lamports ≠ 0 ∧ (c.acctOrEmpty vaultKey).lamports ≠ 0 ∧
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, hv.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid)) ∨
      DupViolates (fun _ : Fin 7 => .distinct) ms) :
    (dexLiabilityLedger dexKey).Solvent vaultKey ((coreDispatch .classic).run c pid ms sg ix).accts :=
  hPreOrFail.elim
    (fun ⟨S, hDK, hVK, hDL, hVL, hPda, hPre⟩ =>
      (withdrawInsurance_exitStep_v1 pda).solventVC (dexLiabilityLedger dexKey) vaultKey [dexKey]
        hSolv hB hPos hOp (Or.inl ⟨S, ⟨hPda, hPre⟩, fun hEn hSpl =>
          withdrawIns_eff_delta S pda hDK hVK hDL hVL hPre hEn hSpl⟩))
    (fun hDup => (withdrawInsurance_exitStep_v1 pda).solventVC (dexLiabilityLedger dexKey) vaultKey [dexKey]
      hSolv hB hPos hOp (Or.inr hDup))

/-- **Core Op 9 (`WithdrawInsurance`) Trace-Step Solvency Adapter (`withdrawInsurance_solvent_targetStep`)**. -/
theorem withdrawInsurance_solvent_targetStep (pda : Pubkey → Pubkey → Prop) (dexKey vaultKey : Pubkey)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hSolv : (dexLiabilityLedger dexKey).Solvent vaultKey c.accts)
    (hB : AgaveTxBounds c ms sg ix) (hLen : 7 ≤ ms.length)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance)
    (hOk : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost)
    (hPre : ∀ (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid),
      let x := Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)
      let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
      x.key 0 = dexKey ∧ x.key 5 = vaultKey ∧
      (c.acctOrEmpty dexKey).lamports ≠ 0 ∧ (c.acctOrEmpty vaultKey).lamports ≠ 0 ∧
      (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
      (∀ v res fs₁ fs₂, hv.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
        SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid)) :
    (dexLiabilityLedger dexKey).Solvent vaultKey (commitTx c ms sg sPost).accts :=
  ((withdrawInsurance_exitStep_v1 pda).solvent_targetStep (fun _ => trivial) rfl
    (dexLiabilityLedger dexKey) vaultKey hSolv hB hLen hPos hOp hOk fun S =>
      let ⟨hDK, hVK, hDL, hVL, hPda, hV1⟩ := hPre S
      ⟨⟨hPda, hV1⟩, fun hEn hSpl => ⟨[dexKey],
        withdrawIns_eff_delta S pda hDK hVK hDL hVL hV1 hEn hSpl⟩⟩).1

end Percolator.Audit
